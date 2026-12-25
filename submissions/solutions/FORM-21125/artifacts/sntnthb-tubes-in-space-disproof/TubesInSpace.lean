/-!
# Tubes in Space (O'Rourke, Open Problems from CCCG 2017 / CCCG 2018, p. 150)

Self-contained, `Init`-only Lean 4 formalization of:
1. Cauchy Real numbers (`Real`) with ordered field structure and `Real.sqrt`.
2. Disproof of O'Rourke's 2D Equi-Angular Conjecture under BOTH:
   - the strict inside-disk chord model (`n = 4`: `y = -3/5, y = 0, y = 3/5, x = 0`,
     diameter ≤ 7/10 < √(2 - √2) = 2 sin(π/8)), and
   - the literal infinite-line model (`n = 2`: `y = 1/2 + x/100, y = -1/2 - x/100`,
     diameter ≤ 51/50 < √2).
3. Proof that 1 or 2 lines in ℝ³ cannot reduce the diameter of the unit sphere below 2.
4. Proof that among all triples of lines through the origin in ℝ³, the three
   orthogonal coordinate axes uniquely achieve the optimal diameter 2√(2/3).
-/

namespace TubesInSpace

/-! ## Part 1: Rational helpers and Cauchy Real Numbers -/

def ratAbs (q : Rat) : Rat := if q ≤ 0 then -q else q

theorem ratAbs_nonneg (q : Rat) : 0 ≤ ratAbs q := by
  unfold ratAbs; split <;> grind

theorem ratAbs_neg (q : Rat) : ratAbs (-q) = ratAbs q := by
  unfold ratAbs; split <;> split <;> grind

theorem ratAbs_le_iff (q r : Rat) : ratAbs q ≤ r ↔ -r ≤ q ∧ q ≤ r := by
  unfold ratAbs; split <;> grind

theorem ratAbs_lt_iff (q r : Rat) : ratAbs q < r ↔ -r < q ∧ q < r := by
  unfold ratAbs; split <;> grind

theorem ratAbs_add_le (a b : Rat) : ratAbs (a + b) ≤ ratAbs a + ratAbs b := by
  unfold ratAbs; split <;> split <;> split <;> grind

theorem ratAbs_sub_comm (a b : Rat) : ratAbs (a - b) = ratAbs (b - a) := by
  unfold ratAbs; split <;> split <;> grind

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := Rat.mul_le_mul_of_nonneg_left hb ha
  grind

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 : 0 ≤ a * b := rat_mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := by
    intro h
    have ha' : a ≠ 0 := by grind
    have : a⁻¹ * (a * b) = 0 := by rw [h]; grind
    rw [← Rat.mul_assoc, Rat.inv_mul_cancel a ha'] at this
    grind
  grind

theorem ratAbs_mul (a b : Rat) : ratAbs (a * b) = ratAbs a * ratAbs b := by
  unfold ratAbs
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0
  · have hab : 0 ≤ a * b := by
      have h3 := rat_mul_nonneg (a := -a) (b := -b) (by grind) (by grind)
      grind
    by_cases h0 : a * b ≤ 0 <;> simp [ha, hb, h0] <;> grind
  · have hab : a * b ≤ 0 := by
      have h3 := rat_mul_nonneg (a := -a) (b := b) (by grind) (by grind)
      grind
    simp [ha, hb, hab]; grind
  · have hab : a * b ≤ 0 := by
      have h3 := rat_mul_nonneg (a := a) (b := -b) (by grind) (by grind)
      grind
    simp [ha, hb, hab]; grind
  · have hab : 0 ≤ a * b := rat_mul_nonneg (by grind) (by grind)
    by_cases h0 : a * b ≤ 0 <;> simp [ha, hb, h0] <;> grind

theorem rat_inv_pos {b : Rat} (hb : 0 < b) : 0 < b⁻¹ := by
  have hne : b ≠ 0 := by grind
  have hmul : b⁻¹ * b = 1 := Rat.inv_mul_cancel b hne
  by_cases hle : b⁻¹ ≤ 0
  · have : 0 ≤ (-b⁻¹) * b := rat_mul_nonneg (by grind) (by grind)
    grind
  · grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact rat_mul_pos ha (rat_inv_pos hb)

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have := Rat.mul_le_mul_of_nonneg_left h hc
  grind

theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d := by
  have h1 := rat_mul_le_mul_of_nonneg_right hab hc
  have h2 := Rat.mul_le_mul_of_nonneg_left hcd hb
  grind

theorem rat_mul_lt_mul_of_pos_right {a b c : Rat} (h : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 := rat_mul_pos (a := b - a) (b := c) (by grind) hc
  grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (h : a < b) (hc : 0 < c) :
    c * a < c * b := by
  have h1 := rat_mul_pos (a := c) (b := b - a) hc (by grind)
  grind

theorem rat_div_mul_cancel (a : Rat) {b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel b hb]
  grind

theorem rat_mul_div_cancel (a : Rat) {b : Rat} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm b b⁻¹, Rat.inv_mul_cancel b hb]
  grind

theorem rat_lt_div_iff {a b c : Rat} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have := rat_mul_lt_mul_of_pos_right h hc
    rw [rat_div_mul_cancel b (by grind)] at this
    exact this
  · intro h
    have hci := rat_inv_pos hc
    have := rat_mul_lt_mul_of_pos_right h hci
    rw [Rat.mul_assoc, Rat.mul_comm c c⁻¹, Rat.inv_mul_cancel c (by grind)] at this
    rw [Rat.div_def]
    grind

theorem rat_div_lt_iff {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have := rat_mul_lt_mul_of_pos_right h hc
    rw [rat_div_mul_cancel a (by grind)] at this
    exact this
  · intro h
    have hci := rat_inv_pos hc
    have := rat_mul_lt_mul_of_pos_right h hci
    rw [Rat.mul_assoc, Rat.mul_comm c c⁻¹, Rat.inv_mul_cancel c (by grind)] at this
    rw [Rat.div_def]
    grind

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have := rat_mul_le_mul_of_nonneg_right (c := c) h (by grind)
    rw [rat_div_mul_cancel a (by grind)] at this
    exact this
  · intro h
    have hci := rat_inv_pos hc
    have := rat_mul_le_mul_of_nonneg_right (c := c⁻¹) h (by grind)
    rw [Rat.mul_assoc, Rat.mul_comm c c⁻¹, Rat.inv_mul_cancel c (by grind)] at this
    rw [Rat.div_def]
    grind

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have := rat_mul_le_mul_of_nonneg_right (c := c) h (by grind)
    rw [rat_div_mul_cancel b (by grind)] at this
    exact this
  · intro h
    have hci := rat_inv_pos hc
    have := rat_mul_le_mul_of_nonneg_right (c := c⁻¹) h (by grind)
    rw [Rat.mul_assoc, Rat.mul_comm c c⁻¹, Rat.inv_mul_cancel c (by grind)] at this
    rw [Rat.div_def]
    grind

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Rat.natCast_add]; grind

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => contradiction
  | succ k =>
    rw [Rat.natCast_add]
    have := rat_natCast_nonneg k
    grind

theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Rat.natCast_add]
  have := rat_natCast_nonneg k
  grind

theorem rat_natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  have h1 : m + 1 ≤ n := h
  have h2 := rat_natCast_le h1
  rw [Rat.natCast_add] at h2
  grind

theorem rat_natCast_mul (m n : Nat) : ((m * n : Nat) : Rat) = (m : Rat) * (n : Rat) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Rat.natCast_add, Rat.natCast_add, ih]
    grind

theorem rat_exists_nat_gt (q : Rat) : ∃ N : Nat, q < (N : Rat) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  rw [Rat.lt_iff]
  have hd : 1 ≤ q.den := Nat.pos_of_ne_zero q.den_nz
  have hnum : ((q.num.natAbs + 1 : Nat) : Rat).num = (q.num.natAbs + 1 : Int) := rfl
  have hden : ((q.num.natAbs + 1 : Nat) : Rat).den = 1 := rfl
  rw [hnum, hden]
  have : q.num ≤ (q.num.natAbs : Int) := Int.le_natAbs
  have hmul : (q.num.natAbs + 1 : Int) * 1 ≤ (q.num.natAbs + 1 : Int) * (q.den : Int) := by
    have hnn : (0 : Int) ≤ (q.num.natAbs + 1 : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_left (by omega) hnn
  omega

/-- A Cauchy sequence of rationals. -/
structure CauchySeq where
  seq : Nat → Rat
  isCauchy : ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    ratAbs (seq m - seq n) < ε

/-- Equivalence of Cauchy sequences (difference converges to 0). -/
def CauchySeq.Equiv (a b : CauchySeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → ratAbs (a.seq n - b.seq n) < ε

theorem CauchySeq.equiv_refl (a : CauchySeq) : a.Equiv a := by
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have : a.seq n - a.seq n = 0 := by grind
  rw [this]; unfold ratAbs; grind

theorem CauchySeq.equiv_symm {a b : CauchySeq} (h : a.Equiv b) : b.Equiv a := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [ratAbs_sub_comm]
  exact hN n hn

theorem CauchySeq.equiv_trans {a b c : CauchySeq} (hab : a.Equiv b) (hbc : b.Equiv c) :
    a.Equiv c := by
  intro ε hε
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := hab (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hbc (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := ratAbs_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
  have heq : (a.seq n - b.seq n) + (b.seq n - c.seq n) = a.seq n - c.seq n := by grind
  rw [heq] at htri
  grind

instance cauchySetoid : Setoid CauchySeq where
  r := CauchySeq.Equiv
  iseqv := ⟨CauchySeq.equiv_refl, CauchySeq.equiv_symm, CauchySeq.equiv_trans⟩

/-- Every Cauchy sequence is bounded. -/
theorem CauchySeq.bounded (a : CauchySeq) : ∃ B : Rat, 0 < B ∧ ∀ n : Nat, ratAbs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.isCauchy 1 (by decide)
  -- bound finite prefix 0..N
  have hpref : ∀ k : Nat, ∃ M : Rat, 0 < M ∧ ∀ i : Nat, i ≤ k → ratAbs (a.seq i) ≤ M := by
    intro k
    induction k with
    | zero =>
      refine ⟨ratAbs (a.seq 0) + 1, ?_, fun i hi => ?_⟩
      · have := ratAbs_nonneg (a.seq 0); grind
      · have : i = 0 := by omega
        subst this; grind
    | succ j ih =>
      obtain ⟨M, hMpos, hM⟩ := ih
      refine ⟨if M ≤ ratAbs (a.seq (j + 1)) then ratAbs (a.seq (j + 1)) + 1 else M, ?_, fun i hi => ?_⟩
      · split
        · have := ratAbs_nonneg (a.seq (j + 1)); grind
        · exact hMpos
      · by_cases hij : i ≤ j
        · have := hM i hij; split <;> grind
        · have : i = j + 1 := by omega
          subst this; split <;> grind
  obtain ⟨M, hMpos, hM⟩ := hpref N
  refine ⟨M + 1, by grind, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have := hM n hn; grind
  · have h1 := hN n N (by omega) (Nat.le_refl N)
    have h2 := hM N (Nat.le_refl N)
    have htri := ratAbs_add_le (a.seq n - a.seq N) (a.seq N)
    have heq : (a.seq n - a.seq N) + a.seq N = a.seq n := by grind
    rw [heq] at htri
    grind

def CauchySeq.const (q : Rat) : CauchySeq where
  seq := fun _ => q
  isCauchy := fun ε hε => ⟨0, fun _ _ _ _ => by
    have : q - q = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

def CauchySeq.add (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n + b.seq n
  isCauchy := fun ε hε => by
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε / 2) hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have htri := ratAbs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have heq : (a.seq m - a.seq n) + (b.seq m - b.seq n) = (a.seq m + b.seq m) - (a.seq n + b.seq n) := by grind
    rw [heq] at htri
    grind

def CauchySeq.neg (a : CauchySeq) : CauchySeq where
  seq := fun n => -(a.seq n)
  isCauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := a.isCauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by grind
    rw [heq, ratAbs_neg]
    exact hN m n hm hn

def CauchySeq.mul (a b : CauchySeq) : CauchySeq where
  seq := fun n => a.seq n * b.seq n
  isCauchy := fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    have hεa : 0 < ε / (2 * Bb) := rat_div_pos hε (by grind)
    have hεb : 0 < ε / (2 * Ba) := rat_div_pos hε (by grind)
    obtain ⟨N1, hN1⟩ := a.isCauchy (ε / (2 * Bb)) hεa
    obtain ⟨N2, hN2⟩ := b.isCauchy (ε / (2 * Ba)) hεb
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : a.seq m * b.seq m - a.seq n * b.seq n =
        (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by grind
    rw [heq]
    have htri := ratAbs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [ratAbs_mul, ratAbs_mul] at htri
    have ht1 : ratAbs (a.seq m - a.seq n) * ratAbs (b.seq m) < ε / 2 := by
      have hm1 := rat_mul_le_mul_of_nonneg_right (h := hBb m) (hc := ratAbs_nonneg (a.seq m - a.seq n))
      have hm2 := rat_mul_lt_mul_of_pos_right h1 hBb_pos
      have hcalc : (ε / (2 * Bb)) * Bb = ε / 2 := by
        rw [Rat.div_def, Rat.div_def]
        have hne : Bb ≠ 0 := by grind
        have : (2 * Bb)⁻¹ * Bb = (2 : Rat)⁻¹ := by
          have h2ne : (2 : Rat) ≠ 0 := by decide
          have hmul : (2 * Bb) * ((2 : Rat)⁻¹ * Bb⁻¹) = 1 := by
            calc (2 * Bb) * ((2 : Rat)⁻¹ * Bb⁻¹)
                = (2 * (2 : Rat)⁻¹) * (Bb * Bb⁻¹) := by grind
              _ = 1 * 1 := by rw [Rat.mul_comm 2 _, Rat.inv_mul_cancel 2 h2ne, Rat.mul_comm Bb _, Rat.inv_mul_cancel Bb hne]
              _ = 1 := by grind
          have hinv : (2 * Bb)⁻¹ = (2 : Rat)⁻¹ * Bb⁻¹ := by
            have h2b_ne : 2 * Bb ≠ 0 := by grind
            calc (2 * Bb)⁻¹ = (2 * Bb)⁻¹ * ((2 * Bb) * ((2 : Rat)⁻¹ * Bb⁻¹)) := by rw [hmul]; grind
              _ = ((2 * Bb)⁻¹ * (2 * Bb)) * ((2 : Rat)⁻¹ * Bb⁻¹) := by grind
              _ = 1 * ((2 : Rat)⁻¹ * Bb⁻¹) := by rw [Rat.inv_mul_cancel _ h2b_ne]
              _ = (2 : Rat)⁻¹ * Bb⁻¹ := by grind
          rw [hinv, Rat.mul_assoc, Rat.inv_mul_cancel Bb hne]; grind
        calc ε * (2 * Bb)⁻¹ * Bb = ε * ((2 * Bb)⁻¹ * Bb) := by grind
          _ = ε * (2 : Rat)⁻¹ := by rw [this]
      grind
    have ht2 : ratAbs (a.seq n) * ratAbs (b.seq m - b.seq n) < ε / 2 := by
      have hm1 := Rat.mul_le_mul_of_nonneg_left (hBa n) (ratAbs_nonneg (b.seq m - b.seq n))
      have hm2 := rat_mul_lt_mul_of_pos_left h2 hBa_pos
      have hcalc : Ba * (ε / (2 * Ba)) = ε / 2 := by
        rw [Rat.div_def, Rat.div_def]
        have hne : Ba ≠ 0 := by grind
        have : Ba * (2 * Ba)⁻¹ = (2 : Rat)⁻¹ := by
          have h2ne : (2 : Rat) ≠ 0 := by decide
          have hmul : (2 * Ba) * ((2 : Rat)⁻¹ * Ba⁻¹) = 1 := by
            calc (2 * Ba) * ((2 : Rat)⁻¹ * Ba⁻¹)
                = (2 * (2 : Rat)⁻¹) * (Ba * Ba⁻¹) := by grind
              _ = 1 * 1 := by rw [Rat.mul_comm 2 _, Rat.inv_mul_cancel 2 h2ne, Rat.mul_comm Ba _, Rat.inv_mul_cancel Ba hne]
              _ = 1 := by grind
          have hinv : (2 * Ba)⁻¹ = (2 : Rat)⁻¹ * Ba⁻¹ := by
            have h2a_ne : 2 * Ba ≠ 0 := by grind
            calc (2 * Ba)⁻¹ = (2 * Ba)⁻¹ * ((2 * Ba) * ((2 : Rat)⁻¹ * Ba⁻¹)) := by rw [hmul]; grind
              _ = ((2 * Ba)⁻¹ * (2 * Ba)) * ((2 : Rat)⁻¹ * Ba⁻¹) := by grind
              _ = 1 * ((2 : Rat)⁻¹ * Ba⁻¹) := by rw [Rat.inv_mul_cancel _ h2a_ne]
              _ = (2 : Rat)⁻¹ * Ba⁻¹ := by grind
          rw [hinv]
          calc Ba * ((2 : Rat)⁻¹ * Ba⁻¹) = (2 : Rat)⁻¹ * (Ba⁻¹ * Ba) := by grind
            _ = (2 : Rat)⁻¹ * 1 := by rw [Rat.inv_mul_cancel Ba hne]
            _ = (2 : Rat)⁻¹ := by grind
        calc Ba * (ε * (2 * Ba)⁻¹) = ε * (Ba * (2 * Ba)⁻¹) := by grind
          _ = ε * (2 : Rat)⁻¹ := by rw [this]
      grind
    grind

/-- The real numbers, constructed as Cauchy sequences of rationals modulo equivalence. -/
def Real : Type := Quotient cauchySetoid

namespace Real

def ofRat (q : Rat) : Real := Quotient.mk cauchySetoid (CauchySeq.const q)

instance : OfNat Real n where
  ofNat := ofRat (n : Rat)

theorem add_resp {a₁ a₂ b₁ b₂ : CauchySeq} (ha : a₁.Equiv a₂) (hb : b₁.Equiv b₂) :
    (a₁.add b₁).Equiv (a₂.add b₂) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
  obtain ⟨N1, hN1⟩ := ha (ε / 2) hε2
  obtain ⟨N2, hN2⟩ := hb (ε / 2) hε2
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri := ratAbs_add_le (a₁.seq n - a₂.seq n) (b₁.seq n - b₂.seq n)
  have heq : (a₁.seq n - a₂.seq n) + (b₁.seq n - b₂.seq n) =
      (a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n) := by grind
  rw [heq] at htri
  change ratAbs ((a₁.seq n + b₁.seq n) - (a₂.seq n + b₂.seq n)) < ε
  grind

theorem neg_resp {a₁ a₂ : CauchySeq} (ha : a₁.Equiv a₂) :
    a₁.neg.Equiv a₂.neg := by
  intro ε hε
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (-a₁.seq n - -a₂.seq n) < ε
  have heq : -a₁.seq n - -a₂.seq n = -(a₁.seq n - a₂.seq n) := by grind
  rw [heq, ratAbs_neg]
  exact hN n hn

theorem mul_resp {a₁ a₂ b₁ b₂ : CauchySeq} (ha : a₁.Equiv a₂) (hb : b₁.Equiv b₂) :
    (a₁.mul b₁).Equiv (a₂.mul b₂) := by
  intro ε hε
  obtain ⟨Ba, hBa_pos, hBa⟩ := a₂.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b₁.bounded
  have hεa : 0 < ε / (2 * Bb) := rat_div_pos hε (by grind)
  have hεb : 0 < ε / (2 * Ba) := rat_div_pos hε (by grind)
  obtain ⟨N1, hN1⟩ := ha (ε / (2 * Bb)) hεa
  obtain ⟨N2, hN2⟩ := hb (ε / (2 * Ba)) hεb
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change ratAbs (a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n) < ε
  have heq : a₁.seq n * b₁.seq n - a₂.seq n * b₂.seq n =
      (a₁.seq n - a₂.seq n) * b₁.seq n + a₂.seq n * (b₁.seq n - b₂.seq n) := by grind
  rw [heq]
  have htri := ratAbs_add_le ((a₁.seq n - a₂.seq n) * b₁.seq n) (a₂.seq n * (b₁.seq n - b₂.seq n))
  rw [ratAbs_mul, ratAbs_mul] at htri
  have ht1 : ratAbs (a₁.seq n - a₂.seq n) * ratAbs (b₁.seq n) < ε / 2 := by
    have hm1 := Rat.mul_le_mul_of_nonneg_left (hBb n) (ratAbs_nonneg (a₁.seq n - a₂.seq n))
    have hm2 := rat_mul_lt_mul_of_pos_right h1 hBb_pos
    have hcalc : (ε / (2 * Bb)) * Bb = ε / 2 := by
      have hne : Bb ≠ 0 := by grind
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h2b_ne : 2 * Bb ≠ 0 := by grind
      rw [Rat.div_def, Rat.div_def]
      have hinv : (2 * Bb)⁻¹ = (2 : Rat)⁻¹ * Bb⁻¹ := by
        have hmul : (2 * Bb) * ((2 : Rat)⁻¹ * Bb⁻¹) = 1 := by
          calc (2 * Bb) * ((2 : Rat)⁻¹ * Bb⁻¹)
              = (2 * (2 : Rat)⁻¹) * (Bb * Bb⁻¹) := by grind
            _ = 1 * 1 := by rw [Rat.mul_comm 2 _, Rat.inv_mul_cancel 2 h2ne, Rat.mul_comm Bb _, Rat.inv_mul_cancel Bb hne]
            _ = 1 := by grind
        calc (2 * Bb)⁻¹ = (2 * Bb)⁻¹ * ((2 * Bb) * ((2 : Rat)⁻¹ * Bb⁻¹)) := by rw [hmul]; grind
          _ = ((2 * Bb)⁻¹ * (2 * Bb)) * ((2 : Rat)⁻¹ * Bb⁻¹) := by grind
          _ = 1 * ((2 : Rat)⁻¹ * Bb⁻¹) := by rw [Rat.inv_mul_cancel _ h2b_ne]
          _ = (2 : Rat)⁻¹ * Bb⁻¹ := by grind
      rw [hinv]
      calc ε * ((2 : Rat)⁻¹ * Bb⁻¹) * Bb = ε * (2 : Rat)⁻¹ * (Bb⁻¹ * Bb) := by grind
        _ = ε * (2 : Rat)⁻¹ * 1 := by rw [Rat.inv_mul_cancel Bb hne]
        _ = ε * (2 : Rat)⁻¹ := by grind
    grind
  have ht2 : ratAbs (a₂.seq n) * ratAbs (b₁.seq n - b₂.seq n) < ε / 2 := by
    have hm1 := rat_mul_le_mul_of_nonneg_right (hBa n) (ratAbs_nonneg (b₁.seq n - b₂.seq n))
    have hm2 := rat_mul_lt_mul_of_pos_left h2 hBa_pos
    have hcalc : Ba * (ε / (2 * Ba)) = ε / 2 := by
      have hne : Ba ≠ 0 := by grind
      have h2ne : (2 : Rat) ≠ 0 := by decide
      have h2a_ne : 2 * Ba ≠ 0 := by grind
      rw [Rat.div_def, Rat.div_def]
      have hinv : (2 * Ba)⁻¹ = (2 : Rat)⁻¹ * Ba⁻¹ := by
        have hmul : (2 * Ba) * ((2 : Rat)⁻¹ * Ba⁻¹) = 1 := by
          calc (2 * Ba) * ((2 : Rat)⁻¹ * Ba⁻¹)
              = (2 * (2 : Rat)⁻¹) * (Ba * Ba⁻¹) := by grind
            _ = 1 * 1 := by rw [Rat.mul_comm 2 _, Rat.inv_mul_cancel 2 h2ne, Rat.mul_comm Ba _, Rat.inv_mul_cancel Ba hne]
            _ = 1 := by grind
        calc (2 * Ba)⁻¹ = (2 * Ba)⁻¹ * ((2 * Ba) * ((2 : Rat)⁻¹ * Ba⁻¹)) := by rw [hmul]; grind
          _ = ((2 * Ba)⁻¹ * (2 * Ba)) * ((2 : Rat)⁻¹ * Ba⁻¹) := by grind
          _ = 1 * ((2 : Rat)⁻¹ * Ba⁻¹) := by rw [Rat.inv_mul_cancel _ h2a_ne]
          _ = (2 : Rat)⁻¹ * Ba⁻¹ := by grind
      rw [hinv]
      calc Ba * (ε * ((2 : Rat)⁻¹ * Ba⁻¹)) = ε * (2 : Rat)⁻¹ * (Ba⁻¹ * Ba) := by grind
        _ = ε * (2 : Rat)⁻¹ * 1 := by rw [Rat.inv_mul_cancel Ba hne]
        _ = ε * (2 : Rat)⁻¹ := by grind
    grind
  grind

def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk cauchySetoid (a.add b))
    (fun _ _ _ _ ha hb => Quotient.sound (add_resp ha hb))

def neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk cauchySetoid a.neg)
    (fun _ _ ha => Quotient.sound (neg_resp ha))

def mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk cauchySetoid (a.mul b))
    (fun _ _ _ _ ha hb => Quotient.sound (mul_resp ha hb))

instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨fun a b => add a (neg b)⟩
instance : Mul Real := ⟨mul⟩

theorem add_comm (a b : Real) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
    have : (x.seq n + y.seq n) - (y.seq n + x.seq n) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem add_assoc (a b c : Real) : (a + b) + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
    have : ((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n)) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem zero_add (a : Real) : (0 : Real) + a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (((0 : Rat) + x.seq n) - x.seq n) < ε
    have : ((0 : Rat) + x.seq n) - x.seq n = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem add_zero (a : Real) : a + (0 : Real) = a := by
  rw [add_comm, zero_add]

theorem add_neg (a : Real) : a + (-a) = (0 : Real) :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((x.seq n + -x.seq n) - (0 : Rat)) < ε
    have : (x.seq n + -x.seq n) - (0 : Rat) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem sub_eq_add_neg (a b : Real) : a - b = a + (-b) := rfl

theorem mul_comm (a b : Real) : a * b = b * a :=
  Quotient.inductionOn₂ a b fun x y => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((x.seq n * y.seq n) - (y.seq n * x.seq n)) < ε
    have : (x.seq n * y.seq n) - (y.seq n * x.seq n) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem mul_assoc (a b c : Real) : (a * b) * c = a * (b * c) :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (((x.seq n * y.seq n) * z.seq n) - (x.seq n * (y.seq n * z.seq n))) < ε
    have : ((x.seq n * y.seq n) * z.seq n) - (x.seq n * (y.seq n * z.seq n)) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem one_mul (a : Real) : (1 : Real) * a = a :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (((1 : Rat) * x.seq n) - x.seq n) < ε
    have : ((1 : Rat) * x.seq n) - x.seq n = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem mul_one (a : Real) : a * (1 : Real) = a := by
  rw [mul_comm, one_mul]

theorem zero_mul (a : Real) : (0 : Real) * a = (0 : Real) :=
  Quotient.inductionOn a fun x => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs (((0 : Rat) * x.seq n) - (0 : Rat)) < ε
    have : ((0 : Rat) * x.seq n) - (0 : Rat) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem mul_zero (a : Real) : a * (0 : Real) = (0 : Real) := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Real) : a * (b + c) = a * b + a * c :=
  Quotient.inductionOn₃ a b c fun x y z => Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change ratAbs ((x.seq n * (y.seq n + z.seq n)) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
    have : (x.seq n * (y.seq n + z.seq n)) - (x.seq n * y.seq n + x.seq n * z.seq n) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem right_distrib (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem ofRat_add (p q : Rat) : ofRat (p + q) = ofRat p + ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs ((p + q) - (p + q)) < ε
    have : (p + q) - (p + q) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem ofRat_mul (p q : Rat) : ofRat (p * q) = ofRat p * ofRat q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs ((p * q) - (p * q)) < ε
    have : (p * q) - (p * q) = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

theorem ofRat_neg (p : Rat) : ofRat (-p) = -(ofRat p) :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change ratAbs (-p - -p) < ε
    have : -p - -p = 0 := by grind
    rw [this]; unfold ratAbs; grind⟩

/-- Order on Cauchy sequences: `a ≤ b` iff `∀ ε > 0, ∃ N, ∀ n ≥ N, a n ≤ b n + ε`. -/
def cauchyLe (a b : CauchySeq) : Prop :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem le_resp {a₁ a₂ b₁ b₂ : CauchySeq} (ha : a₁.Equiv a₂) (hb : b₁.Equiv b₂) :
    cauchyLe a₁ b₁ = cauchyLe a₂ b₂ := by
  apply propext
  constructor
  · intro h ε hε
    have hε3 : 0 < ε / 3 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := ha (ε / 3) hε3
    obtain ⟨N2, hN2⟩ := hb (ε / 3) hε3
    obtain ⟨N3, hN3⟩ := h (ε / 3) hε3
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have h1 := (ratAbs_lt_iff _ _).mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have h2 := (ratAbs_lt_iff _ _).mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))
    have h3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    grind
  · intro h ε hε
    have hε3 : 0 < ε / 3 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := ha (ε / 3) hε3
    obtain ⟨N2, hN2⟩ := hb (ε / 3) hε3
    obtain ⟨N3, hN3⟩ := h (ε / 3) hε3
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have h1 := (ratAbs_lt_iff _ _).mp (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have h2 := (ratAbs_lt_iff _ _).mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn))
    have h3 := hN3 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
    grind

def le : Real → Real → Prop :=
  Quotient.lift₂ cauchyLe (fun _ _ _ _ ha hb => le_resp ha hb)

instance : LE Real := ⟨le⟩
instance : LT Real := ⟨fun a b => a ≤ b ∧ a ≠ b⟩

theorem le_refl (a : Real) : a ≤ a :=
  Quotient.inductionOn a fun x ε hε => ⟨0, fun n _ => by grind⟩

theorem le_trans {a b c : Real} : a ≤ b → b ≤ c → a ≤ c :=
  Quotient.inductionOn₃ a b c fun x y z hxy hyz ε hε => by
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := hxy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := hyz (ε / 2) hε2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    grind

theorem le_antisymm {a b : Real} : a ≤ b → b ≤ a → a = b :=
  Quotient.inductionOn₂ a b fun x y hxy hyx => Quotient.sound fun ε hε => by
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := hxy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := hyx (ε / 2) hε2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [ratAbs_lt_iff]
    grind

theorem le_total (a b : Real) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b fun x y => by
    by_cases h : cauchyLe x y
    · exact Or.inl h
    · right
      -- ¬ cauchyLe x y means ∃ δ > 0, ∀ N, ∃ n ≥ N, x n > y n + δ
      have hneg : ∃ δ : Rat, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ y.seq n + δ < x.seq n := by
        apply Classical.byContradiction
        intro hc
        apply h
        intro δ hδ
        apply Classical.byContradiction
        intro hN
        apply hc
        refine ⟨δ, hδ, fun N => ?_⟩
        apply Classical.byContradiction
        intro hn
        apply hN
        refine ⟨N, fun n hle => ?_⟩
        apply Classical.byContradiction
        intro hgt
        apply hn
        exact ⟨n, hle, by grind⟩
      obtain ⟨δ, hδ, hinf⟩ := hneg
      intro ε hε
      have hδ4 : 0 < δ / 4 := rat_div_pos hδ (by decide)
      obtain ⟨Nx, hNx⟩ := x.isCauchy (δ / 4) hδ4
      obtain ⟨Ny, hNy⟩ := y.isCauchy (δ / 4) hδ4
      let N := max Nx Ny
      obtain ⟨m, hmN, hm⟩ := hinf N
      refine ⟨N, fun n hn => ?_⟩
      have hx := (ratAbs_lt_iff _ _).mp (hNx m n (Nat.le_trans (Nat.le_max_left _ _) hmN) (Nat.le_trans (Nat.le_max_left _ _) hn))
      have hy := (ratAbs_lt_iff _ _).mp (hNy m n (Nat.le_trans (Nat.le_max_right _ _) hmN) (Nat.le_trans (Nat.le_max_right _ _) hn))
      grind

theorem add_le_add {a b c d : Real} : a ≤ b → c ≤ d → a + c ≤ b + d :=
  Quotient.inductionOn₂ a b fun x y =>
  Quotient.inductionOn₂ c d fun z w hxy hzw ε hε => by
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := hxy (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := hzw (ε / 2) hε2
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change x.seq n + z.seq n ≤ (y.seq n + w.seq n) + ε
    grind

theorem neg_le_neg {a b : Real} : a ≤ b → -b ≤ -a :=
  Quotient.inductionOn₂ a b fun x y hxy ε hε => by
    obtain ⟨N, hN⟩ := hxy ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    change -y.seq n ≤ -x.seq n + ε
    grind

theorem mul_nonneg {a b : Real} : (0 : Real) ≤ a → (0 : Real) ≤ b → (0 : Real) ≤ a * b :=
  Quotient.inductionOn₂ a b fun x y hx hy ε hε => by
    obtain ⟨Bx, hBx_pos, hBx⟩ := x.bounded
    obtain ⟨By, hBy_pos, hBy⟩ := y.bounded
    have hB : 0 < Bx + By + 1 := by grind
    have hδ : 0 < ε / (Bx + By + 1) := rat_div_pos hε hB
    obtain ⟨N1, hN1⟩ := hx (ε / (Bx + By + 1)) hδ
    obtain ⟨N2, hN2⟩ := hy (ε / (Bx + By + 1)) hδ
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    dsimp [CauchySeq.const] at h1 h2
    change (0 : Rat) ≤ x.seq n * y.seq n + ε
    let δ := ε / (Bx + By + 1)
    have hδ_pos : 0 < δ := hδ
    have h1' : -δ ≤ x.seq n := by grind
    have h2' : -δ ≤ y.seq n := by grind
    have hbx := (ratAbs_le_iff _ _).mp (hBx n)
    have hby := (ratAbs_le_iff _ _).mp (hBy n)
    -- If x_n ≥ 0 and y_n ≥ 0, done; else bound negative product
    by_cases hxn : 0 ≤ x.seq n
    · by_cases hyn : 0 ≤ y.seq n
      · have := rat_mul_nonneg hxn hyn; grind
      · have hprod : (-y.seq n) * x.seq n ≤ δ * Bx :=
          rat_mul_le_mul (by grind) (by grind) hxn (by grind)
        have hδBx : δ * Bx ≤ ε := by
          have : δ * Bx ≤ δ * (Bx + By + 1) :=
            Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
          rw [rat_div_mul_cancel ε (by grind)] at this
          exact this
        grind
    · by_cases hyn : 0 ≤ y.seq n
      · have hprod : (-x.seq n) * y.seq n ≤ δ * By :=
          rat_mul_le_mul (by grind) (by grind) hyn (by grind)
        have hδBy : δ * By ≤ ε := by
          have : δ * By ≤ δ * (Bx + By + 1) :=
            Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
          rw [rat_div_mul_cancel ε (by grind)] at this
          exact this
        grind
      · have := rat_mul_nonneg (a := -x.seq n) (b := -y.seq n) (by grind) (by grind)
        grind

theorem ofRat_le {p q : Rat} (h : p ≤ q) : ofRat p ≤ ofRat q := by
  intro ε hε
  exact ⟨0, fun _ _ => by change p ≤ q + ε; grind⟩

theorem ofRat_lt {p q : Rat} (h : p < q) : ofRat p < ofRat q := by
  refine ⟨ofRat_le (by grind), fun heq => ?_⟩
  have hev := Quotient.exact heq
  have hpos : 0 < q - p := by grind
  obtain ⟨N, hN⟩ := hev (q - p) hpos
  have h0 := hN N (Nat.le_refl N)
  change ratAbs (p - q) < q - p at h0
  rw [ratAbs_lt_iff] at h0
  grind

/-! ### Derived Real ordered-ring lemmas -/

theorem neg_add (a : Real) : (-a) + a = 0 := by rw [add_comm, add_neg]

theorem neg_neg (a : Real) : -(-a) = a := by
  have h1 : (-(-a)) + (-a) = 0 := neg_add (-a)
  have h2 : a + (-a) = 0 := add_neg a
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + ((-a) + a) := by rw [neg_add]
    _ = (-(-a) + (-a)) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [h1]
    _ = a := zero_add a

theorem neg_mul (a b : Real) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg, zero_mul]
  calc (-a) * b = 0 + (-a) * b := (zero_add _).symm
    _ = (-(a * b) + a * b) + (-a) * b := by rw [neg_add]
    _ = -(a * b) + (a * b + (-a) * b) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _

theorem mul_neg (a b : Real) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (a b : Real) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_add_rev (a b : Real) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    calc (a + b) + ((-a) + (-b))
        = (a + (-a)) + (b + (-b)) := by
          rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg, add_neg]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + ((-a) + (-b))) := by rw [h]
    _ = (-(a + b) + (a + b)) + ((-a) + (-b)) := (add_assoc _ _ _).symm
    _ = 0 + ((-a) + (-b)) := by rw [neg_add]
    _ = (-a) + (-b) := zero_add _

theorem sub_self (a : Real) : a - a = 0 := add_neg a

theorem sub_nonneg_of_le {a b : Real} (h : a ≤ b) : (0 : Real) ≤ b - a := by
  have := add_le_add h (le_refl (-a))
  rw [add_neg] at this
  exact this

theorem le_of_sub_nonneg {a b : Real} (h : (0 : Real) ≤ b - a) : a ≤ b := by
  have := add_le_add h (le_refl a)
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add, add_zero] at this
  exact this

theorem add_le_add_left {a b : Real} (h : a ≤ b) (c : Real) : c + a ≤ c + b :=
  add_le_add (le_refl c) h

theorem add_le_add_right {a b : Real} (h : a ≤ b) (c : Real) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

theorem mul_le_mul_of_nonneg_left {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) :
    c * a ≤ c * b := by
  have h1 : (0 : Real) ≤ c * (b - a) := mul_nonneg hc (sub_nonneg_of_le h)
  have h2 : c * (b - a) = c * b - c * a := by
    rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]
  rw [h2] at h1
  exact le_of_sub_nonneg h1

theorem mul_le_mul_of_nonneg_right {a b c : Real} (h : a ≤ b) (hc : (0 : Real) ≤ c) :
    a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem neg_zero : -(0 : Real) = (0 : Real) := by
  have h := add_neg (0 : Real)
  rw [zero_add] at h
  exact h

theorem sq_nonneg (a : Real) : (0 : Real) ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by
      have := neg_le_neg h
      rw [neg_zero] at this; exact this
    rw [← neg_mul_neg]
    exact mul_nonneg hn hn

theorem lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨le_trans h1 h2.1, fun heq => h2.2 (le_antisymm h2.1 (heq ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨le_trans h1.1 h2, fun heq => h1.2 (le_antisymm h1.1 (heq ▸ h2))⟩

theorem lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_le_of_lt h1.1 h2

theorem not_le_of_lt {a b : Real} (h : a < b) : ¬ (b ≤ a) :=
  fun hba => h.2 (le_antisymm h.1 hba)

theorem lt_of_not_le {a b : Real} (h : ¬ (a ≤ b)) : b < a :=
  match le_total a b with
  | Or.inl hab => absurd hab h
  | Or.inr hba => ⟨hba, fun heq => h (heq ▸ le_refl a)⟩

theorem add_lt_add_left {a b : Real} (h : a < b) (c : Real) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, fun heq => h.2 ?_⟩
  have : (-c) + (c + a) = (-c) + (c + b) := congrArg ((-c) + ·) heq
  rw [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at this
  exact this

theorem add_lt_add_right {a b : Real} (h : a < b) (c : Real) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : Real} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem sq_le_sq_of_nonneg {a b : Real} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  mul_le_mul hab hab ha (le_trans ha hab)

theorem le_of_sq_le_sq {a b : Real} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  cases le_total a b with
  | inl hab => exact hab
  | inr hba =>
    have h1 : b * b ≤ a * a := sq_le_sq_of_nonneg hb hba
    have heq : a * a = b * b := le_antisymm h h1
    -- (a - b)(a + b) = 0 with a ≥ b ≥ 0
    by_cases hne : a = b
    · rw [hne]; exact le_refl b
    · -- a > b ≥ 0 ⇒ a * a > b * b, contradiction
      have hba_lt : b < a := ⟨hba, fun e => hne e.symm⟩
      -- (a - b) > 0 and (a + b) > 0
      have hdiff_pos : 0 < a - b := by
        have := add_lt_add_right hba_lt (-b)
        rw [add_neg] at this; exact this
      have hsum_pos : 0 < a + b := by
        have h1' := lt_of_le_of_lt hb hba_lt
        have h2' := add_lt_add_right h1' b
        rw [zero_add] at h2'
        exact lt_of_le_of_lt hb h2'
      -- wait: prove a * a > b * b directly from positivity of product
      have hdiff_le : (a - b) * (a - b) ≤ (a - b) * (a + b) := by
        have hle : a - b ≤ a + b := by
          have : -b ≤ b := by
            have := neg_le_neg hb
            rw [neg_zero] at this
            exact le_trans this hb
          exact add_le_add_left this a
        exact mul_le_mul_of_nonneg_left hle hdiff_pos.1
      have hprod_zero : (a - b) * (a + b) = 0 := by
        have : (a - b) * (a + b) = a * a - b * b := by
          rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib, neg_mul, neg_mul]
          rw [add_assoc, ← add_assoc (a * b) (-(b * a)) (-(b * b)), mul_comm b a, add_neg, zero_add]
          rfl
        rw [this, heq, sub_self]
      rw [hprod_zero] at hdiff_le
      have hsq0 : (a - b) * (a - b) = 0 := le_antisymm hdiff_le (sq_nonneg (a - b))
      -- If x * x = 0 in Real, then x = 0
      have hx0 : ∀ x : Real, x * x = 0 → x = 0 := fun x hx => by
        refine Quotient.inductionOn x (fun s hs => Quotient.sound fun ε hε => ?_) hx
        have hε2 : 0 < ε * ε := rat_mul_pos hε hε
        have hev := Quotient.exact hs
        obtain ⟨N, hN⟩ := hev (ε * ε) hε2
        refine ⟨N, fun n hn => ?_⟩
        have h0 := hN n hn
        change ratAbs (s.seq n * s.seq n - 0) < ε * ε at h0
        have hsub0 : s.seq n * s.seq n - 0 = s.seq n * s.seq n := by grind
        rw [hsub0, ratAbs_mul] at h0
        apply Classical.byContradiction
        intro hge
        have hsub0' : s.seq n - 0 = s.seq n := by grind
        change ¬ ratAbs (s.seq n - 0) < ε at hge
        rw [hsub0'] at hge
        have hle' : ε ≤ ratAbs (s.seq n) := by grind
        have := rat_mul_le_mul hle' hle' (by grind) (ratAbs_nonneg _)
        grind
      have hab0 := hx0 (a - b) hsq0
      have : a = b := by
        calc a = (a - b) + b := by rw [sub_eq_add_neg, add_assoc, neg_add, add_zero]
          _ = 0 + b := by rw [hab0]
          _ = b := zero_add b
      exact absurd this hne

theorem lt_of_sq_lt_sq {a b : Real} (hb : 0 ≤ b) (h : a * a < b * b) : a < b :=
  ⟨le_of_sq_le_sq hb h.1, fun heq => h.2 (by rw [heq])⟩

theorem mul_pos {a b : Real} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  -- if a > 0 and b > 0 and a * b = 0, contradiction via Cauchy sequences
  have h : ∀ x y : Real, 0 < x → 0 < y → x * y ≠ 0 := fun x y hx hy => by
    refine Quotient.inductionOn₂ x y (fun sx sy hsx hsy hxy => ?_) hx hy
    have hpos : ∀ s : CauchySeq, (0 : Real) < Quotient.mk cauchySetoid s →
        ∃ δ : Rat, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ s.seq n := by
      intro s hs
      have hne : ¬ (CauchySeq.const 0).Equiv s := fun hev => hs.2 (Quotient.sound hev)
      -- ¬ Equiv ⇒ ∃ δ > 0, ∀ N, ∃ n ≥ N, |s n| ≥ δ
      have hex : ∃ δ : Rat, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ δ ≤ ratAbs (s.seq n) := by
        apply Classical.byContradiction
        intro hc
        apply hne
        intro ε hε
        apply Classical.byContradiction
        intro hN
        apply hc
        refine ⟨ε, hε, fun N => ?_⟩
        apply Classical.byContradiction
        intro hn
        apply hN
        refine ⟨N, fun n hle => ?_⟩
        apply Classical.byContradiction
        intro hge
        apply hn
        refine ⟨n, hle, ?_⟩
        change ¬ ratAbs (0 - s.seq n) < ε at hge
        have : (0 : Rat) - s.seq n = -s.seq n := by grind
        rw [this, ratAbs_neg] at hge
        grind
      obtain ⟨δ, hδ, hinf⟩ := hex
      have hδ4 : 0 < δ / 4 := rat_div_pos hδ (by decide)
      obtain ⟨N1, hN1⟩ := s.isCauchy (δ / 4) hδ4
      obtain ⟨N2, hN2⟩ := hs.1 (δ / 4) hδ4
      let N := max N1 N2
      obtain ⟨m, hmN, hm⟩ := hinf N
      have hsm_lo := hN2 m (Nat.le_trans (Nat.le_max_right _ _) hmN)
      dsimp [CauchySeq.const] at hsm_lo
      have hsm_pos : δ ≤ s.seq m := by
        unfold ratAbs at hm
        split at hm <;> grind
      refine ⟨δ / 2, rat_div_pos hδ (by decide), N, fun n hn => ?_⟩
      have hc := (ratAbs_lt_iff _ _).mp (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hmN) (Nat.le_trans (Nat.le_max_left _ _) hn))
      grind
    obtain ⟨dx, hdx, Nx, hNx⟩ := hpos sx hsx
    obtain ⟨dy, hdy, Ny, hNy⟩ := hpos sy hsy
    have hev := Quotient.exact hxy
    have hdxdy : 0 < dx * dy := rat_mul_pos hdx hdy
    obtain ⟨N0, hN0⟩ := hev (dx * dy) hdxdy
    let n := max N0 (max Nx Ny)
    have hx' := hNx n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hy' := hNy n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have h0 := hN0 n (Nat.le_max_left _ _)
    change ratAbs (sx.seq n * sy.seq n - 0) < dx * dy at h0
    have hmul := rat_mul_le_mul hx' hy' (by grind) (by grind)
    rw [ratAbs_lt_iff] at h0
    grind
  exact h a b ha hb heq.symm

/-! ### Square root on Real via `Nat.sqrt` -/

def ratNonnegPart (q : Rat) : Rat := if q ≤ 0 then 0 else q

theorem ratNonnegPart_nonneg (q : Rat) : 0 ≤ ratNonnegPart q := by
  unfold ratNonnegPart; split <;> grind

theorem ratNonnegPart_sub_le (a b : Rat) :
    ratAbs (ratNonnegPart a - ratNonnegPart b) ≤ ratAbs (a - b) := by
  unfold ratNonnegPart ratAbs
  by_cases ha : a ≤ 0 <;> by_cases hb : b ≤ 0 <;> simp [ha, hb] <;> (try split) <;> (try split) <;> grind

/-- Rational lower approximation to `√q` with step `1/(n+1)` using `Nat.sqrt`. -/
def ratSqrtApprox (q : Rat) (n : Nat) : Rat :=
  let r := ratNonnegPart q
  let k := n + 1
  let m := Nat.sqrt (r.num.toNat * k * k / r.den)
  (m : Rat) / (k : Rat)

theorem ratSqrtApprox_nonneg (q : Rat) (n : Nat) : 0 ≤ ratSqrtApprox q n := by
  unfold ratSqrtApprox
  have h1 : (0 : Rat) ≤ (Nat.sqrt ((ratNonnegPart q).num.toNat * (n + 1) * (n + 1) / (ratNonnegPart q).den) : Rat) :=
    rat_natCast_nonneg _
  have h2 : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
  rw [Rat.div_def]
  exact rat_mul_nonneg h1 (by have := rat_inv_pos h2; grind)

theorem rat_eq_num_div_den (r : Rat) (hr : 0 ≤ r) :
    r = (r.num.toNat : Rat) / (r.den : Rat) := by
  have hnum_nonneg : 0 ≤ r.num := by
    have := (Rat.le_iff 0 r).mp hr
    change (0 : Int) * (r.den : Int) ≤ r.num * 1 at this
    omega
  have htoNat : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg hnum_nonneg
  have hcast : ((r.num.toNat : Nat) : Rat) = (r.num : Rat) := by
    rw [Rat.eq_iff_mul_eq_mul]
    change (r.num.toNat : Int) * 1 = r.num * 1
    omega
  rw [hcast, ← Rat.mkRat_eq_div, Rat.mkRat_self]

theorem ratSqrtApprox_sq_le (q : Rat) (n : Nat) :
    ratSqrtApprox q n * ratSqrtApprox q n ≤ ratNonnegPart q := by
  unfold ratSqrtApprox
  let r := ratNonnegPart q
  have hr : 0 ≤ r := ratNonnegPart_nonneg q
  let k := n + 1
  have hk_pos : 0 < k := Nat.succ_pos n
  have hk_rat : (0 : Rat) < (k : Rat) := rat_natCast_pos hk_pos
  have hd_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hd_rat : (0 : Rat) < (r.den : Rat) := rat_natCast_pos hd_pos
  let m := Nat.sqrt (r.num.toNat * k * k / r.den)
  have hm_sq : m * m ≤ r.num.toNat * k * k / r.den := Nat.sqrt_le _
  have hm_mul : m * m * r.den ≤ r.num.toNat * k * k := by
    have h1 := Nat.mul_le_mul_right r.den hm_sq
    have h2 : (r.num.toNat * k * k / r.den) * r.den ≤ r.num.toNat * k * k := Nat.div_mul_le_self _ _
    exact Nat.le_trans h1 h2
  have hm_rat : ((m : Rat) * (m : Rat)) * (r.den : Rat) ≤ ((r.num.toNat : Rat) * (k : Rat)) * (k : Rat) := by
    have := rat_natCast_le hm_mul
    simpa [rat_natCast_mul] using this
  have hr_eq : r = (r.num.toNat : Rat) / (r.den : Rat) := rat_eq_num_div_den r hr
  change ((m : Rat) / (k : Rat)) * ((m : Rat) / (k : Rat)) ≤ r
  rw [hr_eq]
  have hkk : (0 : Rat) < (k : Rat) * (k : Rat) := rat_mul_pos hk_rat hk_rat
  have h1 : ((m : Rat) / (k : Rat)) * ((m : Rat) / (k : Rat)) =
      ((m : Rat) * (m : Rat)) / ((k : Rat) * (k : Rat)) := by
    rw [Rat.div_def, Rat.div_def]
    have hk_ne : (k : Rat) ≠ 0 := by grind
    have hkk_ne : (k : Rat) * (k : Rat) ≠ 0 := by grind
    have hinv : ((k : Rat) * (k : Rat))⁻¹ = (k : Rat)⁻¹ * (k : Rat)⁻¹ := by
      have hmul : ((k : Rat) * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)⁻¹) = 1 := by
        calc ((k : Rat) * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)⁻¹)
            = ((k : Rat)⁻¹ * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)) := by grind
          _ = 1 * 1 := by rw [Rat.inv_mul_cancel _ hk_ne]
          _ = 1 := by grind
      calc ((k : Rat) * (k : Rat))⁻¹
          = ((k : Rat) * (k : Rat))⁻¹ * (((k : Rat) * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)⁻¹)) := by rw [hmul]; grind
        _ = (((k : Rat) * (k : Rat))⁻¹ * ((k : Rat) * (k : Rat))) * ((k : Rat)⁻¹ * (k : Rat)⁻¹) := by grind
        _ = 1 * ((k : Rat)⁻¹ * (k : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hkk_ne]
        _ = (k : Rat)⁻¹ * (k : Rat)⁻¹ := by grind
    rw [hinv]; grind
  rw [h1, rat_div_le_iff hkk]
  rw [Rat.div_def]
  have h2 : ((m : Rat) * (m : Rat)) * (r.den : Rat) ≤ (r.num.toNat : Rat) * ((k : Rat) * (k : Rat)) := by
    grind
  have h3 := (rat_le_div_iff hd_rat).mpr h2
  rw [Rat.div_def] at h3
  grind

theorem ratSqrtApprox_lt_succ_sq (q : Rat) (n : Nat) :
    ratNonnegPart q < (ratSqrtApprox q n + 1 / ((n + 1 : Nat) : Rat)) *
      (ratSqrtApprox q n + 1 / ((n + 1 : Nat) : Rat)) := by
  unfold ratSqrtApprox
  let r := ratNonnegPart q
  have hr : 0 ≤ r := ratNonnegPart_nonneg q
  let k := n + 1
  have hk_pos : 0 < k := Nat.succ_pos n
  have hk_rat : (0 : Rat) < (k : Rat) := rat_natCast_pos hk_pos
  have hd_pos : 0 < r.den := Nat.pos_of_ne_zero r.den_nz
  have hd_rat : (0 : Rat) < (r.den : Rat) := rat_natCast_pos hd_pos
  let m := Nat.sqrt (r.num.toNat * k * k / r.den)
  have hm_lt : r.num.toNat * k * k / r.den < (m + 1) * (m + 1) := Nat.lt_succ_sqrt _
  have hm_mul : r.num.toNat * k * k < (m + 1) * (m + 1) * r.den := by
    have h1 : r.num.toNat * k * k / r.den + 1 ≤ (m + 1) * (m + 1) := hm_lt
    have h2 : r.num.toNat * k * k < (r.num.toNat * k * k / r.den + 1) * r.den := by
      have hdiv := Nat.div_add_mod (r.num.toNat * k * k) r.den
      have hmod := Nat.mod_lt (r.num.toNat * k * k) hd_pos
      have : (r.num.toNat * k * k / r.den + 1) * r.den =
          r.den * (r.num.toNat * k * k / r.den) + r.den := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right r.den h1)
  have hm_rat : ((r.num.toNat : Rat) * (k : Rat)) * (k : Rat) <
      (((m : Rat) + 1) * ((m : Rat) + 1)) * (r.den : Rat) := by
    have := rat_natCast_lt hm_mul
    simpa [rat_natCast_mul, Rat.natCast_add] using this
  change r < ((m : Rat) / (k : Rat) + 1 / (k : Rat)) * ((m : Rat) / (k : Rat) + 1 / (k : Rat))
  have hsum : (m : Rat) / (k : Rat) + 1 / (k : Rat) = ((m : Rat) + 1) / (k : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [hsum]
  have hkk : (0 : Rat) < (k : Rat) * (k : Rat) := rat_mul_pos hk_rat hk_rat
  have h1 : (((m : Rat) + 1) / (k : Rat)) * (((m : Rat) + 1) / (k : Rat)) =
      (((m : Rat) + 1) * ((m : Rat) + 1)) / ((k : Rat) * (k : Rat)) := by
    rw [Rat.div_def, Rat.div_def]
    have hk_ne : (k : Rat) ≠ 0 := by grind
    have hkk_ne : (k : Rat) * (k : Rat) ≠ 0 := by grind
    have hinv : ((k : Rat) * (k : Rat))⁻¹ = (k : Rat)⁻¹ * (k : Rat)⁻¹ := by
      have hmul : ((k : Rat) * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)⁻¹) = 1 := by
        calc ((k : Rat) * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)⁻¹)
            = ((k : Rat)⁻¹ * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)) := by grind
          _ = 1 * 1 := by rw [Rat.inv_mul_cancel _ hk_ne]
          _ = 1 := by grind
      calc ((k : Rat) * (k : Rat))⁻¹
          = ((k : Rat) * (k : Rat))⁻¹ * (((k : Rat) * (k : Rat)) * ((k : Rat)⁻¹ * (k : Rat)⁻¹)) := by rw [hmul]; grind
        _ = (((k : Rat) * (k : Rat))⁻¹ * ((k : Rat) * (k : Rat))) * ((k : Rat)⁻¹ * (k : Rat)⁻¹) := by grind
        _ = 1 * ((k : Rat)⁻¹ * (k : Rat)⁻¹) := by rw [Rat.inv_mul_cancel _ hkk_ne]
        _ = (k : Rat)⁻¹ * (k : Rat)⁻¹ := by grind
    rw [hinv]; grind
  rw [h1, rat_eq_num_div_den r hr, rat_lt_div_iff hkk]
  have h2 : (r.num.toNat : Rat) * ((k : Rat) * (k : Rat)) <
      (((m : Rat) + 1) * ((m : Rat) + 1)) * (r.den : Rat) := by grind
  have h3 := (rat_div_lt_iff hd_rat).mpr h2
  rw [Rat.div_def] at h3 ⊢
  grind

theorem ratSqrtApprox_err (q : Rat) (n : Nat) {B : Rat} (hB : ratNonnegPart q ≤ B) (hB1 : 1 ≤ B) :
    ratAbs (ratSqrtApprox q n * ratSqrtApprox q n - ratNonnegPart q) <
      (2 * B + 1) / ((n + 1 : Nat) : Rat) := by
  have hlo := ratSqrtApprox_sq_le q n
  have hhi := ratSqrtApprox_lt_succ_sq q n
  have hnn := ratSqrtApprox_nonneg q n
  have hk_rat : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
  have hk_ge1 : (1 : Rat) ≤ ((n + 1 : Nat) : Rat) := by
    have := rat_natCast_le (Nat.succ_le_succ (Nat.zero_le n))
    simpa using this
  have hg_le_B : ratSqrtApprox q n ≤ B := by
    apply Classical.byContradiction
    intro hgt
    have hgt' : B < ratSqrtApprox q n := by grind
    have h1 : B * B < ratSqrtApprox q n * ratSqrtApprox q n := by
      have ha := rat_mul_lt_mul_of_pos_right (c := B) hgt' (by grind)
      have hb := rat_mul_lt_mul_of_pos_left (c := ratSqrtApprox q n) hgt' (by grind)
      grind
    have hB_le_BB : B ≤ B * B := by
      have := rat_mul_le_mul_of_nonneg_right (c := B) hB1 (by grind)
      grind
    grind
  have hinv_le1 : 1 / ((n + 1 : Nat) : Rat) ≤ 1 := by
    rw [rat_div_le_iff hk_rat]; grind
  have hinv_sq : (1 / ((n + 1 : Nat) : Rat)) * (1 / ((n + 1 : Nat) : Rat)) ≤ 1 / ((n + 1 : Nat) : Rat) := by
    have hpos := rat_div_pos (a := (1 : Rat)) (by decide) hk_rat
    have := Rat.mul_le_mul_of_nonneg_left (c := 1 / ((n + 1 : Nat) : Rat)) hinv_le1 (by grind)
    grind
  have h2g : 2 * ratSqrtApprox q n * (1 / ((n + 1 : Nat) : Rat)) ≤ 2 * B / ((n + 1 : Nat) : Rat) := by
    have hpos := rat_div_pos (a := (1 : Rat)) (by decide) hk_rat
    have := rat_mul_le_mul_of_nonneg_right (c := 1 / ((n + 1 : Nat) : Rat)) (a := 2 * ratSqrtApprox q n) (b := 2 * B) (by grind) (by grind)
    rw [Rat.div_def] at this ⊢
    rw [Rat.div_def]
    grind
  have hsum : 2 * B / ((n + 1 : Nat) : Rat) + 1 / ((n + 1 : Nat) : Rat) = (2 * B + 1) / ((n + 1 : Nat) : Rat) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [ratAbs_lt_iff]
  grind

def sqrtSeq (a : CauchySeq) : CauchySeq where
  seq := fun n => ratSqrtApprox (a.seq n) n
  isCauchy := fun ε hε => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    let B := Ba + 1
    have hB1 : 1 ≤ B := by grind
    have hε2 : 0 < ε * ε := rat_mul_pos hε hε
    have hε3 : 0 < (ε * ε) / 3 := rat_div_pos hε2 (by decide)
    obtain ⟨N1, hN1⟩ := a.isCauchy ((ε * ε) / 3) hε3
    obtain ⟨N2, hN2⟩ := rat_exists_nat_gt ((2 * B + 1) / ((ε * ε) / 3))
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hm2 := Nat.le_trans (Nat.le_max_right _ _) hm
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have hBm : ratNonnegPart (a.seq m) ≤ B := by
      have := (ratAbs_le_iff _ _).mp (hBa m)
      unfold ratNonnegPart; split <;> grind
    have hBn : ratNonnegPart (a.seq n) ≤ B := by
      have := (ratAbs_le_iff _ _).mp (hBa n)
      unfold ratNonnegPart; split <;> grind
    have herm := ratSqrtApprox_err (a.seq m) m hBm hB1
    have hern := ratSqrtApprox_err (a.seq n) n hBn hB1
    have hkm : (2 * B + 1) / ((m + 1 : Nat) : Rat) < (ε * ε) / 3 := by
      have hkm_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos m)
      rw [rat_div_lt_iff hkm_pos]
      have hlt : (2 * B + 1) / ((ε * ε) / 3) < ((m + 1 : Nat) : Rat) := by
        have hle := rat_natCast_le (Nat.le_trans hm2 (Nat.le_succ m))
        grind
      have := rat_mul_lt_mul_of_pos_left hlt hε3
      have hcancel : ((ε * ε) / 3) * ((2 * B + 1) / ((ε * ε) / 3)) = 2 * B + 1 := by
        rw [Rat.mul_comm, rat_div_mul_cancel _ (by grind)]
      grind
    have hkn : (2 * B + 1) / ((n + 1 : Nat) : Rat) < (ε * ε) / 3 := by
      have hkn_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
      rw [rat_div_lt_iff hkn_pos]
      have hlt : (2 * B + 1) / ((ε * ε) / 3) < ((n + 1 : Nat) : Rat) := by
        have hle := rat_natCast_le (Nat.le_trans hn2 (Nat.le_succ n))
        grind
      have := rat_mul_lt_mul_of_pos_left hlt hε3
      have hcancel : ((ε * ε) / 3) * ((2 * B + 1) / ((ε * ε) / 3)) = 2 * B + 1 := by
        rw [Rat.mul_comm, rat_div_mul_cancel _ (by grind)]
      grind
    have hdiff_r : ratAbs (ratNonnegPart (a.seq m) - ratNonnegPart (a.seq n)) < (ε * ε) / 3 :=
      have h1 := ratNonnegPart_sub_le (a.seq m) (a.seq n)
      have h2 := hN1 m n hm1 hn1
      by grind
    let gm := ratSqrtApprox (a.seq m) m
    let gn := ratSqrtApprox (a.seq n) n
    have hsq_diff : ratAbs (gm * gm - gn * gn) < ε * ε := by
      have heq : gm * gm - gn * gn =
          (gm * gm - ratNonnegPart (a.seq m)) +
          ((ratNonnegPart (a.seq m) - ratNonnegPart (a.seq n)) +
           (ratNonnegPart (a.seq n) - gn * gn)) := by grind
      rw [heq]
      have h1 := ratAbs_add_le (gm * gm - ratNonnegPart (a.seq m))
        ((ratNonnegPart (a.seq m) - ratNonnegPart (a.seq n)) + (ratNonnegPart (a.seq n) - gn * gn))
      have h2 := ratAbs_add_le (ratNonnegPart (a.seq m) - ratNonnegPart (a.seq n))
        (ratNonnegPart (a.seq n) - gn * gn)
      rw [ratAbs_sub_comm (ratNonnegPart (a.seq n)) (gn * gn)] at h2
      grind
    have hgm_nn : 0 ≤ gm := ratSqrtApprox_nonneg (a.seq m) m
    have hgn_nn : 0 ≤ gn := ratSqrtApprox_nonneg (a.seq n) n
    have hle_sq : ratAbs (gm - gn) * ratAbs (gm - gn) ≤ ratAbs (gm * gm - gn * gn) := by
      have h1 : ratAbs (gm - gn) ≤ gm + gn := by
        rw [ratAbs_le_iff]; grind
      have h2 : ratAbs (gm - gn) * ratAbs (gm - gn) ≤ ratAbs (gm - gn) * (gm + gn) :=
        Rat.mul_le_mul_of_nonneg_left h1 (ratAbs_nonneg _)
      have h3 : ratAbs (gm - gn) * (gm + gn) = ratAbs (gm * gm - gn * gn) := by
        have hpos_sum : ratAbs (gm + gn) = gm + gn := by
          unfold ratAbs; split <;> grind
        rw [← hpos_sum, ← ratAbs_mul]
        have : (gm - gn) * (gm + gn) = gm * gm - gn * gn := by grind
        rw [this]
      grind
    apply Classical.byContradiction
    intro hge
    have hle' : ε ≤ ratAbs (gm - gn) := by grind
    have := rat_mul_le_mul hle' hle' (by grind) (ratAbs_nonneg _)
    grind

theorem sqrtSeq_resp {a b : CauchySeq} (hab : a.Equiv b) :
    (sqrtSeq a).Equiv (sqrtSeq b) := by
  intro ε hε
  obtain ⟨Ba, _, hBa⟩ := a.bounded
  obtain ⟨Bb, _, hBb⟩ := b.bounded
  let B := Ba + Bb + 1
  have hB1 : 1 ≤ B := by
    have := ratAbs_nonneg (a.seq 0); have := ratAbs_nonneg (b.seq 0)
    have := hBa 0; have := hBb 0; grind
  have hε2 : 0 < ε * ε := rat_mul_pos hε hε
  have hε3 : 0 < (ε * ε) / 3 := rat_div_pos hε2 (by decide)
  obtain ⟨N1, hN1⟩ := hab ((ε * ε) / 3) hε3
  obtain ⟨N2, hN2⟩ := rat_exists_nat_gt ((2 * B + 1) / ((ε * ε) / 3))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
  have hBa_n : ratNonnegPart (a.seq n) ≤ B := by
    have := (ratAbs_le_iff _ _).mp (hBa n)
    have := ratAbs_nonneg (b.seq 0); have := hBb 0
    unfold ratNonnegPart; split <;> grind
  have hBb_n : ratNonnegPart (b.seq n) ≤ B := by
    have := (ratAbs_le_iff _ _).mp (hBb n)
    have := ratAbs_nonneg (a.seq 0); have := hBa 0
    unfold ratNonnegPart; split <;> grind
  have hera := ratSqrtApprox_err (a.seq n) n hBa_n hB1
  have herb := ratSqrtApprox_err (b.seq n) n hBb_n hB1
  have hkn : (2 * B + 1) / ((n + 1 : Nat) : Rat) < (ε * ε) / 3 := by
    have hkn_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
    rw [rat_div_lt_iff hkn_pos]
    have hlt : (2 * B + 1) / ((ε * ε) / 3) < ((n + 1 : Nat) : Rat) := by
      have hle := rat_natCast_le (Nat.le_trans hn2 (Nat.le_succ n))
      grind
    have := rat_mul_lt_mul_of_pos_left hlt hε3
    have hcancel : ((ε * ε) / 3) * ((2 * B + 1) / ((ε * ε) / 3)) = 2 * B + 1 := by
      rw [Rat.mul_comm, rat_div_mul_cancel _ (by grind)]
    grind
  have hdiff_r : ratAbs (ratNonnegPart (a.seq n) - ratNonnegPart (b.seq n)) < (ε * ε) / 3 := by
    have h1 := ratNonnegPart_sub_le (a.seq n) (b.seq n)
    have h2 := hN1 n hn1
    grind
  let ga := ratSqrtApprox (a.seq n) n
  let gb := ratSqrtApprox (b.seq n) n
  have hsq_diff : ratAbs (ga * ga - gb * gb) < ε * ε := by
    have heq : ga * ga - gb * gb =
        (ga * ga - ratNonnegPart (a.seq n)) +
        ((ratNonnegPart (a.seq n) - ratNonnegPart (b.seq n)) +
         (ratNonnegPart (b.seq n) - gb * gb)) := by grind
    rw [heq]
    have h1 := ratAbs_add_le (ga * ga - ratNonnegPart (a.seq n))
      ((ratNonnegPart (a.seq n) - ratNonnegPart (b.seq n)) + (ratNonnegPart (b.seq n) - gb * gb))
    have h2 := ratAbs_add_le (ratNonnegPart (a.seq n) - ratNonnegPart (b.seq n))
      (ratNonnegPart (b.seq n) - gb * gb)
    rw [ratAbs_sub_comm (ratNonnegPart (b.seq n)) (gb * gb)] at h2
    grind
  have hga_nn : 0 ≤ ga := ratSqrtApprox_nonneg (a.seq n) n
  have hgb_nn : 0 ≤ gb := ratSqrtApprox_nonneg (b.seq n) n
  have hle_sq : ratAbs (ga - gb) * ratAbs (ga - gb) ≤ ratAbs (ga * ga - gb * gb) := by
    have h1 : ratAbs (ga - gb) ≤ ga + gb := by rw [ratAbs_le_iff]; grind
    have h2 : ratAbs (ga - gb) * ratAbs (ga - gb) ≤ ratAbs (ga - gb) * (ga + gb) :=
      Rat.mul_le_mul_of_nonneg_left h1 (ratAbs_nonneg _)
    have h3 : ratAbs (ga - gb) * (ga + gb) = ratAbs (ga * ga - gb * gb) := by
      have hpos_sum : ratAbs (ga + gb) = ga + gb := by unfold ratAbs; split <;> grind
      rw [← hpos_sum, ← ratAbs_mul]
      have : (ga - gb) * (ga + gb) = ga * ga - gb * gb := by grind
      rw [this]
    grind
  change ratAbs (ga - gb) < ε
  apply Classical.byContradiction
  intro hge
  have hle' : ε ≤ ratAbs (ga - gb) := by grind
  have := rat_mul_le_mul hle' hle' (by grind) (ratAbs_nonneg _)
  grind

def sqrt : Real → Real :=
  Quotient.lift (fun a => Quotient.mk cauchySetoid (sqrtSeq a))
    (fun _ _ hab => Quotient.sound (sqrtSeq_resp hab))

theorem sqrt_nonneg (x : Real) : (0 : Real) ≤ sqrt x :=
  Quotient.inductionOn x fun a ε hε => ⟨0, fun n _ => by
    change (0 : Rat) ≤ ratSqrtApprox (a.seq n) n + ε
    have := ratSqrtApprox_nonneg (a.seq n) n
    grind⟩

theorem mul_self_sqrt {x : Real} (hx : (0 : Real) ≤ x) : sqrt x * sqrt x = x :=
  Quotient.inductionOn x (fun a ha => Quotient.sound fun ε hε => by
    obtain ⟨Ba, _, hBa⟩ := a.bounded
    let B := Ba + 1
    have hB1 : 1 ≤ B := by
      have := ratAbs_nonneg (a.seq 0); have := hBa 0; grind
    have hε2 : 0 < ε / 2 := rat_div_pos hε (by decide)
    obtain ⟨N1, hN1⟩ := ha (ε / 2) hε2
    obtain ⟨N2, hN2⟩ := rat_exists_nat_gt ((2 * B + 1) / (ε / 2))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hn1 := Nat.le_trans (Nat.le_max_left _ _) hn
    have hn2 := Nat.le_trans (Nat.le_max_right _ _) hn
    have hBa_n : ratNonnegPart (a.seq n) ≤ B := by
      have := (ratAbs_le_iff _ _).mp (hBa n)
      unfold ratNonnegPart; split <;> grind
    have her := ratSqrtApprox_err (a.seq n) n hBa_n hB1
    have hkn : (2 * B + 1) / ((n + 1 : Nat) : Rat) < ε / 2 := by
      have hkn_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
      rw [rat_div_lt_iff hkn_pos]
      have hlt : (2 * B + 1) / (ε / 2) < ((n + 1 : Nat) : Rat) := by
        have hle := rat_natCast_le (Nat.le_trans hn2 (Nat.le_succ n))
        grind
      have := rat_mul_lt_mul_of_pos_left hlt hε2
      have hcancel : (ε / 2) * ((2 * B + 1) / (ε / 2)) = 2 * B + 1 := by
        rw [Rat.mul_comm, rat_div_mul_cancel _ (by grind)]
      grind
    have hlo := hN1 n hn1
    dsimp [CauchySeq.const] at hlo
    have hr_diff : ratAbs (ratNonnegPart (a.seq n) - a.seq n) ≤ ε / 2 := by
      unfold ratNonnegPart ratAbs; split <;> split <;> grind
    change ratAbs (ratSqrtApprox (a.seq n) n * ratSqrtApprox (a.seq n) n - a.seq n) < ε
    have heq : ratSqrtApprox (a.seq n) n * ratSqrtApprox (a.seq n) n - a.seq n =
        (ratSqrtApprox (a.seq n) n * ratSqrtApprox (a.seq n) n - ratNonnegPart (a.seq n)) +
        (ratNonnegPart (a.seq n) - a.seq n) := by grind
    rw [heq]
    have htri := ratAbs_add_le
      (ratSqrtApprox (a.seq n) n * ratSqrtApprox (a.seq n) n - ratNonnegPart (a.seq n))
      (ratNonnegPart (a.seq n) - a.seq n)
    grind) hx

theorem sqrt_mul_self {x : Real} (hx : (0 : Real) ≤ x) : sqrt (x * x) = x := by
  have hsq : sqrt (x * x) * sqrt (x * x) = x * x := mul_self_sqrt (sq_nonneg x)
  exact le_antisymm
    (le_of_sq_le_sq hx (by rw [hsq]; exact le_refl _))
    (le_of_sq_le_sq (sqrt_nonneg _) (by rw [hsq]; exact le_refl _))

theorem sqrt_le_sqrt {a b : Real} (ha : 0 ≤ a) (hab : a ≤ b) : sqrt a ≤ sqrt b := by
  have hb : 0 ≤ b := le_trans ha hab
  apply le_of_sq_le_sq (sqrt_nonneg b)
  rw [mul_self_sqrt ha, mul_self_sqrt hb]
  exact hab

theorem sqrt_lt_sqrt {a b : Real} (ha : 0 ≤ a) (hab : a < b) : sqrt a < sqrt b := by
  have hb : 0 ≤ b := le_trans ha hab.1
  apply lt_of_sq_lt_sq (sqrt_nonneg b)
  rw [mul_self_sqrt ha, mul_self_sqrt hb]
  exact hab

theorem le_sqrt_of_sq_le {a b : Real} (hb : 0 ≤ b) (h : a * a ≤ b) : a ≤ sqrt b := by
  apply le_of_sq_le_sq (sqrt_nonneg b)
  rw [mul_self_sqrt hb]
  exact h

theorem sqrt_le_of_le_sq {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b * b) : sqrt a ≤ b := by
  apply le_of_sq_le_sq hb
  rw [mul_self_sqrt ha]
  exact h

theorem ofRat_zero : ofRat 0 = (0 : Real) := rfl
theorem ofRat_one : ofRat 1 = (1 : Real) := rfl

theorem ofRat_sub (p q : Rat) : ofRat (p - q) = ofRat p - ofRat q := by
  have : p - q = p + (-q) := by grind
  rw [this, ofRat_add, ofRat_neg]; rfl

theorem sub_le_sub_of_le_of_le {a b c d : Real} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem add_pos_of_pos_of_nonneg {a b : Real} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have := add_le_add_left hb a
  rw [add_zero] at this
  exact lt_of_lt_of_le ha this

theorem add_nonneg {a b : Real} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb
  rw [zero_add] at this
  exact this

/-- Reciprocal of a strictly positive real number. -/
theorem exists_inv_of_pos {x : Real} (hx : (0 : Real) < x) :
    ∃ y : Real, (0 : Real) < y ∧ y * x = 1 := by
  refine Quotient.inductionOn x (fun s hs => ?_) hx
  have hne : ¬ (CauchySeq.const 0).Equiv s := fun hev => hs.2 (Quotient.sound hev)
  have hex : ∃ δ : Rat, 0 < δ ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ δ ≤ ratAbs (s.seq n) := by
    apply Classical.byContradiction
    intro hc
    apply hne
    intro ε hε
    apply Classical.byContradiction
    intro hN
    apply hc
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hn
    apply hN
    refine ⟨N, fun n hle => ?_⟩
    apply Classical.byContradiction
    intro hge
    apply hn
    refine ⟨n, hle, ?_⟩
    change ¬ ratAbs (0 - s.seq n) < ε at hge
    have : (0 : Rat) - s.seq n = -s.seq n := by grind
    rw [this, ratAbs_neg] at hge
    grind
  obtain ⟨δ, hδ, hinf⟩ := hex
  have hδ4 : 0 < δ / 4 := rat_div_pos hδ (by decide)
  obtain ⟨N1, hN1⟩ := s.isCauchy (δ / 4) hδ4
  obtain ⟨N2, hN2⟩ := hs.1 (δ / 4) hδ4
  let N0 := max N1 N2
  obtain ⟨m0, hm0N, hm0⟩ := hinf N0
  have hsm_lo := hN2 m0 (Nat.le_trans (Nat.le_max_right _ _) hm0N)
  dsimp [CauchySeq.const] at hsm_lo
  have hsm_pos : δ ≤ s.seq m0 := by unfold ratAbs at hm0; split at hm0 <;> grind
  have hbound : ∀ n : Nat, N0 ≤ n → δ / 2 ≤ s.seq n := by
    intro n hn
    have hc := (ratAbs_lt_iff _ _).mp
      (hN1 m0 n (Nat.le_trans (Nat.le_max_left _ _) hm0N) (Nat.le_trans (Nat.le_max_left _ _) hn))
    grind
  let d := δ / 2
  have hd_pos : 0 < d := rat_div_pos hδ (by decide)
  let invSeq : CauchySeq := {
    seq := fun n => if N0 ≤ n then (s.seq n)⁻¹ else d⁻¹
    isCauchy := fun ε hε => by
      have hdd : 0 < d * d := rat_mul_pos hd_pos hd_pos
      have hε' : 0 < ε * (d * d) := rat_mul_pos hε hdd
      obtain ⟨N3, hN3⟩ := s.isCauchy (ε * (d * d)) hε'
      refine ⟨max N0 N3, fun m n hm hn => ?_⟩
      have hm0' : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
      have hn0' : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      simp only [hm0', hn0', ↓reduceIte]
      have hsm : d ≤ s.seq m := hbound m hm0'
      have hsn : d ≤ s.seq n := hbound n hn0'
      have hsm_ne : s.seq m ≠ 0 := by grind
      have hsn_ne : s.seq n ≠ 0 := by grind
      have hdiff_eq : (s.seq m)⁻¹ - (s.seq n)⁻¹ = (s.seq n - s.seq m) * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by
        have h1 : (s.seq m)⁻¹ = s.seq n * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by
          calc (s.seq m)⁻¹ = (s.seq m)⁻¹ * 1 := by grind
            _ = (s.seq m)⁻¹ * ((s.seq n)⁻¹ * s.seq n) := by rw [Rat.inv_mul_cancel _ hsn_ne]
            _ = s.seq n * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by grind
        have h2 : (s.seq n)⁻¹ = s.seq m * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by
          calc (s.seq n)⁻¹ = (s.seq n)⁻¹ * 1 := by grind
            _ = (s.seq n)⁻¹ * ((s.seq m)⁻¹ * s.seq m) := by rw [Rat.inv_mul_cancel _ hsm_ne]
            _ = s.seq m * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by grind
        calc (s.seq m)⁻¹ - (s.seq n)⁻¹
            = s.seq n * ((s.seq m)⁻¹ * (s.seq n)⁻¹) - s.seq m * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by rw [← h1, ← h2]
          _ = (s.seq n - s.seq m) * ((s.seq m)⁻¹ * (s.seq n)⁻¹) := by grind
      rw [hdiff_eq, ratAbs_mul, ratAbs_mul]
      have hinv_m : ratAbs (s.seq m)⁻¹ ≤ d⁻¹ := by
        have hpos_m : 0 < (s.seq m)⁻¹ := rat_inv_pos (by grind)
        have hle_m : (s.seq m)⁻¹ ≤ d⁻¹ := by
          have h1 := Rat.mul_le_mul_of_nonneg_left hsm (by grind : (0 : Rat) ≤ (s.seq m)⁻¹)
          rw [Rat.inv_mul_cancel _ hsm_ne] at h1
          have h2 := rat_mul_le_mul_of_nonneg_right (c := d⁻¹) h1 (by have := rat_inv_pos hd_pos; grind)
          rw [Rat.mul_assoc, Rat.mul_comm d d⁻¹, Rat.inv_mul_cancel d (by grind)] at h2
          grind
        unfold ratAbs; split <;> grind
      have hinv_n : ratAbs (s.seq n)⁻¹ ≤ d⁻¹ := by
        have hpos_n : 0 < (s.seq n)⁻¹ := rat_inv_pos (by grind)
        have hle_n : (s.seq n)⁻¹ ≤ d⁻¹ := by
          have h1 := Rat.mul_le_mul_of_nonneg_left hsn (by grind : (0 : Rat) ≤ (s.seq n)⁻¹)
          rw [Rat.inv_mul_cancel _ hsn_ne] at h1
          have h2 := rat_mul_le_mul_of_nonneg_right (c := d⁻¹) h1 (by have := rat_inv_pos hd_pos; grind)
          rw [Rat.mul_assoc, Rat.mul_comm d d⁻¹, Rat.inv_mul_cancel d (by grind)] at h2
          grind
        unfold ratAbs; split <;> grind
      have hprod_inv : ratAbs (s.seq m)⁻¹ * ratAbs (s.seq n)⁻¹ ≤ d⁻¹ * d⁻¹ :=
        rat_mul_le_mul hinv_m hinv_n (ratAbs_nonneg _) (by have := rat_inv_pos hd_pos; grind)
      have hmn := hN3 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      rw [ratAbs_sub_comm] at hmn
      have h1 := Rat.mul_le_mul_of_nonneg_left hprod_inv (ratAbs_nonneg (s.seq n - s.seq m))
      have h2 := rat_mul_lt_mul_of_pos_right hmn (rat_mul_pos (rat_inv_pos hd_pos) (rat_inv_pos hd_pos))
      have hcancel : (ε * (d * d)) * (d⁻¹ * d⁻¹) = ε := by
        calc (ε * (d * d)) * (d⁻¹ * d⁻¹)
            = ε * ((d⁻¹ * d) * (d⁻¹ * d)) := by grind
          _ = ε * (1 * 1) := by rw [Rat.inv_mul_cancel d (by grind)]
          _ = ε := by grind
      grind
  }
  refine ⟨Quotient.mk cauchySetoid invSeq, ?_, ?_⟩
  · -- 0 < [invSeq]
    obtain ⟨B, hB_pos, hB⟩ := s.bounded
    refine ⟨?_, ?_⟩
    · intro ε hε
      refine ⟨N0, fun n hn => ?_⟩
      change (0 : Rat) ≤ (if N0 ≤ n then (s.seq n)⁻¹ else d⁻¹) + ε
      simp only [hn, ↓reduceIte]
      have := rat_inv_pos (by have := hbound n hn; grind : 0 < s.seq n)
      grind
    · intro heq
      have hev := Quotient.exact heq
      have hBi : 0 < B⁻¹ := rat_inv_pos hB_pos
      obtain ⟨N3, hN3⟩ := hev B⁻¹ hBi
      let n := max N0 N3
      have hn0 : N0 ≤ n := Nat.le_max_left _ _
      have hn3 : N3 ≤ n := Nat.le_max_right _ _
      have h0 := hN3 n hn3
      change ratAbs ((0 : Rat) - (if N0 ≤ n then (s.seq n)⁻¹ else d⁻¹)) < B⁻¹ at h0
      simp only [hn0, ↓reduceIte] at h0
      have hsn_pos : 0 < s.seq n := by have := hbound n hn0; grind
      have hsn_le_B : s.seq n ≤ B := ((ratAbs_le_iff _ _).mp (hB n)).2
      have hBi_le : B⁻¹ ≤ (s.seq n)⁻¹ := by
        have h1 := Rat.mul_le_mul_of_nonneg_left hsn_le_B (by grind : (0 : Rat) ≤ B⁻¹)
        rw [Rat.inv_mul_cancel B (by grind)] at h1
        have h2 := rat_mul_le_mul_of_nonneg_right (c := (s.seq n)⁻¹) h1 (by have := rat_inv_pos hsn_pos; grind)
        rw [Rat.mul_assoc, Rat.mul_comm (s.seq n) (s.seq n)⁻¹, Rat.inv_mul_cancel _ (by grind)] at h2
        grind
      have hsub : (0 : Rat) - (s.seq n)⁻¹ = -(s.seq n)⁻¹ := by grind
      rw [hsub, ratAbs_neg] at h0
      have hpos_i : 0 < (s.seq n)⁻¹ := rat_inv_pos hsn_pos
      unfold ratAbs at h0; split at h0 <;> grind
  · -- [invSeq] * [s] = 1
    apply Quotient.sound
    intro ε hε
    refine ⟨N0, fun n hn => ?_⟩
    change ratAbs ((if N0 ≤ n then (s.seq n)⁻¹ else d⁻¹) * s.seq n - 1) < ε
    simp only [hn, ↓reduceIte]
    have hsn_ne : s.seq n ≠ 0 := by have := hbound n hn; grind
    rw [Rat.inv_mul_cancel _ hsn_ne]
    have : (1 : Rat) - 1 = 0 := by grind
    rw [this]; unfold ratAbs; grind

end Real

/-! ## Part 2: 2D Euclidean Geometry and Tube Paths -/

structure Vec2 where
  x : Real
  y : Real

def Vec2.sub (a b : Vec2) : Vec2 := ⟨a.x - b.x, a.y - b.y⟩
def Vec2.add (a b : Vec2) : Vec2 := ⟨a.x + b.x, a.y + b.y⟩
def Vec2.neg (a : Vec2) : Vec2 := ⟨-a.x, -a.y⟩
def Vec2.smul (t : Real) (a : Vec2) : Vec2 := ⟨t * a.x, t * a.y⟩

def dot2 (a b : Vec2) : Real := a.x * b.x + a.y * b.y
def normSq2 (a : Vec2) : Real := a.x * a.x + a.y * a.y
def dist2 (a b : Vec2) : Real := Real.sqrt (normSq2 (a.sub b))

def inUnitDisk (p : Vec2) : Prop := normSq2 p ≤ 1
def onUnitCircle (p : Vec2) : Prop := normSq2 p = 1

theorem onUnitCircle_inUnitDisk {p : Vec2} (h : onUnitCircle p) : inUnitDisk p := by
  unfold inUnitDisk; rw [h]; exact Real.le_refl 1

theorem normSq2_nonneg (a : Vec2) : (0 : Real) ≤ normSq2 a :=
  Real.add_nonneg (Real.sq_nonneg a.x) (Real.sq_nonneg a.y)

theorem dist2_nonneg (a b : Vec2) : (0 : Real) ≤ dist2 a b :=
  Real.sqrt_nonneg _

theorem dist2_self (a : Vec2) : dist2 a a = 0 := by
  unfold dist2 normSq2 Vec2.sub
  simp only [Real.sub_self, Real.mul_zero, Real.add_zero]
  have h0 : (0 : Real) * 0 = 0 := Real.mul_zero 0
  calc Real.sqrt (0 : Real) = Real.sqrt (0 * 0) := by rw [h0]
    _ = 0 := Real.sqrt_mul_self (Real.le_refl 0)

theorem dist2_comm (a b : Vec2) : dist2 a b = dist2 b a := by
  unfold dist2 normSq2 Vec2.sub
  have h1 : (a.x - b.x) * (a.x - b.x) = (b.x - a.x) * (b.x - a.x) := by
    have : a.x - b.x = -(b.x - a.x) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add_rev, Real.neg_neg, Real.add_comm]
    rw [this, Real.neg_mul_neg]
  have h2 : (a.y - b.y) * (a.y - b.y) = (b.y - a.y) * (b.y - a.y) := by
    have : a.y - b.y = -(b.y - a.y) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add_rev, Real.neg_neg, Real.add_comm]
    rw [this, Real.neg_mul_neg]
  rw [h1, h2]

theorem cauchy_schwarz_2d (a b : Vec2) :
    dot2 a b * dot2 a b ≤ normSq2 a * normSq2 b := by
  have hsq := Real.sq_nonneg (a.x * b.y - a.y * b.x)
  have hid : normSq2 a * normSq2 b - dot2 a b * dot2 a b =
      (a.x * b.y - a.y * b.x) * (a.x * b.y - a.y * b.x) := by
    unfold normSq2 dot2
    rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
    refine Quotient.inductionOn₂ ax ay fun s1 s2 =>
      Quotient.inductionOn₂ bx by_ fun s3 s4 =>
      Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
    dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
    have h0 : (s1.seq n * s1.seq n + s2.seq n * s2.seq n) * (s3.seq n * s3.seq n + s4.seq n * s4.seq n) +
      -((s1.seq n * s3.seq n + s2.seq n * s4.seq n) * (s1.seq n * s3.seq n + s2.seq n * s4.seq n)) -
      (s1.seq n * s4.seq n + -(s2.seq n * s3.seq n)) * (s1.seq n * s4.seq n + -(s2.seq n * s3.seq n)) = 0 := by grind
    rw [h0]; unfold ratAbs; grind
  rw [← hid] at hsq
  exact Real.le_of_sub_nonneg hsq

theorem dist2_triangle (a b c : Vec2) : dist2 a c ≤ dist2 a b + dist2 b c := by
  have hab := dist2_nonneg a b
  have hbc := dist2_nonneg b c
  apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.add_nonneg hab hbc)
  let u := a.sub b
  let v := b.sub c
  have huv : a.sub c = u.add v := by
    unfold Vec2.sub Vec2.add
    have hx : a.x - c.x = (a.x - b.x) + (b.x - c.x) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
      rw [Real.add_assoc, ← Real.add_assoc (-b.x) b.x (-c.x), Real.neg_add, Real.zero_add]
    have hy : a.y - c.y = (a.y - b.y) + (b.y - c.y) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
      rw [Real.add_assoc, ← Real.add_assoc (-b.y) b.y (-c.y), Real.neg_add, Real.zero_add]
    exact congr (congrArg Vec2.mk hx) hy
  rw [huv]
  have hcs := cauchy_schwarz_2d u v
  have hdot_le : dot2 u v ≤ dist2 a b * dist2 b c := by
    apply Real.le_of_sq_le_sq (Real.mul_nonneg hab hbc)
    have hr : (dist2 a b * dist2 b c) * (dist2 a b * dist2 b c) = normSq2 u * normSq2 v := by
      calc (dist2 a b * dist2 b c) * (dist2 a b * dist2 b c)
          = (dist2 a b * dist2 a b) * (dist2 b c * dist2 b c) := by
            rw [Real.mul_assoc, ← Real.mul_assoc (dist2 b c) (dist2 a b) (dist2 b c),
                Real.mul_comm (dist2 b c) (dist2 a b), Real.mul_assoc (dist2 a b) (dist2 b c) (dist2 b c),
                ← Real.mul_assoc]
        _ = normSq2 u * normSq2 v := by
            unfold dist2
            rw [Real.mul_self_sqrt (normSq2_nonneg u), Real.mul_self_sqrt (normSq2_nonneg v)]
    rw [hr]
    exact hcs
  have hsq_rhs : (dist2 a b + dist2 b c) * (dist2 a b + dist2 b c) =
      normSq2 u + normSq2 v + (dist2 a b * dist2 b c + dist2 a b * dist2 b c) := by
    rw [Real.right_distrib, Real.left_distrib, Real.left_distrib]
    unfold dist2
    rw [Real.mul_self_sqrt (normSq2_nonneg u), Real.mul_self_sqrt (normSq2_nonneg v)]
    rw [Real.mul_comm (Real.sqrt (normSq2 v)) (Real.sqrt (normSq2 u))]
    rw [Real.add_assoc, ← Real.add_assoc (Real.sqrt (normSq2 u) * Real.sqrt (normSq2 v)) _ (normSq2 v),
        Real.add_comm (_ + _) (normSq2 v), ← Real.add_assoc]
  have hsq_lhs : normSq2 (u.add v) = normSq2 u + normSq2 v + (dot2 u v + dot2 u v) := by
    unfold normSq2 dot2 Vec2.add
    rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
    refine Quotient.inductionOn₂ ux uy fun s1 s2 =>
      Quotient.inductionOn₂ vx vy fun s3 s4 =>
      Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
    change ratAbs (((s1.seq n + s3.seq n) * (s1.seq n + s3.seq n) + (s2.seq n + s4.seq n) * (s2.seq n + s4.seq n)) -
      ((s1.seq n * s1.seq n + s2.seq n * s2.seq n) + (s3.seq n * s3.seq n + s4.seq n * s4.seq n) +
       ((s1.seq n * s3.seq n + s2.seq n * s4.seq n) + (s1.seq n * s3.seq n + s2.seq n * s4.seq n)))) < ε
    have h0 : ((s1.seq n + s3.seq n) * (s1.seq n + s3.seq n) + (s2.seq n + s4.seq n) * (s2.seq n + s4.seq n)) -
      ((s1.seq n * s1.seq n + s2.seq n * s2.seq n) + (s3.seq n * s3.seq n + s4.seq n * s4.seq n) +
       ((s1.seq n * s3.seq n + s2.seq n * s4.seq n) + (s1.seq n * s3.seq n + s2.seq n * s4.seq n))) = 0 := by grind
    rw [h0]; unfold ratAbs; grind
  rw [hsq_lhs, hsq_rhs]
  exact Real.add_le_add_left (Real.add_le_add hdot_le hdot_le) _

/-- A line in ℝ² parameterized as `base + t • dir`. -/
structure Line2 where
  base : Vec2
  dir : Vec2

def Line2.contains (L : Line2) (p : Vec2) : Prop :=
  ∃ t : Real, p = L.base.add (L.dir.smul t)

def Line2.intersectsDisk (L : Line2) : Prop :=
  ∃ p : Vec2, L.contains p ∧ inUnitDisk p

def onSomeLine2 (Ls : List Line2) (p : Vec2) : Prop :=
  ∃ L, L ∈ Ls ∧ L.contains p

/-- A finite tube path in ℝ² using a list of lines `Ls`.
Each step is either an off-tube Euclidean segment (cost `dist2 a b`)
or an on-tube segment along a single line `L ∈ Ls` (cost `0`). -/
inductive TubePath2 (Ls : List Line2) : Vec2 → Vec2 → Type where
  | nil (p : Vec2) : TubePath2 Ls p p
  | offTube {a b c : Vec2} : TubePath2 Ls b c → TubePath2 Ls a c
  | onTube {a b c : Vec2} (L : Line2) (hL : L ∈ Ls) (ha : L.contains a) (hb : L.contains b) :
      TubePath2 Ls b c → TubePath2 Ls a c

def TubePath2.length {Ls : List Line2} {a b : Vec2} : TubePath2 Ls a b → Real
  | .nil _ => 0
  | @TubePath2.offTube _ x y _ rest => dist2 x y + rest.length
  | .onTube _ _ _ _ rest => rest.length

def TubePath2.usesTube {Ls : List Line2} {a b : Vec2} : TubePath2 Ls a b → Bool
  | .nil _ => false
  | .offTube rest => rest.usesTube
  | .onTube _ _ _ _ _ => true

/-- A strict inside-disk tube path: every vertex lies in the closed unit disk `D`. -/
def TubePath2.strictInDisk {Ls : List Line2} {a b : Vec2} : TubePath2 Ls a b → Prop
  | .nil p => inUnitDisk p
  | @TubePath2.offTube _ x _ _ rest => inUnitDisk x ∧ rest.strictInDisk
  | @TubePath2.onTube _ x _ _ _ _ _ _ rest => inUnitDisk x ∧ rest.strictInDisk

theorem TubePath2.length_nonneg {Ls : List Line2} {a b : Vec2} (P : TubePath2 Ls a b) :
    (0 : Real) ≤ P.length := by
  induction P with
  | nil _ => exact Real.le_refl 0
  | @offTube x y _ _ ih => exact Real.add_nonneg (dist2_nonneg x y) ih
  | onTube _ _ _ _ _ ih => exact ih

/-- Key structural lower bound on any `TubePath2`:
- If it uses no tubes, `dist2 p q ≤ P.length`.
- If it uses at least one tube, there exist `a, d` on `⋃ Ls` with `dist2 p a + dist2 d q ≤ P.length`. -/
theorem TubePath2.decomp {Ls : List Line2} {p q : Vec2} (P : TubePath2 Ls p q) :
    (P.usesTube = false → dist2 p q ≤ P.length) ∧
    (P.usesTube = true → ∃ a d : Vec2, onSomeLine2 Ls a ∧ onSomeLine2 Ls d ∧
      dist2 p a + dist2 d q ≤ P.length) := by
  induction P with
  | nil x =>
    constructor
    · intro _; simp [TubePath2.length, dist2_self]; exact Real.le_refl 0
    · intro h; simp [TubePath2.usesTube] at h
  | @offTube x y z rest ih =>
    constructor
    · intro h
      have h' : rest.usesTube = false := h
      have h1 := ih.1 h'
      change dist2 x z ≤ dist2 x y + rest.length
      exact Real.le_trans (dist2_triangle x y z) (Real.add_le_add_left h1 (dist2 x y))
    · intro h
      have h' : rest.usesTube = true := h
      obtain ⟨a, d, ha, hd, hlen⟩ := ih.2 h'
      refine ⟨a, d, ha, hd, ?_⟩
      change dist2 x a + dist2 d z ≤ dist2 x y + rest.length
      have h1 : dist2 x a + dist2 d z ≤ (dist2 x y + dist2 y a) + dist2 d z :=
        Real.add_le_add_right (dist2_triangle x y a) (dist2 d z)
      rw [Real.add_assoc] at h1
      exact Real.le_trans h1 (Real.add_le_add_left hlen (dist2 x y))
  | @onTube x y z L hL hx hy rest ih =>
    constructor
    · intro h; simp [TubePath2.usesTube] at h
    · intro _
      cases hru : rest.usesTube with
      | false =>
        refine ⟨x, y, ⟨L, hL, hx⟩, ⟨L, hL, hy⟩, ?_⟩
        rw [dist2_self, Real.zero_add]
        exact ih.1 hru
      | true =>
        obtain ⟨a, d, _, hd, hlen⟩ := ih.2 hru
        refine ⟨x, d, ⟨L, hL, hx⟩, hd, ?_⟩
        rw [dist2_self, Real.zero_add]
        have hnn : (0 : Real) ≤ dist2 y a := dist2_nonneg y a
        have h1 : dist2 d z ≤ dist2 y a + dist2 d z := by
          have := Real.add_le_add_right hnn (dist2 d z)
          rw [Real.zero_add] at this; exact this
        exact Real.le_trans h1 hlen

/-- If every point on `⋃ Ls` is at distance `≥ r` from both `p` and `q`, and `dist2 p q ≥ 2*r`,
then EVERY `TubePath2` from `p` to `q` has length `≥ 2*r`. -/
theorem TubePath2.length_ge_two_mul {Ls : List Line2} {p q : Vec2} {r : Real}
    (hpq : r + r ≤ dist2 p q)
    (hp : ∀ z : Vec2, onSomeLine2 Ls z → r ≤ dist2 p z)
    (hq : ∀ z : Vec2, onSomeLine2 Ls z → r ≤ dist2 q z)
    (P : TubePath2 Ls p q) : r + r ≤ P.length := by
  cases h : P.usesTube with
  | false => exact Real.le_trans hpq (P.decomp.1 h)
  | true =>
    obtain ⟨a, d, ha, hd, hlen⟩ := P.decomp.2 h
    have h1 := hp a ha
    have h2 := hq d hd
    rw [dist2_comm q d] at h2
    exact Real.le_trans (Real.add_le_add h1 h2) hlen

def TubePath2.append {Ls : List Line2} {a b c : Vec2} :
    TubePath2 Ls a b → TubePath2 Ls b c → TubePath2 Ls a c
  | .nil _, Q => Q
  | .offTube rest, Q => .offTube (rest.append Q)
  | .onTube L hL ha hb rest, Q => .onTube L hL ha hb (rest.append Q)

theorem TubePath2.append_length {Ls : List Line2} {a b c : Vec2}
    (P : TubePath2 Ls a b) (Q : TubePath2 Ls b c) :
    (P.append Q).length = P.length + Q.length := by
  induction P with
  | nil _ => simp [TubePath2.append, TubePath2.length, Real.zero_add]
  | @offTube x y _ rest ih =>
    simp [TubePath2.append, TubePath2.length, ih, Real.add_assoc]
  | onTube _ _ _ _ _ ih =>
    simp [TubePath2.append, TubePath2.length, ih]

theorem TubePath2.append_strictInDisk {Ls : List Line2} {a b c : Vec2}
    (P : TubePath2 Ls a b) (Q : TubePath2 Ls b c)
    (hP : P.strictInDisk) (hQ : Q.strictInDisk) :
    (P.append Q).strictInDisk := by
  induction P with
  | nil _ => exact hQ
  | offTube _ ih => exact ⟨hP.1, ih Q hP.2 hQ⟩
  | onTube _ _ _ _ _ ih => exact ⟨hP.1, ih Q hP.2 hQ⟩

def TubePath2.reverse {Ls : List Line2} {a b : Vec2} :
    TubePath2 Ls a b → TubePath2 Ls b a
  | .nil p => .nil p
  | @TubePath2.offTube _ x _ _ rest => rest.reverse.append (.offTube (.nil x))
  | @TubePath2.onTube _ x _ _ L hL hx hy rest => rest.reverse.append (.onTube L hL hy hx (.nil x))

theorem TubePath2.reverse_length {Ls : List Line2} {a b : Vec2}
    (P : TubePath2 Ls a b) : P.reverse.length = P.length := by
  induction P with
  | nil _ => rfl
  | @offTube x y _ rest ih =>
    simp only [TubePath2.reverse, TubePath2.append_length, TubePath2.length, ih, Real.add_zero]
    rw [dist2_comm y x, Real.add_comm]
  | @onTube x y _ L hL hx hy rest ih =>
    simp only [TubePath2.reverse, TubePath2.append_length, TubePath2.length, ih, Real.add_zero]

theorem TubePath2.reverse_strictInDisk {Ls : List Line2} {a b : Vec2}
    (P : TubePath2 Ls a b) (hP : P.strictInDisk) : P.reverse.strictInDisk := by
  induction P with
  | nil _ => exact hP
  | @offTube x y _ rest ih =>
    have hlast : inUnitDisk y := by
      cases rest with
      | nil _ => exact hP.2
      | offTube _ => exact hP.2.1
      | onTube _ _ _ _ _ => exact hP.2.1
    exact TubePath2.append_strictInDisk _ _ (ih hP.2) ⟨hlast, hP.1⟩
  | @onTube x y _ L hL hx hy rest ih =>
    have hlast : inUnitDisk y := by
      cases rest with
      | nil _ => exact hP.2
      | offTube _ => exact hP.2.1
      | onTube _ _ _ _ _ => exact hP.2.1
    exact TubePath2.append_strictInDisk _ _ (ih hP.2) ⟨hlast, hP.1⟩

def TubePath2.cast {Ls : List Line2} {a a' b b' : Vec2}
    (ha : a = a') (hb : b = b') (P : TubePath2 Ls a b) : TubePath2 Ls a' b' :=
  ha ▸ hb ▸ P

theorem TubePath2.cast_length {Ls : List Line2} {a a' b b' : Vec2}
    (ha : a = a') (hb : b = b') (P : TubePath2 Ls a b) :
    (P.cast ha hb).length = P.length := by
  subst ha; subst hb; rfl

theorem TubePath2.cast_strictInDisk {Ls : List Line2} {a a' b b' : Vec2}
    (ha : a = a') (hb : b = b') (P : TubePath2 Ls a b) (h : P.strictInDisk) :
    (P.cast ha hb).strictInDisk := by
  subst ha; subst hb; exact h

theorem real_sub_sq_comm (a b : Real) : (a - b) * (a - b) = (b - a) * (b - a) := by
  have : a - b = -(b - a) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add_rev, Real.neg_neg, Real.add_comm]
  rw [this, Real.neg_mul_neg]

theorem real_neg_sub_sq (a b : Real) : (-a - b) * (-a - b) = (a - -b) * (a - -b) := by
  have : -a - b = -(a - -b) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add_rev, Real.neg_neg]
  rw [this, Real.neg_mul_neg]

theorem real_ofRat_eq {p q : Rat} (h : p = q) : Real.ofRat p = Real.ofRat q :=
  congrArg Real.ofRat h

/-! ## Part 3: Disproof of O'Rourke's 2D Equi-Angular Conjecture -/

/-- Exact helper: distance from `p` to any point on a line through the origin with unit direction `u`. -/
theorem dist2_origin_line_ge {p u z : Vec2} (hu : normSq2 u = 1)
    (hz : (Line2.mk ⟨0, 0⟩ u).contains z) :
    (p.x * u.y - p.y * u.x) * (p.x * u.y - p.y * u.x) ≤ normSq2 (p.sub z) := by
  obtain ⟨t, rfl⟩ := hz
  have hsq := Real.sq_nonneg (t - (p.x * u.x + p.y * u.y))
  have hid : normSq2 (p.sub (Vec2.add ⟨0, 0⟩ (u.smul t))) -
      (p.x * u.y - p.y * u.x) * (p.x * u.y - p.y * u.x) =
      (t - (p.x * u.x + p.y * u.y)) * (t - (p.x * u.x + p.y * u.y)) +
      (t * t - normSq2 p) * (normSq2 u - 1) := by
    unfold normSq2 Vec2.sub Vec2.add Vec2.smul
    rcases p with ⟨px, py⟩; rcases u with ⟨ux, uy⟩
    refine Quotient.inductionOn₂ px py fun s1 s2 =>
      Quotient.inductionOn₂ ux uy fun s3 s4 =>
      Quotient.inductionOn t fun st =>
      Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
    dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
    have h0 : ((s1.seq n + -(0 + st.seq n * s3.seq n)) * (s1.seq n + -(0 + st.seq n * s3.seq n)) +
      (s2.seq n + -(0 + st.seq n * s4.seq n)) * (s2.seq n + -(0 + st.seq n * s4.seq n))) +
      -((s1.seq n * s4.seq n + -(s2.seq n * s3.seq n)) * (s1.seq n * s4.seq n + -(s2.seq n * s3.seq n))) -
      ((st.seq n + -(s1.seq n * s3.seq n + s2.seq n * s4.seq n)) *
       (st.seq n + -(s1.seq n * s3.seq n + s2.seq n * s4.seq n)) +
       (st.seq n * st.seq n + -(s1.seq n * s1.seq n + s2.seq n * s2.seq n)) *
       ((s3.seq n * s3.seq n + s4.seq n * s4.seq n) + -1)) = 0 := by grind
    rw [h0]; unfold ratAbs; grind
  rw [hu, Real.sub_self, Real.mul_zero, Real.add_zero] at hid
  rw [← hid] at hsq
  exact Real.le_of_sub_nonneg hsq

/-- Helper: `√2` properties. -/
noncomputable def sqrt2 : Real := Real.sqrt (Real.ofRat 2)

theorem sqrt2_nonneg : (0 : Real) ≤ sqrt2 := Real.sqrt_nonneg _

theorem sqrt2_sq : sqrt2 * sqrt2 = Real.ofRat 2 :=
  Real.mul_self_sqrt (Real.ofRat_le (by grind))

theorem sqrt2_lt_151_100 : sqrt2 < Real.ofRat (151 / 100) := by
  apply Real.lt_of_sq_lt_sq (Real.ofRat_le (by grind))
  rw [sqrt2_sq, ← Real.ofRat_mul]
  exact Real.ofRat_lt (by grind)

theorem sqrt2_lt_2 : sqrt2 < Real.ofRat 2 :=
  Real.lt_trans sqrt2_lt_151_100 (Real.ofRat_lt (by grind))

/-! ### Part 3A: Disproof for `n = 4` (STRICT inside-disk chord model AND unrestricted model) -/

def counter4_L1 : Line2 := ⟨⟨0, Real.ofRat (-3/5)⟩, ⟨1, 0⟩⟩
def counter4_L2 : Line2 := ⟨⟨0, 0⟩, ⟨1, 0⟩⟩
def counter4_L3 : Line2 := ⟨⟨0, Real.ofRat (3/5)⟩, ⟨1, 0⟩⟩
def counter4_L4 : Line2 := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩

def counter4Lines : List Line2 := [counter4_L1, counter4_L2, counter4_L3, counter4_L4]

theorem counter4Lines_intersectDisk : ∀ L, L ∈ counter4Lines → L.intersectsDisk := by
  intro L hL
  simp only [counter4Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · refine ⟨⟨0, Real.ofRat (-3/5)⟩, ⟨0, ?_⟩, ?_⟩
    · unfold counter4_L1 Vec2.add Vec2.smul; simp only [Real.zero_mul, Real.add_zero]
    · unfold inUnitDisk normSq2
      rw [Real.mul_zero, Real.zero_add, ← Real.ofRat_mul]
      exact Real.ofRat_le (by grind)
  · refine ⟨⟨0, 0⟩, ⟨0, ?_⟩, ?_⟩
    · unfold counter4_L2 Vec2.add Vec2.smul; simp only [Real.zero_mul, Real.add_zero]
    · unfold inUnitDisk normSq2
      simp only [Real.mul_zero, Real.add_zero]
      exact Real.ofRat_le (by grind)
  · refine ⟨⟨0, Real.ofRat (3/5)⟩, ⟨0, ?_⟩, ?_⟩
    · unfold counter4_L3 Vec2.add Vec2.smul; simp only [Real.zero_mul, Real.add_zero]
    · unfold inUnitDisk normSq2
      rw [Real.mul_zero, Real.zero_add, ← Real.ofRat_mul]
      exact Real.ofRat_le (by grind)
  · refine ⟨⟨0, 0⟩, ⟨0, ?_⟩, ?_⟩
    · unfold counter4_L4 Vec2.add Vec2.smul; simp only [Real.zero_mul, Real.add_zero]
    · unfold inUnitDisk normSq2
      simp only [Real.mul_zero, Real.add_zero]
      exact Real.ofRat_le (by grind)

theorem origin_inUnitDisk : inUnitDisk ⟨0, 0⟩ := by
  unfold inUnitDisk normSq2
  simp only [Real.mul_zero, Real.add_zero]
  exact Real.ofRat_le (by grind)

theorem counter4_L1_contains (x : Real) : counter4_L1.contains ⟨x, Real.ofRat (-3/5)⟩ :=
  ⟨x, by unfold counter4_L1 Vec2.add Vec2.smul; simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]⟩

theorem counter4_L2_contains (x : Real) : counter4_L2.contains ⟨x, 0⟩ :=
  ⟨x, by unfold counter4_L2 Vec2.add Vec2.smul; simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]⟩

theorem counter4_L3_contains (x : Real) : counter4_L3.contains ⟨x, Real.ofRat (3/5)⟩ :=
  ⟨x, by unfold counter4_L3 Vec2.add Vec2.smul; simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]⟩

theorem counter4_L4_contains (y : Real) : counter4_L4.contains ⟨0, y⟩ :=
  ⟨y, by unfold counter4_L4 Vec2.add Vec2.smul; simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]⟩

/-- First-quadrant upper bound: every `(x, y)` in `UnitDisk` with `0 ≤ x, 0 ≤ y` has a
strict inside-disk tube path to `(0, 0)` of length `≤ 7/20`. -/
theorem counter4_path_to_origin_q1 (x y : Real) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : inUnitDisk ⟨x, y⟩) :
    ∃ P : TubePath2 counter4Lines ⟨x, y⟩ ⟨0, 0⟩, P.strictInDisk ∧ P.length ≤ Real.ofRat (7 / 20) := by
  have hL2 : counter4_L2 ∈ counter4Lines := by simp [counter4Lines]
  have hL3 : counter4_L3 ∈ counter4Lines := by simp [counter4Lines]
  have hL4 : counter4_L4 ∈ counter4Lines := by simp [counter4Lines]
  cases Real.le_total y (Real.ofRat (7 / 20)) with
  | inl hy_le =>
    have hq_disk : inUnitDisk ⟨x, 0⟩ := by
      unfold inUnitDisk normSq2 at hd ⊢
      rw [Real.mul_zero, Real.add_zero]
      exact Real.le_trans (by have := Real.add_le_add_left (Real.sq_nonneg y) (x * x); rw [Real.add_zero] at this; exact this) hd
    let P : TubePath2 counter4Lines ⟨x, y⟩ ⟨0, 0⟩ :=
      .offTube (b := ⟨x, 0⟩) (.onTube counter4_L2 hL2 (counter4_L2_contains x) (counter4_L2_contains 0) (.nil ⟨0, 0⟩))
    refine ⟨P, ⟨hd, hq_disk, origin_inUnitDisk⟩, ?_⟩
    simp only [P, TubePath2.length, Real.add_zero]
    apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.ofRat_le (by grind))
    unfold normSq2 Vec2.sub
    simp only [Real.sub_self, Real.mul_zero, Real.zero_add]
    have hsub0 : y - 0 = y := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    rw [hsub0]
    exact Real.sq_le_sq_of_nonneg hy hy_le
  | inr hy_ge =>
    cases Real.le_total x (Real.ofRat (7 / 20)) with
    | inl hx_le =>
      have hq_disk : inUnitDisk ⟨0, y⟩ := by
        unfold inUnitDisk normSq2 at hd ⊢
        rw [Real.mul_zero, Real.zero_add]
        exact Real.le_trans (by have := Real.add_le_add_right (Real.sq_nonneg x) (y * y); rw [Real.zero_add] at this; exact this) hd
      let P : TubePath2 counter4Lines ⟨x, y⟩ ⟨0, 0⟩ :=
        .offTube (b := ⟨0, y⟩) (.onTube counter4_L4 hL4 (counter4_L4_contains y) (counter4_L4_contains 0) (.nil ⟨0, 0⟩))
      refine ⟨P, ⟨hd, hq_disk, origin_inUnitDisk⟩, ?_⟩
      simp only [P, TubePath2.length, Real.add_zero]
      apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.ofRat_le (by grind))
      unfold normSq2 Vec2.sub
      simp only [Real.sub_self, Real.mul_zero, Real.add_zero]
      have hsub0 : x - 0 = x := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
      rw [hsub0]
      exact Real.sq_le_sq_of_nonneg hx hx_le
    | inr hx_ge =>
      have hx_sq_ge : Real.ofRat (49 / 400) ≤ x * x := by
        have h1 := Real.sq_le_sq_of_nonneg (Real.ofRat_le (by grind)) hx_ge
        rw [← Real.ofRat_mul] at h1
        exact Real.le_trans (Real.ofRat_le (by grind)) h1
      have hy_sq_ge : Real.ofRat (49 / 400) ≤ y * y := by
        have h1 := Real.sq_le_sq_of_nonneg (Real.ofRat_le (by grind)) hy_ge
        rw [← Real.ofRat_mul] at h1
        exact Real.le_trans (Real.ofRat_le (by grind)) h1
      have hy_le_19 : y ≤ Real.ofRat (19 / 20) := by
        apply Real.le_of_sq_le_sq (Real.ofRat_le (by grind))
        rw [← Real.ofRat_mul]
        have hsum : Real.ofRat (49 / 400) + y * y ≤ 1 :=
          Real.le_trans (Real.add_le_add_right hx_sq_ge (y * y)) hd
        have hsub : y * y ≤ Real.ofRat (351 / 400) := by
          have := Real.add_le_add_left hsum (-Real.ofRat (49 / 400))
          rw [← Real.add_assoc, Real.neg_add, Real.zero_add] at this
          have hr : -Real.ofRat (49 / 400) + (1 : Real) = Real.ofRat (351 / 400) := by
            rw [← Real.ofRat_neg, ← Real.ofRat_one, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
          rw [hr] at this; exact this
        exact Real.le_trans hsub (Real.ofRat_le (by grind))
      have hx_le_19 : x ≤ Real.ofRat (19 / 20) := by
        apply Real.le_of_sq_le_sq (Real.ofRat_le (by grind))
        rw [← Real.ofRat_mul]
        have hsum : x * x + Real.ofRat (49 / 400) ≤ 1 :=
          Real.le_trans (Real.add_le_add_left hy_sq_ge (x * x)) hd
        have hsub : x * x ≤ Real.ofRat (351 / 400) := by
          have := Real.add_le_add_right hsum (-Real.ofRat (49 / 400))
          rw [Real.add_assoc, Real.add_neg, Real.add_zero] at this
          have hr : (1 : Real) + -Real.ofRat (49 / 400) = Real.ofRat (351 / 400) := by
            rw [← Real.ofRat_neg, ← Real.ofRat_one, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
          rw [hr] at this; exact this
        exact Real.le_trans hsub (Real.ofRat_le (by grind))
      have h035_disk : inUnitDisk ⟨0, Real.ofRat (3 / 5)⟩ := by
        unfold inUnitDisk normSq2
        rw [Real.mul_zero, Real.zero_add, ← Real.ofRat_mul]
        exact Real.ofRat_le (by grind)
      cases Real.le_total x (Real.ofRat (4 / 5)) with
      | inl hx_le45 =>
        have hq_disk : inUnitDisk ⟨x, Real.ofRat (3 / 5)⟩ := by
          unfold inUnitDisk normSq2
          have h1 := Real.sq_le_sq_of_nonneg hx hx_le45
          have h2 : Real.ofRat (4 / 5) * Real.ofRat (4 / 5) + Real.ofRat (3 / 5) * Real.ofRat (3 / 5) = 1 := by
            rw [← Real.ofRat_mul, ← Real.ofRat_mul, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
          rw [← h2]
          exact Real.add_le_add_right h1 _
        let P : TubePath2 counter4Lines ⟨x, y⟩ ⟨0, 0⟩ :=
          .offTube (b := ⟨x, Real.ofRat (3 / 5)⟩)
            (.onTube counter4_L3 hL3 (counter4_L3_contains x) (counter4_L3_contains 0)
              (.onTube counter4_L4 hL4 (counter4_L4_contains (Real.ofRat (3 / 5))) (counter4_L4_contains 0)
                (.nil ⟨0, 0⟩)))
        refine ⟨P, ⟨hd, hq_disk, h035_disk, origin_inUnitDisk⟩, ?_⟩
        simp only [P, TubePath2.length, Real.add_zero]
        apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.ofRat_le (by grind))
        unfold normSq2 Vec2.sub
        simp only [Real.sub_self, Real.mul_zero, Real.zero_add]
        cases Real.le_total (Real.ofRat (3 / 5)) y with
        | inl hy_hi =>
          have hnn : 0 ≤ y - Real.ofRat (3 / 5) := Real.sub_nonneg_of_le hy_hi
          have hle : y - Real.ofRat (3 / 5) ≤ Real.ofRat (7 / 20) := by
            have := Real.add_le_add_right hy_le_19 (-Real.ofRat (3 / 5))
            have hr : Real.ofRat (19 / 20) + -Real.ofRat (3 / 5) = Real.ofRat (7 / 20) := by
              rw [← Real.ofRat_neg, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
            rw [hr] at this; exact this
          exact Real.sq_le_sq_of_nonneg hnn hle
        | inr hy_lo =>
          have hnn : 0 ≤ Real.ofRat (3 / 5) - y := Real.sub_nonneg_of_le hy_lo
          have hle : Real.ofRat (3 / 5) - y ≤ Real.ofRat (7 / 20) := by
            have := Real.sub_le_sub_of_le_of_le (Real.le_refl (Real.ofRat (3 / 5))) hy_ge
            have hr : Real.ofRat (3 / 5) - Real.ofRat (7 / 20) = Real.ofRat (5 / 20) := by
              rw [← Real.ofRat_sub]; exact real_ofRat_eq (by grind)
            rw [hr] at this
            exact Real.le_trans this (Real.ofRat_le (by grind))
          rw [real_sub_sq_comm]
          exact Real.sq_le_sq_of_nonneg hnn hle
      | inr hx_ge45 =>
        have h45_disk : inUnitDisk ⟨Real.ofRat (4 / 5), Real.ofRat (3 / 5)⟩ := by
          unfold inUnitDisk normSq2
          rw [← Real.ofRat_mul, ← Real.ofRat_mul, ← Real.ofRat_add]
          exact Real.ofRat_le (by grind)
        have hy_le35 : y ≤ Real.ofRat (3 / 5) := by
          apply Real.le_of_sq_le_sq (Real.ofRat_le (by grind))
          rw [← Real.ofRat_mul]
          have h1 := Real.sq_le_sq_of_nonneg (Real.ofRat_le (by grind)) hx_ge45
          rw [← Real.ofRat_mul] at h1
          have h1' : Real.ofRat (16 / 25) ≤ x * x := Real.le_trans (Real.ofRat_le (by grind)) h1
          have hsum : Real.ofRat (16 / 25) + y * y ≤ 1 :=
            Real.le_trans (Real.add_le_add_right h1' (y * y)) hd
          have hsub := Real.add_le_add_left hsum (-Real.ofRat (16 / 25))
          rw [← Real.add_assoc, Real.neg_add, Real.zero_add] at hsub
          have hr : -Real.ofRat (16 / 25) + (1 : Real) = Real.ofRat (9 / 25) := by
            rw [← Real.ofRat_neg, ← Real.ofRat_one, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
          rw [hr] at hsub
          exact Real.le_trans hsub (Real.ofRat_le (by grind))
        let P : TubePath2 counter4Lines ⟨x, y⟩ ⟨0, 0⟩ :=
          .offTube (b := ⟨Real.ofRat (4 / 5), Real.ofRat (3 / 5)⟩)
            (.onTube counter4_L3 hL3 (counter4_L3_contains (Real.ofRat (4 / 5))) (counter4_L3_contains 0)
              (.onTube counter4_L4 hL4 (counter4_L4_contains (Real.ofRat (3 / 5))) (counter4_L4_contains 0)
                (.nil ⟨0, 0⟩)))
        refine ⟨P, ⟨hd, h45_disk, h035_disk, origin_inUnitDisk⟩, ?_⟩
        simp only [P, TubePath2.length, Real.add_zero]
        apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.ofRat_le (by grind))
        unfold normSq2 Vec2.sub
        have hdx : (x - Real.ofRat (4 / 5)) * (x - Real.ofRat (4 / 5)) ≤ Real.ofRat (9 / 400) := by
          have hnn : 0 ≤ x - Real.ofRat (4 / 5) := Real.sub_nonneg_of_le hx_ge45
          have hle : x - Real.ofRat (4 / 5) ≤ Real.ofRat (3 / 20) := by
            have := Real.add_le_add_right hx_le_19 (-Real.ofRat (4 / 5))
            have hr : Real.ofRat (19 / 20) + -Real.ofRat (4 / 5) = Real.ofRat (3 / 20) := by
              rw [← Real.ofRat_neg, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
            rw [hr] at this; exact this
          have hsq := Real.sq_le_sq_of_nonneg hnn hle
          rw [← Real.ofRat_mul] at hsq
          exact Real.le_trans hsq (Real.ofRat_le (by grind))
        have hdy : (y - Real.ofRat (3 / 5)) * (y - Real.ofRat (3 / 5)) ≤ Real.ofRat (25 / 400) := by
          have hnn : 0 ≤ Real.ofRat (3 / 5) - y := Real.sub_nonneg_of_le hy_le35
          have hle : Real.ofRat (3 / 5) - y ≤ Real.ofRat (5 / 20) := by
            have := Real.sub_le_sub_of_le_of_le (Real.le_refl (Real.ofRat (3 / 5))) hy_ge
            have hr : Real.ofRat (3 / 5) - Real.ofRat (7 / 20) = Real.ofRat (5 / 20) := by
              rw [← Real.ofRat_sub]; exact real_ofRat_eq (by grind)
            rw [hr] at this; exact this
          rw [real_sub_sq_comm]
          have hsq := Real.sq_le_sq_of_nonneg hnn hle
          rw [← Real.ofRat_mul] at hsq
          exact Real.le_trans hsq (Real.ofRat_le (by grind))
        have hsum := Real.add_le_add hdx hdy
        rw [← Real.ofRat_add] at hsum
        rw [← Real.ofRat_mul]
        exact Real.le_trans hsum (Real.ofRat_le (by grind))

/-- Reflection symmetry maps for `counter4Lines`: reflecting `x ↦ -x` or `y ↦ -y` preserves
`counter4Lines`, `inUnitDisk`, and `dist2`. -/
def flipX (p : Vec2) : Vec2 := ⟨-p.x, p.y⟩
def flipY (p : Vec2) : Vec2 := ⟨p.x, -p.y⟩

theorem inUnitDisk_flipX {p : Vec2} (h : inUnitDisk p) : inUnitDisk (flipX p) := by
  unfold inUnitDisk normSq2 flipX at ⊢
  rw [Real.neg_mul_neg]; exact h

theorem inUnitDisk_flipY {p : Vec2} (h : inUnitDisk p) : inUnitDisk (flipY p) := by
  unfold inUnitDisk normSq2 flipY at ⊢
  rw [Real.neg_mul_neg]; exact h

theorem dist2_flipX (a b : Vec2) : dist2 (flipX a) (flipX b) = dist2 a b := by
  unfold dist2 normSq2 Vec2.sub flipX
  have hx : (-a.x - -b.x) * (-a.x - -b.x) = (a.x - b.x) * (a.x - b.x) := by
    have : -a.x - -b.x = -(a.x - b.x) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add_rev]
    rw [this, Real.neg_mul_neg]
  rw [hx]

theorem dist2_flipY (a b : Vec2) : dist2 (flipY a) (flipY b) = dist2 a b := by
  unfold dist2 normSq2 Vec2.sub flipY
  have hy : (-a.y - -b.y) * (-a.y - -b.y) = (a.y - b.y) * (a.y - b.y) := by
    have : -a.y - -b.y = -(a.y - b.y) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add_rev]
    rw [this, Real.neg_mul_neg]
  rw [hy]

def counter4_flipX_path {a b : Vec2} :
    TubePath2 counter4Lines a b → TubePath2 counter4Lines (flipX a) (flipX b)
  | .nil p => .nil (flipX p)
  | .offTube rest => .offTube (counter4_flipX_path rest)
  | .onTube L hL ha hb rest =>
    have hpres : ∀ p, L.contains p → L.contains (flipX p) := by
      intro p hp
      simp only [counter4Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl
      · obtain ⟨t, rfl⟩ := hp; refine ⟨-t, ?_⟩
        unfold counter4_L1 Vec2.add Vec2.smul flipX
        simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]
      · obtain ⟨t, rfl⟩ := hp; refine ⟨-t, ?_⟩
        unfold counter4_L2 Vec2.add Vec2.smul flipX
        simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]
      · obtain ⟨t, rfl⟩ := hp; refine ⟨-t, ?_⟩
        unfold counter4_L3 Vec2.add Vec2.smul flipX
        simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]
      · obtain ⟨t, rfl⟩ := hp; refine ⟨t, ?_⟩
        unfold counter4_L4 Vec2.add Vec2.smul flipX
        simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, Real.neg_zero]
    .onTube L hL (hpres _ ha) (hpres _ hb) (counter4_flipX_path rest)

theorem counter4_flipX_path_length {a b : Vec2} (P : TubePath2 counter4Lines a b) :
    (counter4_flipX_path P).length = P.length := by
  induction P with
  | nil _ => rfl
  | @offTube x y _ _ ih => simp [counter4_flipX_path, TubePath2.length, dist2_flipX, ih]
  | onTube _ _ _ _ _ ih => simp [counter4_flipX_path, TubePath2.length, ih]

theorem counter4_flipX_path_strict {a b : Vec2} (P : TubePath2 counter4Lines a b)
    (h : P.strictInDisk) : (counter4_flipX_path P).strictInDisk := by
  induction P with
  | nil _ => exact inUnitDisk_flipX h
  | offTube _ ih => exact ⟨inUnitDisk_flipX h.1, ih h.2⟩
  | onTube _ _ _ _ _ ih => exact ⟨inUnitDisk_flipX h.1, ih h.2⟩

theorem counter4_flipY_exists {x y : Vec2} {L : Line2} (hL : L ∈ counter4Lines)
    (hx : L.contains x) (hy : L.contains y) :
    ∃ L', L' ∈ counter4Lines ∧ L'.contains (flipY x) ∧ L'.contains (flipY y) := by
  have hL1 : counter4_L1 ∈ counter4Lines := by simp [counter4Lines]
  have hL2 : counter4_L2 ∈ counter4Lines := by simp [counter4Lines]
  have hL3 : counter4_L3 ∈ counter4Lines := by simp [counter4Lines]
  have hL4 : counter4_L4 ∈ counter4Lines := by simp [counter4Lines]
  simp only [counter4Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · refine ⟨counter4_L3, hL3, ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := hx; refine ⟨t, ?_⟩
      unfold counter4_L1 counter4_L3 Vec2.add Vec2.smul flipY
      have hneg : -(Real.ofRat (-3 / 5)) = Real.ofRat (3 / 5) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, hneg]
    · obtain ⟨t, rfl⟩ := hy; refine ⟨t, ?_⟩
      unfold counter4_L1 counter4_L3 Vec2.add Vec2.smul flipY
      have hneg : -(Real.ofRat (-3 / 5)) = Real.ofRat (3 / 5) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, hneg]
  · refine ⟨counter4_L2, hL2, ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := hx; refine ⟨t, ?_⟩
      unfold counter4_L2 Vec2.add Vec2.smul flipY
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, Real.neg_zero]
    · obtain ⟨t, rfl⟩ := hy; refine ⟨t, ?_⟩
      unfold counter4_L2 Vec2.add Vec2.smul flipY
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, Real.neg_zero]
  · refine ⟨counter4_L1, hL1, ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := hx; refine ⟨t, ?_⟩
      unfold counter4_L1 counter4_L3 Vec2.add Vec2.smul flipY
      have hneg : -(Real.ofRat (3 / 5)) = Real.ofRat (-3 / 5) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, hneg]
    · obtain ⟨t, rfl⟩ := hy; refine ⟨t, ?_⟩
      unfold counter4_L1 counter4_L3 Vec2.add Vec2.smul flipY
      have hneg : -(Real.ofRat (3 / 5)) = Real.ofRat (-3 / 5) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero, hneg]
  · refine ⟨counter4_L4, hL4, ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := hx; refine ⟨-t, ?_⟩
      unfold counter4_L4 Vec2.add Vec2.smul flipY
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]
    · obtain ⟨t, rfl⟩ := hy; refine ⟨-t, ?_⟩
      unfold counter4_L4 Vec2.add Vec2.smul flipY
      simp only [Real.mul_one, Real.zero_add, Real.mul_zero, Real.add_zero]

noncomputable def counter4_flipY_path {a b : Vec2} :
    TubePath2 counter4Lines a b → TubePath2 counter4Lines (flipY a) (flipY b)
  | .nil p => .nil (flipY p)
  | .offTube rest => .offTube (counter4_flipY_path rest)
  | .onTube _ hL ha hb rest =>
    let hex := counter4_flipY_exists hL ha hb
    .onTube (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2 (counter4_flipY_path rest)

theorem counter4_flipY_path_length {a b : Vec2} (P : TubePath2 counter4Lines a b) :
    (counter4_flipY_path P).length = P.length := by
  induction P with
  | nil _ => rfl
  | @offTube x y _ _ ih => simp [counter4_flipY_path, TubePath2.length, dist2_flipY, ih]
  | onTube _ _ _ _ _ ih => simp [counter4_flipY_path, TubePath2.length, ih]

theorem counter4_flipY_path_strict {a b : Vec2} (P : TubePath2 counter4Lines a b)
    (h : P.strictInDisk) : (counter4_flipY_path P).strictInDisk := by
  induction P with
  | nil _ => exact inUnitDisk_flipY h
  | offTube _ ih => exact ⟨inUnitDisk_flipY h.1, ih h.2⟩
  | onTube _ _ _ _ _ ih => exact ⟨inUnitDisk_flipY h.1, ih h.2⟩

/-- Every point `p` in the unit disk has a strict inside-disk tube path to `(0,0)` of length `≤ 7/20`. -/
theorem counter4_path_to_origin (p : Vec2) (hp : inUnitDisk p) :
    ∃ P : TubePath2 counter4Lines p ⟨0, 0⟩, P.strictInDisk ∧ P.length ≤ Real.ofRat (7 / 20) := by
  rcases p with ⟨x, y⟩
  have horigX : flipX ⟨0, 0⟩ = ⟨0, 0⟩ := by unfold flipX; simp [Real.neg_zero]
  have horigY : flipY ⟨0, 0⟩ = ⟨0, 0⟩ := by unfold flipY; simp [Real.neg_zero]
  cases Real.le_total 0 x with
  | inl hx =>
    cases Real.le_total 0 y with
    | inl hy => exact counter4_path_to_origin_q1 x y hx hy hp
    | inr hy =>
      have hy' : 0 ≤ -y := by have := Real.neg_le_neg hy; rw [Real.neg_zero] at this; exact this
      obtain ⟨P, hPs, hPl⟩ := counter4_path_to_origin_q1 x (-y) hx hy' (inUnitDisk_flipY hp)
      have hpy : flipY ⟨x, -y⟩ = ⟨x, y⟩ := by unfold flipY; simp [Real.neg_neg]
      refine ⟨(counter4_flipY_path P).cast hpy horigY,
        TubePath2.cast_strictInDisk hpy horigY _ (counter4_flipY_path_strict P hPs), ?_⟩
      rw [TubePath2.cast_length, counter4_flipY_path_length]; exact hPl
  | inr hx =>
    have hx' : 0 ≤ -x := by have := Real.neg_le_neg hx; rw [Real.neg_zero] at this; exact this
    cases Real.le_total 0 y with
    | inl hy =>
      obtain ⟨P, hPs, hPl⟩ := counter4_path_to_origin_q1 (-x) y hx' hy (inUnitDisk_flipX hp)
      have hpx : flipX ⟨-x, y⟩ = ⟨x, y⟩ := by unfold flipX; simp [Real.neg_neg]
      refine ⟨(counter4_flipX_path P).cast hpx horigX,
        TubePath2.cast_strictInDisk hpx horigX _ (counter4_flipX_path_strict P hPs), ?_⟩
      rw [TubePath2.cast_length, counter4_flipX_path_length]; exact hPl
    | inr hy =>
      have hy' : 0 ≤ -y := by have := Real.neg_le_neg hy; rw [Real.neg_zero] at this; exact this
      obtain ⟨P, hPs, hPl⟩ := counter4_path_to_origin_q1 (-x) (-y) hx' hy' (inUnitDisk_flipY (inUnitDisk_flipX hp))
      have hpx : flipX (flipY ⟨-x, -y⟩) = ⟨x, y⟩ := by unfold flipX flipY; simp [Real.neg_neg]
      have horigXY : flipX (flipY ⟨0, 0⟩) = ⟨0, 0⟩ := by rw [horigY, horigX]
      refine ⟨(counter4_flipX_path (counter4_flipY_path P)).cast hpx horigXY,
        TubePath2.cast_strictInDisk hpx horigXY _ (counter4_flipX_path_strict _ (counter4_flipY_path_strict P hPs)), ?_⟩
      rw [TubePath2.cast_length, counter4_flipX_path_length, counter4_flipY_path_length]; exact hPl

/-- Upper bound for `counter4Lines`: ANY two points in `UnitDisk` have a strict inside-disk
tube path of length `≤ 7/10`. -/
theorem counter4_diameter_le (p q : Vec2) (hp : inUnitDisk p) (hq : inUnitDisk q) :
    ∃ P : TubePath2 counter4Lines p q, P.strictInDisk ∧ P.length ≤ Real.ofRat (7 / 10) := by
  obtain ⟨Pp, hPps, hPpl⟩ := counter4_path_to_origin p hp
  obtain ⟨Pq, hPqs, hPql⟩ := counter4_path_to_origin q hq
  refine ⟨Pp.append Pq.reverse,
    TubePath2.append_strictInDisk Pp Pq.reverse hPps (TubePath2.reverse_strictInDisk Pq hPqs), ?_⟩
  rw [TubePath2.append_length, TubePath2.reverse_length]
  have hsum := Real.add_le_add hPpl hPql
  have hr : Real.ofRat (7 / 20) + Real.ofRat (7 / 20) = Real.ofRat (7 / 10) := by
    rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
  rw [hr] at hsum
  exact hsum

/-- The 4 equi-angular lines through the origin in ℝ² (angles 0, π/4, π/2, 3π/4). -/
noncomputable def halfSqrt2 : Real := sqrt2 * Real.ofRat (1 / 2)

theorem halfSqrt2_sq : halfSqrt2 * halfSqrt2 = Real.ofRat (1 / 2) := by
  unfold halfSqrt2
  calc (sqrt2 * Real.ofRat (1 / 2)) * (sqrt2 * Real.ofRat (1 / 2))
      = (sqrt2 * sqrt2) * (Real.ofRat (1 / 2) * Real.ofRat (1 / 2)) := by
        rw [Real.mul_assoc, ← Real.mul_assoc (Real.ofRat (1/2)) sqrt2 _,
            Real.mul_comm (Real.ofRat (1/2)) sqrt2, Real.mul_assoc sqrt2 _ _, ← Real.mul_assoc]
    _ = Real.ofRat 2 * Real.ofRat (1 / 4) := by rw [sqrt2_sq, ← Real.ofRat_mul]; exact congrArg (Real.ofRat 2 * ·) (real_ofRat_eq (by grind))
    _ = Real.ofRat (1 / 2) := by rw [← Real.ofRat_mul]; exact real_ofRat_eq (by grind)

noncomputable def equi4Lines : List Line2 :=
  [ ⟨⟨0, 0⟩, ⟨1, 0⟩⟩,
    ⟨⟨0, 0⟩, ⟨halfSqrt2, halfSqrt2⟩⟩,
    ⟨⟨0, 0⟩, ⟨0, 1⟩⟩,
    ⟨⟨0, 0⟩, ⟨-halfSqrt2, halfSqrt2⟩⟩ ]

/-- Antipodal witness point `p* = (cos(π/8), sin(π/8))` on the unit circle. -/
noncomputable def pi8Cos : Real := Real.sqrt ((Real.ofRat 2 + sqrt2) * Real.ofRat (1 / 4))
noncomputable def pi8Sin : Real := Real.sqrt ((Real.ofRat 2 - sqrt2) * Real.ofRat (1 / 4))
noncomputable def pi8Pt : Vec2 := ⟨pi8Cos, pi8Sin⟩

theorem pi8Cos_nonneg : (0 : Real) ≤ pi8Cos := Real.sqrt_nonneg _
theorem pi8Sin_nonneg : (0 : Real) ≤ pi8Sin := Real.sqrt_nonneg _

theorem pi8Cos_sq : pi8Cos * pi8Cos = (Real.ofRat 2 + sqrt2) * Real.ofRat (1 / 4) := by
  apply Real.mul_self_sqrt
  exact Real.mul_nonneg (Real.add_nonneg (Real.ofRat_le (by grind)) sqrt2_nonneg) (Real.ofRat_le (by grind))

theorem pi8Sin_sq : pi8Sin * pi8Sin = (Real.ofRat 2 - sqrt2) * Real.ofRat (1 / 4) := by
  apply Real.mul_self_sqrt
  exact Real.mul_nonneg (Real.sub_nonneg_of_le sqrt2_lt_2.1) (Real.ofRat_le (by grind))

theorem pi8Pt_onUnitCircle : onUnitCircle pi8Pt := by
  unfold onUnitCircle normSq2 pi8Pt
  rw [pi8Cos_sq, pi8Sin_sq, ← Real.right_distrib]
  have hsum : (Real.ofRat 2 + sqrt2) + (Real.ofRat 2 - sqrt2) = Real.ofRat 4 := by
    rw [Real.sub_eq_add_neg, Real.add_assoc, ← Real.add_assoc sqrt2 (Real.ofRat 2) (-sqrt2),
        Real.add_comm sqrt2 (Real.ofRat 2), Real.add_assoc (Real.ofRat 2) sqrt2 (-sqrt2),
        Real.add_neg, Real.add_zero, ← Real.ofRat_add]
    exact real_ofRat_eq (by grind)
  rw [hsum, ← Real.ofRat_mul]; exact real_ofRat_eq (by grind)

theorem pi8Pt_neg_onUnitCircle : onUnitCircle pi8Pt.neg := by
  unfold onUnitCircle normSq2 Vec2.neg
  rw [Real.neg_mul_neg, Real.neg_mul_neg]
  exact pi8Pt_onUnitCircle

theorem two_pi8Cos_pi8Sin : (Real.ofRat 2 * pi8Cos) * pi8Sin = halfSqrt2 := by
  have hl_nn : 0 ≤ (Real.ofRat 2 * pi8Cos) * pi8Sin :=
    Real.mul_nonneg (Real.mul_nonneg (Real.ofRat_le (by grind)) pi8Cos_nonneg) pi8Sin_nonneg
  have hr_nn : 0 ≤ halfSqrt2 := Real.mul_nonneg sqrt2_nonneg (Real.ofRat_le (by grind))
  have hsq : ((Real.ofRat 2 * pi8Cos) * pi8Sin) * ((Real.ofRat 2 * pi8Cos) * pi8Sin) =
      halfSqrt2 * halfSqrt2 := by
    rw [halfSqrt2_sq]
    have hre : ((Real.ofRat 2 * pi8Cos) * pi8Sin) * ((Real.ofRat 2 * pi8Cos) * pi8Sin) =
        (Real.ofRat 2 * Real.ofRat 2) * ((pi8Cos * pi8Cos) * (pi8Sin * pi8Sin)) := by
      refine Quotient.inductionOn₂ pi8Cos pi8Sin fun s1 s2 =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((2 * s1.seq n * s2.seq n) * (2 * s1.seq n * s2.seq n)) -
        ((2 * 2) * ((s1.seq n * s1.seq n) * (s2.seq n * s2.seq n))) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hre, pi8Cos_sq, pi8Sin_sq]
    have hprod : ((Real.ofRat 2 + sqrt2) * Real.ofRat (1 / 4)) *
        ((Real.ofRat 2 - sqrt2) * Real.ofRat (1 / 4)) =
        ((Real.ofRat 2 * Real.ofRat 2) - (sqrt2 * sqrt2)) * (Real.ofRat (1 / 4) * Real.ofRat (1 / 4)) := by
      refine Quotient.inductionOn sqrt2 fun s =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : (((2 + s.seq n) * (1 / 4)) * ((2 + -s.seq n) * (1 / 4))) -
        (((2 * 2) + -(s.seq n * s.seq n)) * ((1 / 4) * (1 / 4))) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hprod, sqrt2_sq, ← Real.ofRat_mul, ← Real.ofRat_sub, ← Real.ofRat_mul, ← Real.ofRat_mul, ← Real.ofRat_mul]
    exact real_ofRat_eq (by grind)
  exact Real.le_antisymm
    (Real.le_of_sq_le_sq hr_nn (by rw [hsq]; exact Real.le_refl _))
    (Real.le_of_sq_le_sq hl_nn (by rw [hsq]; exact Real.le_refl _))

/-- Distance from `±pi8Pt` to ANY point on any of the 4 equi-angular lines is `≥ pi8Sin`. -/
theorem equi4_dist_pi8_ge (z : Vec2) (hz : onSomeLine2 equi4Lines z) :
    pi8Sin ≤ dist2 pi8Pt z := by
  apply Real.le_sqrt_of_sq_le (normSq2_nonneg _)
  obtain ⟨L, hL, hLz⟩ := hz
  simp only [equi4Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl
  · have hu : normSq2 ⟨1, 0⟩ = 1 := by unfold normSq2; simp [Real.mul_one, Real.mul_zero, Real.add_zero]
    have h := dist2_origin_line_ge hu hLz (p := pi8Pt)
    have hlhs : (pi8Pt.x * 0 - pi8Pt.y * 1) * (pi8Pt.x * 0 - pi8Pt.y * 1) = pi8Sin * pi8Sin := by
      unfold pi8Pt; simp only [Real.mul_zero, Real.mul_one]
      have : (0 : Real) - pi8Sin = -pi8Sin := by rw [Real.sub_eq_add_neg, Real.zero_add]
      rw [this, Real.neg_mul_neg]
    rw [hlhs] at h; exact h
  · have hu : normSq2 ⟨halfSqrt2, halfSqrt2⟩ = 1 := by
      unfold normSq2; rw [halfSqrt2_sq, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
    have h := dist2_origin_line_ge hu hLz (p := pi8Pt)
    have hlhs : (pi8Pt.x * halfSqrt2 - pi8Pt.y * halfSqrt2) *
        (pi8Pt.x * halfSqrt2 - pi8Pt.y * halfSqrt2) = pi8Sin * pi8Sin := by
      unfold pi8Pt
      have hfac : (pi8Cos * halfSqrt2 - pi8Sin * halfSqrt2) * (pi8Cos * halfSqrt2 - pi8Sin * halfSqrt2) =
          (pi8Cos * pi8Cos + pi8Sin * pi8Sin - (Real.ofRat 2 * pi8Cos) * pi8Sin) * (halfSqrt2 * halfSqrt2) := by
        refine Quotient.inductionOn₃ pi8Cos pi8Sin halfSqrt2 fun s1 s2 s3 =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : ((s1.seq n * s3.seq n + -(s2.seq n * s3.seq n)) * (s1.seq n * s3.seq n + -(s2.seq n * s3.seq n))) -
          ((s1.seq n * s1.seq n + s2.seq n * s2.seq n + -(2 * s1.seq n * s2.seq n)) * (s3.seq n * s3.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      have hcs1 : pi8Cos * pi8Cos + pi8Sin * pi8Sin = 1 := pi8Pt_onUnitCircle
      rw [hfac, hcs1, halfSqrt2_sq, two_pi8Cos_pi8Sin, pi8Sin_sq]
      unfold halfSqrt2
      refine Quotient.inductionOn sqrt2 fun s =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((1 + -(s.seq n * (1 / 2))) * (1 / 2)) - ((2 + -s.seq n) * (1 / 4)) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hlhs] at h; exact h
  · have hu : normSq2 ⟨0, 1⟩ = 1 := by unfold normSq2; simp [Real.mul_one, Real.mul_zero, Real.zero_add]
    have h := dist2_origin_line_ge hu hLz (p := pi8Pt)
    have hlhs : (pi8Pt.x * 1 - pi8Pt.y * 0) * (pi8Pt.x * 1 - pi8Pt.y * 0) = pi8Cos * pi8Cos := by
      unfold pi8Pt; simp only [Real.mul_zero, Real.mul_one]
      have : pi8Cos - (0 : Real) = pi8Cos := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
      rw [this]
    rw [hlhs] at h
    have hsc : pi8Sin * pi8Sin ≤ pi8Cos * pi8Cos := by
      rw [pi8Sin_sq, pi8Cos_sq]
      apply Real.mul_le_mul_of_nonneg_right _ (Real.ofRat_le (by grind))
      have hneg : -sqrt2 ≤ sqrt2 := by
        have := Real.neg_le_neg sqrt2_nonneg; rw [Real.neg_zero] at this
        exact Real.le_trans this sqrt2_nonneg
      exact Real.add_le_add_left hneg (Real.ofRat 2)
    exact Real.le_trans hsc h
  · have hu : normSq2 ⟨-halfSqrt2, halfSqrt2⟩ = 1 := by
      unfold normSq2; rw [Real.neg_mul_neg, halfSqrt2_sq, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
    have h := dist2_origin_line_ge hu hLz (p := pi8Pt)
    have hlhs : (pi8Pt.x * halfSqrt2 - pi8Pt.y * -halfSqrt2) *
        (pi8Pt.x * halfSqrt2 - pi8Pt.y * -halfSqrt2) = pi8Cos * pi8Cos := by
      unfold pi8Pt
      have hfac : (pi8Cos * halfSqrt2 - pi8Sin * -halfSqrt2) * (pi8Cos * halfSqrt2 - pi8Sin * -halfSqrt2) =
          (pi8Cos * pi8Cos + pi8Sin * pi8Sin + (Real.ofRat 2 * pi8Cos) * pi8Sin) * (halfSqrt2 * halfSqrt2) := by
        refine Quotient.inductionOn₃ pi8Cos pi8Sin halfSqrt2 fun s1 s2 s3 =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : ((s1.seq n * s3.seq n + -(s2.seq n * -s3.seq n)) * (s1.seq n * s3.seq n + -(s2.seq n * -s3.seq n))) -
          ((s1.seq n * s1.seq n + s2.seq n * s2.seq n + (2 * s1.seq n * s2.seq n)) * (s3.seq n * s3.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      have hcs1 : pi8Cos * pi8Cos + pi8Sin * pi8Sin = 1 := pi8Pt_onUnitCircle
      rw [hfac, hcs1, halfSqrt2_sq, two_pi8Cos_pi8Sin, pi8Cos_sq]
      unfold halfSqrt2
      refine Quotient.inductionOn sqrt2 fun s =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((1 + s.seq n * (1 / 2)) * (1 / 2)) - ((2 + s.seq n) * (1 / 4)) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hlhs] at h
    have hsc : pi8Sin * pi8Sin ≤ pi8Cos * pi8Cos := by
      rw [pi8Sin_sq, pi8Cos_sq]
      apply Real.mul_le_mul_of_nonneg_right _ (Real.ofRat_le (by grind))
      have hneg : -sqrt2 ≤ sqrt2 := by
        have := Real.neg_le_neg sqrt2_nonneg; rw [Real.neg_zero] at this
        exact Real.le_trans this sqrt2_nonneg
      exact Real.add_le_add_left hneg (Real.ofRat 2)
    exact Real.le_trans hsc h

theorem equi4_dist_neg_pi8_ge (z : Vec2) (hz : onSomeLine2 equi4Lines z) :
    pi8Sin ≤ dist2 pi8Pt.neg z := by
  have hneg_z : onSomeLine2 equi4Lines z.neg := by
    obtain ⟨L, hL, t, rfl⟩ := hz
    refine ⟨L, hL, -t, ?_⟩
    have hb0 : L.base = ⟨0, 0⟩ := by
      simp only [equi4Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl | rfl <;> rfl
    rw [hb0]
    unfold Vec2.neg Vec2.add Vec2.smul
    simp only [Real.zero_add, Real.neg_mul]
  have hdist : dist2 pi8Pt.neg z = dist2 pi8Pt z.neg := by
    unfold dist2 normSq2 Vec2.sub Vec2.neg
    rw [real_neg_sub_sq, real_neg_sub_sq]
  rw [hdist]
  exact equi4_dist_pi8_ge z.neg hneg_z

theorem two_pi8Sin_sq : (pi8Sin + pi8Sin) * (pi8Sin + pi8Sin) = Real.ofRat 2 - sqrt2 := by
  have h4 : (pi8Sin + pi8Sin) * (pi8Sin + pi8Sin) = Real.ofRat 4 * (pi8Sin * pi8Sin) := by
    refine Quotient.inductionOn pi8Sin fun s =>
      Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
    dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
    have h0 : ((s.seq n + s.seq n) * (s.seq n + s.seq n)) - (4 * (s.seq n * s.seq n)) = 0 := by grind
    rw [h0]; unfold ratAbs; grind
  rw [h4, pi8Sin_sq, Real.mul_comm (Real.ofRat 4) _, Real.mul_assoc, ← Real.ofRat_mul]
  have h1 : Real.ofRat (1 / 4 * 4) = 1 := real_ofRat_eq (by grind)
  rw [h1, Real.mul_one]

/-- Lower bound for 4 equi-angular lines through the origin: EVERY `TubePath2` from `pi8Pt` to
`-pi8Pt` has length `≥ 2 * pi8Sin = √(2 - √2) > 7/10`. -/
theorem equi4_diameter_gt_7_10 (P : TubePath2 equi4Lines pi8Pt pi8Pt.neg) :
    Real.ofRat (7 / 10) < P.length := by
  have h2 : dist2 pi8Pt pi8Pt.neg = Real.ofRat 2 := by
    unfold dist2 normSq2 Vec2.sub Vec2.neg
    have h4 : (pi8Pt.x - -pi8Pt.x) * (pi8Pt.x - -pi8Pt.x) +
        (pi8Pt.y - -pi8Pt.y) * (pi8Pt.y - -pi8Pt.y) = Real.ofRat 2 * Real.ofRat 2 := by
      have h1 : normSq2 pi8Pt = 1 := pi8Pt_onUnitCircle
      unfold normSq2 at h1
      have hre : (pi8Pt.x - -pi8Pt.x) * (pi8Pt.x - -pi8Pt.x) +
          (pi8Pt.y - -pi8Pt.y) * (pi8Pt.y - -pi8Pt.y) =
          Real.ofRat 4 * (pi8Pt.x * pi8Pt.x + pi8Pt.y * pi8Pt.y) := by
        refine Quotient.inductionOn₂ pi8Pt.x pi8Pt.y fun s1 s2 =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : ((s1.seq n + -(-s1.seq n)) * (s1.seq n + -(-s1.seq n)) +
          (s2.seq n + -(-s2.seq n)) * (s2.seq n + -(-s2.seq n))) -
          (4 * (s1.seq n * s1.seq n + s2.seq n * s2.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      rw [hre, h1, Real.mul_one, ← Real.ofRat_mul]; exact real_ofRat_eq (by grind)
    rw [h4, Real.sqrt_mul_self (Real.ofRat_le (by grind))]
  have hle2 : pi8Sin + pi8Sin ≤ dist2 pi8Pt pi8Pt.neg := by
    rw [h2]
    apply Real.le_of_sq_le_sq (Real.ofRat_le (by grind))
    rw [two_pi8Sin_sq, ← Real.ofRat_mul]
    have hneg : -sqrt2 ≤ 0 := by have := Real.neg_le_neg sqrt2_nonneg; rw [Real.neg_zero] at this; exact this
    have h1 := Real.add_le_add_left hneg (Real.ofRat 2)
    rw [Real.add_zero] at h1
    exact Real.le_trans h1 (Real.ofRat_le (by grind))
  have hPlen : pi8Sin + pi8Sin ≤ P.length :=
    TubePath2.length_ge_two_mul hle2 equi4_dist_pi8_ge equi4_dist_neg_pi8_ge P
  have h710_lt : Real.ofRat (7 / 10) < pi8Sin + pi8Sin := by
    apply Real.lt_of_sq_lt_sq (Real.add_nonneg pi8Sin_nonneg pi8Sin_nonneg)
    rw [two_pi8Sin_sq, ← Real.ofRat_mul]
    have hlt := sqrt2_lt_151_100
    have h1 : Real.ofRat (7 / 10 * (7 / 10)) + sqrt2 < Real.ofRat (7 / 10 * (7 / 10)) + Real.ofRat (151 / 100) :=
      Real.add_lt_add_left hlt _
    have hr : Real.ofRat (7 / 10 * (7 / 10)) + Real.ofRat (151 / 100) = Real.ofRat 2 := by
      rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
    rw [hr] at h1
    have h2 := Real.add_lt_add_right h1 (-sqrt2)
    rw [Real.add_assoc, Real.add_neg, Real.add_zero] at h2
    exact h2
  exact Real.lt_of_lt_of_le h710_lt hPlen

/-- **MAIN THEOREM 1A (Disproof of O'Rourke's 2D Equi-Angular Conjecture, `n = 4`, strict inside-disk model)**:
There exist 4 lines intersecting the unit disk whose strict inside-disk tube-diameter is at most `7/10`,
whereas 4 equi-angular lines through the center have antipodal points on the unit circle whose
(even unrestricted!) tube-distance is strictly greater than `7/10`. -/
theorem disproof_orourke_2d_strict_n4 :
    (counter4Lines.length = 4) ∧
    (∀ L, L ∈ counter4Lines → L.intersectsDisk) ∧
    (∀ p q : Vec2, inUnitDisk p → inUnitDisk q →
      ∃ P : TubePath2 counter4Lines p q, P.strictInDisk ∧ P.length ≤ Real.ofRat (7 / 10)) ∧
    (∃ p q : Vec2, onUnitCircle p ∧ onUnitCircle q ∧
      ∀ P : TubePath2 equi4Lines p q, Real.ofRat (7 / 10) < P.length) :=
  ⟨rfl, counter4Lines_intersectDisk, counter4_diameter_le,
   ⟨pi8Pt, pi8Pt.neg, pi8Pt_onUnitCircle, pi8Pt_neg_onUnitCircle, equi4_diameter_gt_7_10⟩⟩

/-! ### Part 3B: Disproof for `n = 2` (Literal Infinite-Line Model) -/

def counter2_L1 : Line2 := ⟨⟨0, Real.ofRat (1 / 2)⟩, ⟨1, Real.ofRat (1 / 100)⟩⟩
def counter2_L2 : Line2 := ⟨⟨0, Real.ofRat (-1 / 2)⟩, ⟨1, Real.ofRat (-1 / 100)⟩⟩
def counter2Lines : List Line2 := [counter2_L1, counter2_L2]
def equi2Lines : List Line2 := [⟨⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 1⟩⟩]

theorem counter2Lines_intersectDisk : ∀ L, L ∈ counter2Lines → L.intersectsDisk := by
  intro L hL
  simp only [counter2Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · refine ⟨⟨0, Real.ofRat (1 / 2)⟩, ⟨0, ?_⟩, ?_⟩
    · unfold counter2_L1 Vec2.add Vec2.smul; simp only [Real.zero_mul, Real.add_zero]
    · unfold inUnitDisk normSq2; rw [Real.mul_zero, Real.zero_add, ← Real.ofRat_mul]; exact Real.ofRat_le (by grind)
  · refine ⟨⟨0, Real.ofRat (-1 / 2)⟩, ⟨0, ?_⟩, ?_⟩
    · unfold counter2_L2 Vec2.add Vec2.smul; simp only [Real.zero_mul, Real.add_zero]
    · unfold inUnitDisk normSq2; rw [Real.mul_zero, Real.zero_add, ← Real.ofRat_mul]; exact Real.ofRat_le (by grind)

theorem counter2_L1_contains_hub : counter2_L1.contains ⟨Real.ofRat (-50), 0⟩ := by
  refine ⟨Real.ofRat (-50), ?_⟩
  unfold counter2_L1 Vec2.add Vec2.smul
  have h1 : Real.ofRat (-50) = (0 : Real) + Real.ofRat (-50) * 1 := by rw [Real.mul_one, Real.zero_add]
  have h2 : (0 : Real) = Real.ofRat (1 / 2) + Real.ofRat (-50) * Real.ofRat (1 / 100) := by
    rw [← Real.ofRat_mul, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
  exact congr (congrArg Vec2.mk h1) h2

theorem counter2_L2_contains_hub : counter2_L2.contains ⟨Real.ofRat (-50), 0⟩ := by
  refine ⟨Real.ofRat (-50), ?_⟩
  unfold counter2_L2 Vec2.add Vec2.smul
  have h1 : Real.ofRat (-50) = (0 : Real) + Real.ofRat (-50) * 1 := by rw [Real.mul_one, Real.zero_add]
  have h2 : (0 : Real) = Real.ofRat (-1 / 2) + Real.ofRat (-50) * Real.ofRat (-1 / 100) := by
    rw [← Real.ofRat_mul, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
  exact congr (congrArg Vec2.mk h1) h2

theorem counter2_path_to_hub (p : Vec2) (hp : inUnitDisk p) :
    ∃ P : TubePath2 counter2Lines p ⟨Real.ofRat (-50), 0⟩, P.length ≤ Real.ofRat (51 / 100) := by
  rcases p with ⟨x, y⟩
  have hL1 : counter2_L1 ∈ counter2Lines := by simp [counter2Lines]
  have hL2 : counter2_L2 ∈ counter2Lines := by simp [counter2Lines]
  have h01 : (0 : Real) ≤ 1 := Real.ofRat_le (by grind)
  have hx_le1 : x ≤ 1 := by
    apply Real.le_of_sq_le_sq h01
    rw [Real.mul_one]
    exact Real.le_trans (by have := Real.add_le_add_left (Real.sq_nonneg y) (x * x); rw [Real.add_zero] at this; exact this) hp
  have hx_ge_neg1 : Real.ofRat (-1) ≤ x := by
    have : -x ≤ 1 := by
      apply Real.le_of_sq_le_sq h01
      rw [Real.neg_mul_neg, Real.mul_one]
      exact Real.le_trans (by have := Real.add_le_add_left (Real.sq_nonneg y) (x * x); rw [Real.add_zero] at this; exact this) hp
    have := Real.neg_le_neg this; rw [Real.neg_neg] at this
    have hneg1 : -(1 : Real) = Real.ofRat (-1) := by rw [← Real.ofRat_one, ← Real.ofRat_neg]
    rw [hneg1] at this; exact this
  have hy_le1 : y ≤ 1 := by
    apply Real.le_of_sq_le_sq h01
    rw [Real.mul_one]
    exact Real.le_trans (by have := Real.add_le_add_right (Real.sq_nonneg x) (y * y); rw [Real.zero_add] at this; exact this) hp
  have hy_ge_neg1 : Real.ofRat (-1) ≤ y := by
    have : -y ≤ 1 := by
      apply Real.le_of_sq_le_sq h01
      rw [Real.neg_mul_neg, Real.mul_one]
      exact Real.le_trans (by have := Real.add_le_add_right (Real.sq_nonneg x) (y * y); rw [Real.zero_add] at this; exact this) hp
    have := Real.neg_le_neg this; rw [Real.neg_neg] at this
    have hneg1 : -(1 : Real) = Real.ofRat (-1) := by rw [← Real.ofRat_one, ← Real.ofRat_neg]
    rw [hneg1] at this; exact this
  have hxs_hi : x * Real.ofRat (1 / 100) ≤ Real.ofRat (1 / 100) := by
    have := Real.mul_le_mul_of_nonneg_right (c := Real.ofRat (1 / 100)) hx_le1 (Real.ofRat_le (by grind))
    rw [Real.one_mul] at this; exact this
  have hxs_lo : Real.ofRat (-1 / 100) ≤ x * Real.ofRat (1 / 100) := by
    have h1 := Real.mul_le_mul_of_nonneg_right (c := Real.ofRat (1 / 100)) hx_ge_neg1 (Real.ofRat_le (by grind))
    rw [← Real.ofRat_mul] at h1
    exact Real.le_trans (Real.ofRat_le (by grind)) h1
  cases Real.le_total 0 y with
  | inl hy =>
    let y1 := Real.ofRat (1 / 2) + x * Real.ofRat (1 / 100)
    have hq_on : counter2_L1.contains ⟨x, y1⟩ :=
      ⟨x, by unfold counter2_L1 Vec2.add Vec2.smul; simp only [Real.mul_one, Real.zero_add]; rfl⟩
    let P : TubePath2 counter2Lines ⟨x, y⟩ ⟨Real.ofRat (-50), 0⟩ :=
      .offTube (b := ⟨x, y1⟩) (.onTube counter2_L1 hL1 hq_on counter2_L1_contains_hub (.nil _))
    refine ⟨P, ?_⟩
    simp only [P, TubePath2.length, Real.add_zero]
    apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.ofRat_le (by grind))
    unfold normSq2 Vec2.sub
    simp only [Real.sub_self, Real.mul_zero, Real.zero_add]
    have hhi : y - y1 ≤ Real.ofRat (51 / 100) := by
      have h1 : Real.ofRat (49 / 100) ≤ y1 := by
        have := Real.add_le_add_left hxs_lo (Real.ofRat (1 / 2))
        have hr : Real.ofRat (1 / 2) + Real.ofRat (-1 / 100) = Real.ofRat (49 / 100) := by
          rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
        rw [hr] at this; exact this
      have := Real.sub_le_sub_of_le_of_le hy_le1 h1
      have hr : (1 : Real) - Real.ofRat (49 / 100) = Real.ofRat (51 / 100) := by
        rw [← Real.ofRat_one, ← Real.ofRat_sub]; exact real_ofRat_eq (by grind)
      rw [hr] at this; exact this
    have hlo : y1 - y ≤ Real.ofRat (51 / 100) := by
      have h1 : y1 ≤ Real.ofRat (51 / 100) := by
        have := Real.add_le_add_left hxs_hi (Real.ofRat (1 / 2))
        have hr : Real.ofRat (1 / 2) + Real.ofRat (1 / 100) = Real.ofRat (51 / 100) := by
          rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
        rw [hr] at this; exact this
      have := Real.sub_le_sub_of_le_of_le h1 hy
      have hr : Real.ofRat (51 / 100) - (0 : Real) = Real.ofRat (51 / 100) := by
        rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
      rw [hr] at this; exact this
    cases Real.le_total y1 y with
    | inl hle => exact Real.sq_le_sq_of_nonneg (Real.sub_nonneg_of_le hle) hhi
    | inr hle =>
      rw [real_sub_sq_comm]
      exact Real.sq_le_sq_of_nonneg (Real.sub_nonneg_of_le hle) hlo
  | inr hy =>
    let y2 := Real.ofRat (-1 / 2) + x * Real.ofRat (-1 / 100)
    have hq_on : counter2_L2.contains ⟨x, y2⟩ :=
      ⟨x, by unfold counter2_L2 Vec2.add Vec2.smul; simp only [Real.mul_one, Real.zero_add]; rfl⟩
    let P : TubePath2 counter2Lines ⟨x, y⟩ ⟨Real.ofRat (-50), 0⟩ :=
      .offTube (b := ⟨x, y2⟩) (.onTube counter2_L2 hL2 hq_on counter2_L2_contains_hub (.nil _))
    refine ⟨P, ?_⟩
    simp only [P, TubePath2.length, Real.add_zero]
    apply Real.sqrt_le_of_le_sq (normSq2_nonneg _) (Real.ofRat_le (by grind))
    unfold normSq2 Vec2.sub
    simp only [Real.sub_self, Real.mul_zero, Real.zero_add]
    have hxs2_eq : x * Real.ofRat (-1 / 100) = -(x * Real.ofRat (1 / 100)) := by
      have : Real.ofRat (-1 / 100) = -Real.ofRat (1 / 100) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
      rw [this, Real.mul_neg]
    have hy2_hi : y2 ≤ Real.ofRat (-49 / 100) := by
      have h1 : x * Real.ofRat (-1 / 100) ≤ Real.ofRat (1 / 100) := by
        rw [hxs2_eq]; have := Real.neg_le_neg hxs_lo
        have hr : -Real.ofRat (-1 / 100) = Real.ofRat (1 / 100) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
        rw [hr] at this; exact this
      have := Real.add_le_add_left h1 (Real.ofRat (-1 / 2))
      have hr : Real.ofRat (-1 / 2) + Real.ofRat (1 / 100) = Real.ofRat (-49 / 100) := by
        rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
      rw [hr] at this; exact this
    have hy2_lo : Real.ofRat (-51 / 100) ≤ y2 := by
      have h1 : Real.ofRat (-1 / 100) ≤ x * Real.ofRat (-1 / 100) := by
        rw [hxs2_eq]; have := Real.neg_le_neg hxs_hi
        have hr : -Real.ofRat (1 / 100) = Real.ofRat (-1 / 100) := by rw [← Real.ofRat_neg]; exact real_ofRat_eq (by grind)
        rw [hr] at this; exact this
      have := Real.add_le_add_left h1 (Real.ofRat (-1 / 2))
      have hr : Real.ofRat (-1 / 2) + Real.ofRat (-1 / 100) = Real.ofRat (-51 / 100) := by
        rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
      rw [hr] at this; exact this
    have hhi : y - y2 ≤ Real.ofRat (51 / 100) := by
      have := Real.sub_le_sub_of_le_of_le hy hy2_lo
      have hr : (0 : Real) - Real.ofRat (-51 / 100) = Real.ofRat (51 / 100) := by
        rw [← Real.ofRat_zero, ← Real.ofRat_sub]; exact real_ofRat_eq (by grind)
      rw [hr] at this; exact this
    have hlo : y2 - y ≤ Real.ofRat (51 / 100) := by
      have := Real.sub_le_sub_of_le_of_le hy2_hi hy_ge_neg1
      have hr : Real.ofRat (-49 / 100) - Real.ofRat (-1) = Real.ofRat (51 / 100) := by
        rw [← Real.ofRat_sub]; exact real_ofRat_eq (by grind)
      rw [hr] at this; exact this
    cases Real.le_total y2 y with
    | inl hle => exact Real.sq_le_sq_of_nonneg (Real.sub_nonneg_of_le hle) hhi
    | inr hle =>
      rw [real_sub_sq_comm]
      exact Real.sq_le_sq_of_nonneg (Real.sub_nonneg_of_le hle) hlo

theorem counter2_diameter_le (p q : Vec2) (hp : inUnitDisk p) (hq : inUnitDisk q) :
    ∃ P : TubePath2 counter2Lines p q, P.length ≤ Real.ofRat (51 / 50) := by
  obtain ⟨Pp, hPpl⟩ := counter2_path_to_hub p hp
  obtain ⟨Pq, hPql⟩ := counter2_path_to_hub q hq
  refine ⟨Pp.append Pq.reverse, ?_⟩
  rw [TubePath2.append_length, TubePath2.reverse_length]
  have hsum := Real.add_le_add hPpl hPql
  have hr : Real.ofRat (51 / 100) + Real.ofRat (51 / 100) = Real.ofRat (51 / 50) := by
    rw [← Real.ofRat_add]; exact real_ofRat_eq (by grind)
  rw [hr] at hsum; exact hsum

noncomputable def pi4Pt : Vec2 := ⟨halfSqrt2, halfSqrt2⟩

theorem pi4Pt_onUnitCircle : onUnitCircle pi4Pt := by
  unfold onUnitCircle normSq2 pi4Pt
  rw [halfSqrt2_sq, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)

theorem pi4Pt_neg_onUnitCircle : onUnitCircle pi4Pt.neg := by
  unfold onUnitCircle normSq2 Vec2.neg
  rw [Real.neg_mul_neg, Real.neg_mul_neg]
  exact pi4Pt_onUnitCircle

theorem equi2_diameter_gt_51_50 (P : TubePath2 equi2Lines pi4Pt pi4Pt.neg) :
    Real.ofRat (51 / 50) < P.length := by
  have hdist_ge : ∀ z, onSomeLine2 equi2Lines z → halfSqrt2 ≤ dist2 pi4Pt z := by
    intro z ⟨L, hL, hLz⟩
    apply Real.le_sqrt_of_sq_le (normSq2_nonneg _)
    simp only [equi2Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · have hu : normSq2 ⟨1, 0⟩ = 1 := by unfold normSq2; simp [Real.mul_one, Real.mul_zero, Real.add_zero]
      have h := dist2_origin_line_ge hu hLz (p := pi4Pt)
      have hlhs : (pi4Pt.x * 0 - pi4Pt.y * 1) * (pi4Pt.x * 0 - pi4Pt.y * 1) = halfSqrt2 * halfSqrt2 := by
        unfold pi4Pt; simp only [Real.mul_zero, Real.mul_one]
        have : (0 : Real) - halfSqrt2 = -halfSqrt2 := by rw [Real.sub_eq_add_neg, Real.zero_add]
        rw [this, Real.neg_mul_neg]
      rw [hlhs] at h; exact h
    · have hu : normSq2 ⟨0, 1⟩ = 1 := by unfold normSq2; simp [Real.mul_one, Real.mul_zero, Real.zero_add]
      have h := dist2_origin_line_ge hu hLz (p := pi4Pt)
      have hlhs : (pi4Pt.x * 1 - pi4Pt.y * 0) * (pi4Pt.x * 1 - pi4Pt.y * 0) = halfSqrt2 * halfSqrt2 := by
        unfold pi4Pt; simp only [Real.mul_zero, Real.mul_one]
        have : halfSqrt2 - (0 : Real) = halfSqrt2 := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
        rw [this]
      rw [hlhs] at h; exact h
  have hdist_neg_ge : ∀ z, onSomeLine2 equi2Lines z → halfSqrt2 ≤ dist2 pi4Pt.neg z := by
    intro z hz
    have hneg_z : onSomeLine2 equi2Lines z.neg := by
      obtain ⟨L, hL, t, rfl⟩ := hz
      refine ⟨L, hL, -t, ?_⟩
      have hb0 : L.base = ⟨0, 0⟩ := by
        simp only [equi2Lines, List.mem_cons, List.not_mem_nil, or_false] at hL
        rcases hL with rfl | rfl <;> rfl
      rw [hb0]; unfold Vec2.neg Vec2.add Vec2.smul; simp only [Real.zero_add, Real.neg_mul]
    have hdist : dist2 pi4Pt.neg z = dist2 pi4Pt z.neg := by
      unfold dist2 normSq2 Vec2.sub Vec2.neg
      rw [real_neg_sub_sq, real_neg_sub_sq]
    rw [hdist]; exact hdist_ge z.neg hneg_z
  have hsum_eq : halfSqrt2 + halfSqrt2 = sqrt2 := by
    unfold halfSqrt2; rw [← Real.left_distrib, ← Real.ofRat_add]
    have h1 : Real.ofRat (1 / 2 + 1 / 2) = 1 := real_ofRat_eq (by grind)
    rw [h1, Real.mul_one]
  have h2 : dist2 pi4Pt pi4Pt.neg = Real.ofRat 2 := by
    unfold dist2 normSq2 Vec2.sub Vec2.neg
    have h4 : (pi4Pt.x - -pi4Pt.x) * (pi4Pt.x - -pi4Pt.x) +
        (pi4Pt.y - -pi4Pt.y) * (pi4Pt.y - -pi4Pt.y) = Real.ofRat 2 * Real.ofRat 2 := by
      have h1 : normSq2 pi4Pt = 1 := pi4Pt_onUnitCircle
      unfold normSq2 at h1
      have hre : (pi4Pt.x - -pi4Pt.x) * (pi4Pt.x - -pi4Pt.x) +
          (pi4Pt.y - -pi4Pt.y) * (pi4Pt.y - -pi4Pt.y) =
          Real.ofRat 4 * (pi4Pt.x * pi4Pt.x + pi4Pt.y * pi4Pt.y) := by
        refine Quotient.inductionOn₂ pi4Pt.x pi4Pt.y fun s1 s2 =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : ((s1.seq n + -(-s1.seq n)) * (s1.seq n + -(-s1.seq n)) +
          (s2.seq n + -(-s2.seq n)) * (s2.seq n + -(-s2.seq n))) -
          (4 * (s1.seq n * s1.seq n + s2.seq n * s2.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      rw [hre, h1, Real.mul_one, ← Real.ofRat_mul]; exact real_ofRat_eq (by grind)
    rw [h4, Real.sqrt_mul_self (Real.ofRat_le (by grind))]
  have hPlen : sqrt2 ≤ P.length := by
    rw [← hsum_eq]
    apply TubePath2.length_ge_two_mul _ hdist_ge hdist_neg_ge P
    rw [hsum_eq, h2]; exact sqrt2_lt_2.1
  have h51_lt : Real.ofRat (51 / 50) < sqrt2 := by
    apply Real.lt_of_sq_lt_sq sqrt2_nonneg
    rw [sqrt2_sq, ← Real.ofRat_mul]
    exact Real.ofRat_lt (by grind)
  exact Real.lt_of_lt_of_le h51_lt hPlen

/-- **MAIN THEOREM 1B (Disproof of O'Rourke's 2D Equi-Angular Conjecture, `n = 2`, literal infinite-line model)**:
Under the literal wording of O'Rourke's problem (infinite lines intersecting the unit disk,
zero distance between any two points on the same line), already `n = 2` lines achieve
diameter `≤ 51/50 = 1.02`, strictly beating 2 equi-angular lines through the center (`√2 > 51/50`). -/
theorem disproof_orourke_2d_unrestricted_n2 :
    (counter2Lines.length = 2) ∧
    (∀ L, L ∈ counter2Lines → L.intersectsDisk) ∧
    (∀ p q : Vec2, inUnitDisk p → inUnitDisk q →
      ∃ P : TubePath2 counter2Lines p q, P.length ≤ Real.ofRat (51 / 50)) ∧
    (∃ p q : Vec2, onUnitCircle p ∧ onUnitCircle q ∧
      ∀ P : TubePath2 equi2Lines p q, Real.ofRat (51 / 50) < P.length) :=
  ⟨rfl, counter2Lines_intersectDisk, counter2_diameter_le,
   ⟨pi4Pt, pi4Pt.neg, pi4Pt_onUnitCircle, pi4Pt_neg_onUnitCircle, equi2_diameter_gt_51_50⟩⟩

/-! ## Part 4: 3D Euclidean Geometry, `n = 1, 2` Uselessness, and `n = 3` Coordinate Axes Upper Bound -/

structure Vec3 where
  x : Real
  y : Real
  z : Real

def Vec3.sub (a b : Vec3) : Vec3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def Vec3.add (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def Vec3.neg (a : Vec3) : Vec3 := ⟨-a.x, -a.y, -a.z⟩
def Vec3.smul (t : Real) (a : Vec3) : Vec3 := ⟨t * a.x, t * a.y, t * a.z⟩

def dot3 (a b : Vec3) : Real := a.x * b.x + a.y * b.y + a.z * b.z
def normSq3 (a : Vec3) : Real := a.x * a.x + a.y * a.y + a.z * a.z
def dist3 (a b : Vec3) : Real := Real.sqrt (normSq3 (a.sub b))

def cross3 (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

def inUnitBall3 (p : Vec3) : Prop := normSq3 p ≤ 1
def onUnitSphere3 (p : Vec3) : Prop := normSq3 p = 1

theorem normSq3_nonneg (a : Vec3) : (0 : Real) ≤ normSq3 a :=
  Real.add_nonneg (Real.add_nonneg (Real.sq_nonneg a.x) (Real.sq_nonneg a.y)) (Real.sq_nonneg a.z)

theorem dist3_comm (a b : Vec3) : dist3 a b = dist3 b a := by
  unfold dist3 normSq3 Vec3.sub
  rw [real_sub_sq_comm a.x b.x, real_sub_sq_comm a.y b.y, real_sub_sq_comm a.z b.z]

theorem cauchy_schwarz_3d (a b : Vec3) :
    dot3 a b * dot3 a b ≤ normSq3 a * normSq3 b := by
  have hsq : (0 : Real) ≤ normSq3 (cross3 a b) := normSq3_nonneg _
  have hid : normSq3 a * normSq3 b - dot3 a b * dot3 a b = normSq3 (cross3 a b) := by
    unfold normSq3 dot3 cross3
    rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
    refine Quotient.inductionOn₃ ax ay az fun s1 s2 s3 =>
      Quotient.inductionOn₃ bx by_ bz fun s4 s5 s6 =>
      Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
    dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
    have h0 : ((s1.seq n * s1.seq n + s2.seq n * s2.seq n + s3.seq n * s3.seq n) *
        (s4.seq n * s4.seq n + s5.seq n * s5.seq n + s6.seq n * s6.seq n) +
        -((s1.seq n * s4.seq n + s2.seq n * s5.seq n + s3.seq n * s6.seq n) *
          (s1.seq n * s4.seq n + s2.seq n * s5.seq n + s3.seq n * s6.seq n))) -
      ((s2.seq n * s6.seq n + -(s3.seq n * s5.seq n)) * (s2.seq n * s6.seq n + -(s3.seq n * s5.seq n)) +
       (s3.seq n * s4.seq n + -(s1.seq n * s6.seq n)) * (s3.seq n * s4.seq n + -(s1.seq n * s6.seq n)) +
       (s1.seq n * s5.seq n + -(s2.seq n * s4.seq n)) * (s1.seq n * s5.seq n + -(s2.seq n * s4.seq n))) = 0 := by grind
    rw [h0]; unfold ratAbs; grind
  rw [← hid] at hsq
  exact Real.le_of_sub_nonneg hsq

theorem dot3_cross3_left (a b : Vec3) : dot3 a (cross3 a b) = 0 := by
  unfold dot3 cross3
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  refine Quotient.inductionOn₃ ax ay az fun s1 s2 s3 =>
    Quotient.inductionOn₃ bx by_ bz fun s4 s5 s6 =>
    Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
  have h0 : (s1.seq n * (s2.seq n * s6.seq n + -(s3.seq n * s5.seq n)) +
      s2.seq n * (s3.seq n * s4.seq n + -(s1.seq n * s6.seq n)) +
      s3.seq n * (s1.seq n * s5.seq n + -(s2.seq n * s4.seq n))) - 0 = 0 := by grind
  rw [h0]; unfold ratAbs; grind

theorem dot3_cross3_right (a b : Vec3) : dot3 b (cross3 a b) = 0 := by
  unfold dot3 cross3
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  refine Quotient.inductionOn₃ ax ay az fun s1 s2 s3 =>
    Quotient.inductionOn₃ bx by_ bz fun s4 s5 s6 =>
    Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
  dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
  have h0 : (s4.seq n * (s2.seq n * s6.seq n + -(s3.seq n * s5.seq n)) +
      s5.seq n * (s3.seq n * s4.seq n + -(s1.seq n * s6.seq n)) +
      s6.seq n * (s1.seq n * s5.seq n + -(s2.seq n * s4.seq n))) - 0 = 0 := by grind
  rw [h0]; unfold ratAbs; grind

structure Line3 where
  base : Vec3
  dir : Vec3

def Line3.contains (L : Line3) (p : Vec3) : Prop :=
  ∃ t : Real, p = L.base.add (L.dir.smul t)

inductive TubePath3 (Ls : List Line3) : Vec3 → Vec3 → Type where
  | nil (p : Vec3) : TubePath3 Ls p p
  | offTube {a b c : Vec3} : TubePath3 Ls b c → TubePath3 Ls a c
  | onTube {a b c : Vec3} (L : Line3) (hL : L ∈ Ls) (ha : L.contains a) (hb : L.contains b) :
      TubePath3 Ls b c → TubePath3 Ls a c

def TubePath3.length {Ls : List Line3} {a b : Vec3} : TubePath3 Ls a b → Real
  | .nil _ => 0
  | @TubePath3.offTube _ x y _ rest => dist3 x y + rest.length
  | .onTube _ _ _ _ rest => rest.length

def TubePath3.strictInBall {Ls : List Line3} {a b : Vec3} : TubePath3 Ls a b → Prop
  | .nil p => inUnitBall3 p
  | @TubePath3.offTube _ x _ _ rest => inUnitBall3 x ∧ rest.strictInBall
  | @TubePath3.onTube _ x _ _ _ _ _ _ rest => inUnitBall3 x ∧ rest.strictInBall

def TubePath3.append {Ls : List Line3} {a b c : Vec3} :
    TubePath3 Ls a b → TubePath3 Ls b c → TubePath3 Ls a c
  | .nil _, Q => Q
  | .offTube rest, Q => .offTube (rest.append Q)
  | .onTube L hL ha hb rest, Q => .onTube L hL ha hb (rest.append Q)

theorem TubePath3.append_length {Ls : List Line3} {a b c : Vec3}
    (P : TubePath3 Ls a b) (Q : TubePath3 Ls b c) :
    (P.append Q).length = P.length + Q.length := by
  induction P with
  | nil _ => simp [TubePath3.append, TubePath3.length, Real.zero_add]
  | @offTube x y _ _ ih => simp [TubePath3.append, TubePath3.length, ih, Real.add_assoc]
  | onTube _ _ _ _ _ ih => simp [TubePath3.append, TubePath3.length, ih]

theorem TubePath3.append_strictInBall {Ls : List Line3} {a b c : Vec3}
    (P : TubePath3 Ls a b) (Q : TubePath3 Ls b c)
    (hP : P.strictInBall) (hQ : Q.strictInBall) :
    (P.append Q).strictInBall := by
  induction P with
  | nil _ => exact hQ
  | offTube _ ih => exact ⟨hP.1, ih Q hP.2 hQ⟩
  | onTube _ _ _ _ _ ih => exact ⟨hP.1, ih Q hP.2 hQ⟩

def TubePath3.reverse {Ls : List Line3} {a b : Vec3} :
    TubePath3 Ls a b → TubePath3 Ls b a
  | .nil p => .nil p
  | @TubePath3.offTube _ x _ _ rest => rest.reverse.append (.offTube (.nil x))
  | @TubePath3.onTube _ x _ _ L hL hx hy rest => rest.reverse.append (.onTube L hL hy hx (.nil x))

theorem TubePath3.reverse_length {Ls : List Line3} {a b : Vec3}
    (P : TubePath3 Ls a b) : P.reverse.length = P.length := by
  induction P with
  | nil _ => rfl
  | @offTube x y _ _ ih =>
    simp only [TubePath3.reverse, TubePath3.append_length, TubePath3.length, ih, Real.add_zero]
    rw [dist3_comm y x, Real.add_comm]
  | onTube _ _ _ _ _ ih =>
    simp only [TubePath3.reverse, TubePath3.append_length, TubePath3.length, ih, Real.add_zero]

theorem TubePath3.reverse_strictInBall {Ls : List Line3} {a b : Vec3}
    (P : TubePath3 Ls a b) (hP : P.strictInBall) : P.reverse.strictInBall := by
  induction P with
  | nil _ => exact hP
  | @offTube x y _ rest ih =>
    have hlast : inUnitBall3 y := by
      cases rest with
      | nil _ => exact hP.2
      | offTube _ => exact hP.2.1
      | onTube _ _ _ _ _ => exact hP.2.1
    exact TubePath3.append_strictInBall _ _ (ih hP.2) ⟨hlast, hP.1⟩
  | @onTube x y _ L hL hx hy rest ih =>
    have hlast : inUnitBall3 y := by
      cases rest with
      | nil _ => exact hP.2
      | offTube _ => exact hP.2.1
      | onTube _ _ _ _ _ => exact hP.2.1
    exact TubePath3.append_strictInBall _ _ (ih hP.2) ⟨hlast, hP.1⟩

/-- If unit vector `u` is orthogonal to every tube's direction, then every tube path
from `p` to `q` has length `≥ dot3 (p - q) u`. -/
theorem TubePath3.proj_le_length {Ls : List Line3} {p q u : Vec3}
    (hu : onUnitSphere3 u) (horth : ∀ L, L ∈ Ls → dot3 L.dir u = 0)
    (P : TubePath3 Ls p q) : dot3 (p.sub q) u ≤ P.length := by
  induction P with
  | nil x =>
    unfold dot3 Vec3.sub TubePath3.length
    simp only [Real.sub_self, Real.zero_mul, Real.add_zero]
    exact Real.le_refl 0
  | @offTube a b c rest ih =>
    have hstep : dot3 (a.sub b) u ≤ dist3 a b := by
      apply Real.le_sqrt_of_sq_le (normSq3_nonneg _)
      have hcs := cauchy_schwarz_3d (a.sub b) u
      rw [hu, Real.mul_one] at hcs
      exact hcs
    have hsplit : dot3 (a.sub c) u = dot3 (a.sub b) u + dot3 (b.sub c) u := by
      unfold dot3 Vec3.sub
      rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
      rcases c with ⟨cx, cy, cz⟩; rcases u with ⟨ux, uy, uz⟩
      refine Quotient.inductionOn₃ ax ay az fun s1 s2 s3 =>
        Quotient.inductionOn₃ bx by_ bz fun s4 s5 s6 =>
        Quotient.inductionOn₃ cx cy cz fun s7 s8 s9 =>
        Quotient.inductionOn₃ ux uy uz fun u1 u2 u3 =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((s1.seq n + -s7.seq n) * u1.seq n + (s2.seq n + -s8.seq n) * u2.seq n + (s3.seq n + -s9.seq n) * u3.seq n) -
        (((s1.seq n + -s4.seq n) * u1.seq n + (s2.seq n + -s5.seq n) * u2.seq n + (s3.seq n + -s6.seq n) * u3.seq n) +
         ((s4.seq n + -s7.seq n) * u1.seq n + (s5.seq n + -s8.seq n) * u2.seq n + (s6.seq n + -s9.seq n) * u3.seq n)) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hsplit]
    exact Real.add_le_add hstep ih
  | @onTube a b c L hL ha hb rest ih =>
    obtain ⟨ta, rfl⟩ := ha
    obtain ⟨tb, rfl⟩ := hb
    have h0_step : dot3 ((L.base.add (L.dir.smul ta)).sub (L.base.add (L.dir.smul tb))) u = 0 := by
      have hfac : dot3 ((L.base.add (L.dir.smul ta)).sub (L.base.add (L.dir.smul tb))) u =
          (ta - tb) * dot3 L.dir u := by
        unfold dot3 Vec3.sub Vec3.add Vec3.smul
        rcases L.base with ⟨px, py, pz⟩; rcases L.dir with ⟨dx, dy, dz⟩; rcases u with ⟨ux, uy, uz⟩
        refine Quotient.inductionOn₃ px py pz fun s1 s2 s3 =>
          Quotient.inductionOn₃ dx dy dz fun s4 s5 s6 =>
          Quotient.inductionOn₃ ux uy uz fun u1 u2 u3 =>
          Quotient.inductionOn₂ ta tb fun st1 st2 =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : (((s1.seq n + st1.seq n * s4.seq n) + -(s1.seq n + st2.seq n * s4.seq n)) * u1.seq n +
            ((s2.seq n + st1.seq n * s5.seq n) + -(s2.seq n + st2.seq n * s5.seq n)) * u2.seq n +
            ((s3.seq n + st1.seq n * s6.seq n) + -(s3.seq n + st2.seq n * s6.seq n)) * u3.seq n) -
          ((st1.seq n + -st2.seq n) * (s4.seq n * u1.seq n + s5.seq n * u2.seq n + s6.seq n * u3.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      rw [hfac, horth L hL, Real.mul_zero]
    have hsplit : dot3 ((L.base.add (L.dir.smul ta)).sub c) u =
        dot3 ((L.base.add (L.dir.smul ta)).sub (L.base.add (L.dir.smul tb))) u +
        dot3 ((L.base.add (L.dir.smul tb)).sub c) u := by
      unfold dot3 Vec3.sub
      rcases (L.base.add (L.dir.smul ta)) with ⟨ax, ay, az⟩
      rcases (L.base.add (L.dir.smul tb)) with ⟨bx, by_, bz⟩
      rcases c with ⟨cx, cy, cz⟩; rcases u with ⟨ux, uy, uz⟩
      refine Quotient.inductionOn₃ ax ay az fun s1 s2 s3 =>
        Quotient.inductionOn₃ bx by_ bz fun s4 s5 s6 =>
        Quotient.inductionOn₃ cx cy cz fun s7 s8 s9 =>
        Quotient.inductionOn₃ ux uy uz fun u1 u2 u3 =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((s1.seq n + -s7.seq n) * u1.seq n + (s2.seq n + -s8.seq n) * u2.seq n + (s3.seq n + -s9.seq n) * u3.seq n) -
        (((s1.seq n + -s4.seq n) * u1.seq n + (s2.seq n + -s5.seq n) * u2.seq n + (s3.seq n + -s6.seq n) * u3.seq n) +
         ((s4.seq n + -s7.seq n) * u1.seq n + (s5.seq n + -s8.seq n) * u2.seq n + (s6.seq n + -s9.seq n) * u3.seq n)) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hsplit, h0_step, Real.zero_add]
    exact ih

/-- Every pair of vectors `v1, v2` in ℝ³ admits a unit vector `u` orthogonal to both. -/
theorem exists_unit_orth_2 (v1 v2 : Vec3) :
    ∃ u : Vec3, onUnitSphere3 u ∧ dot3 v1 u = 0 ∧ dot3 v2 u = 0 := by
  -- Helper: normalize any vector w with 0 < normSq3 w
  have hnorm : ∀ w : Vec3, (0 : Real) < normSq3 w → dot3 v1 w = 0 → dot3 v2 w = 0 →
      ∃ u : Vec3, onUnitSphere3 u ∧ dot3 v1 u = 0 ∧ dot3 v2 u = 0 := by
    intro w hw h1 h2
    let r := Real.sqrt (normSq3 w)
    have hr_pos : (0 : Real) < r := by
      refine ⟨Real.sqrt_nonneg _, fun heq => hw.2 ?_⟩
      have hsq : r * r = normSq3 w := Real.mul_self_sqrt hw.1
      rw [← heq, Real.mul_zero] at hsq
      exact hsq
    obtain ⟨inv, _, hinv⟩ := Real.exists_inv_of_pos hr_pos
    refine ⟨w.smul inv, ?_, ?_, ?_⟩
    · unfold onUnitSphere3 normSq3 Vec3.smul
      have hfac : (inv * w.x) * (inv * w.x) + (inv * w.y) * (inv * w.y) + (inv * w.z) * (inv * w.z) =
          (inv * inv) * normSq3 w := by
        unfold normSq3
        rcases w with ⟨wx, wy, wz⟩
        refine Quotient.inductionOn₃ wx wy wz fun s1 s2 s3 =>
          Quotient.inductionOn inv fun si =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : ((si.seq n * s1.seq n) * (si.seq n * s1.seq n) +
            (si.seq n * s2.seq n) * (si.seq n * s2.seq n) +
            (si.seq n * s3.seq n) * (si.seq n * s3.seq n)) -
          ((si.seq n * si.seq n) * (s1.seq n * s1.seq n + s2.seq n * s2.seq n + s3.seq n * s3.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      rw [hfac, ← Real.mul_self_sqrt hw.1]
      calc (inv * inv) * (r * r) = (inv * r) * (inv * r) := by
            rw [Real.mul_assoc, ← Real.mul_assoc inv r r, Real.mul_comm inv r,
                Real.mul_assoc r inv r, ← Real.mul_assoc, Real.mul_comm inv r]
        _ = 1 * 1 := by rw [hinv]
        _ = 1 := Real.mul_one 1
    · have hfac : dot3 v1 (w.smul inv) = inv * dot3 v1 w := by
        unfold dot3 Vec3.smul
        rcases v1 with ⟨a1, a2, a3⟩; rcases w with ⟨b1, b2, b3⟩
        refine Quotient.inductionOn₃ a1 a2 a3 fun s1 s2 s3 =>
          Quotient.inductionOn₃ b1 b2 b3 fun s4 s5 s6 =>
          Quotient.inductionOn inv fun si =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : (s1.seq n * (si.seq n * s4.seq n) + s2.seq n * (si.seq n * s5.seq n) + s3.seq n * (si.seq n * s6.seq n)) -
          (si.seq n * (s1.seq n * s4.seq n + s2.seq n * s5.seq n + s3.seq n * s6.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      rw [hfac, h1, Real.mul_zero]
    · have hfac : dot3 v2 (w.smul inv) = inv * dot3 v2 w := by
        unfold dot3 Vec3.smul
        rcases v2 with ⟨a1, a2, a3⟩; rcases w with ⟨b1, b2, b3⟩
        refine Quotient.inductionOn₃ a1 a2 a3 fun s1 s2 s3 =>
          Quotient.inductionOn₃ b1 b2 b3 fun s4 s5 s6 =>
          Quotient.inductionOn inv fun si =>
          Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
        dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
        have h0 : (s1.seq n * (si.seq n * s4.seq n) + s2.seq n * (si.seq n * s5.seq n) + s3.seq n * (si.seq n * s6.seq n)) -
          (si.seq n * (s1.seq n * s4.seq n + s2.seq n * s5.seq n + s3.seq n * s6.seq n)) = 0 := by grind
        rw [h0]; unfold ratAbs; grind
      rw [hfac, h2, Real.mul_zero]
  -- Helper: a real with x ≠ 0 has 0 < x * x
  have hsq_pos : ∀ x : Real, x ≠ 0 → (0 : Real) < x * x := by
    intro x hx
    refine ⟨Real.sq_nonneg x, fun heq => hx ?_⟩
    cases Real.le_total 0 x with
    | inl h =>
      exact Real.le_antisymm (Real.le_of_sq_le_sq (Real.le_refl 0) (by rw [← heq, Real.mul_zero]; exact Real.le_refl 0)) h
    | inr h =>
      have hn : 0 ≤ -x := by have := Real.neg_le_neg h; rw [Real.neg_zero] at this; exact this
      have h0 : -x = 0 := Real.le_antisymm
        (Real.le_of_sq_le_sq (Real.le_refl 0) (by rw [Real.neg_mul_neg, ← heq, Real.mul_zero]; exact Real.le_refl 0)) hn
      have := congrArg (- ·) h0; rw [Real.neg_neg, Real.neg_zero] at this; exact this
  -- Helper: if normSq3 c = 0 then c.x = 0 ∧ c.y = 0 ∧ c.z = 0
  have hnorm0 : ∀ c : Vec3, normSq3 c = 0 → c.x = 0 ∧ c.y = 0 ∧ c.z = 0 := by
    intro c hc
    have hx : c.x = 0 := by
      apply Classical.byContradiction; intro hne
      have hp := hsq_pos c.x hne
      have hle : c.x * c.x ≤ normSq3 c := by
        unfold normSq3
        have h1 := Real.add_le_add_left (Real.sq_nonneg c.y) (c.x * c.x)
        rw [Real.add_zero] at h1
        have h2 := Real.add_le_add_left (Real.sq_nonneg c.z) (c.x * c.x + c.y * c.y)
        rw [Real.add_zero] at h2
        exact Real.le_trans h1 h2
      rw [hc] at hle
      exact Real.not_le_of_lt hp hle
    have hy : c.y = 0 := by
      apply Classical.byContradiction; intro hne
      have hp := hsq_pos c.y hne
      have hle : c.y * c.y ≤ normSq3 c := by
        unfold normSq3
        have h1 := Real.add_le_add_right (Real.sq_nonneg c.x) (c.y * c.y)
        rw [Real.zero_add] at h1
        have h2 := Real.add_le_add_left (Real.sq_nonneg c.z) (c.x * c.x + c.y * c.y)
        rw [Real.add_zero] at h2
        exact Real.le_trans h1 h2
      rw [hc] at hle
      exact Real.not_le_of_lt hp hle
    have hz : c.z = 0 := by
      apply Classical.byContradiction; intro hne
      have hp := hsq_pos c.z hne
      have hle : c.z * c.z ≤ normSq3 c := by
        unfold normSq3
        have h1 := Real.add_le_add_right (Real.add_nonneg (Real.sq_nonneg c.x) (Real.sq_nonneg c.y)) (c.z * c.z)
        rw [Real.zero_add] at h1; exact h1
      rw [hc] at hle
      exact Real.not_le_of_lt hp hle
    exact ⟨hx, hy, hz⟩
  -- Case 1: cross3 v1 v2 has positive norm
  let c := cross3 v1 v2
  by_cases hc : normSq3 c = 0
  · -- cross3 v1 v2 = 0: v1 and v2 are collinear
    obtain ⟨hcx, hcy, hcz⟩ := hnorm0 c hc
    -- Check if v1 has nonzero x or y
    by_cases hv1x : v1.x ≠ 0
    · -- w = (-v1.y, v1.x, 0)
      let w : Vec3 := ⟨-v1.y, v1.x, 0⟩
      have hw : 0 < normSq3 w := by
        unfold normSq3 w
        have hp := hsq_pos v1.x hv1x
        rw [Real.mul_zero, Real.add_zero, Real.add_comm]
        exact Real.add_pos_of_pos_of_nonneg hp (Real.sq_nonneg (-v1.y))
      have h1 : dot3 v1 w = 0 := by
        unfold dot3 w
        rw [Real.mul_zero, Real.add_zero, Real.mul_neg, Real.mul_comm v1.y v1.x, Real.neg_add]
      have h2 : dot3 v2 w = 0 := by
        unfold dot3 w
        rw [Real.mul_zero, Real.add_zero]
        -- v2.x * (-v1.y) + v2.y * v1.x = v1.x * v2.y - v1.y * v2.x = c.z = 0
        have heq : v2.x * -v1.y + v2.y * v1.x = c.z := by
          unfold c cross3
          rw [Real.mul_neg, Real.mul_comm v2.x v1.y, Real.mul_comm v2.y v1.x, Real.add_comm, ← Real.sub_eq_add_neg]
        rw [heq, hcz]
      exact hnorm w hw h1 h2
    · have hv1x0 : v1.x = 0 := Classical.byContradiction hv1x
      by_cases hv1y : v1.y ≠ 0
      · let w : Vec3 := ⟨-v1.y, v1.x, 0⟩
        have hw : 0 < normSq3 w := by
          unfold normSq3 w
          have hp := hsq_pos (-v1.y) (fun h => hv1y (by have := congrArg (- ·) h; rw [Real.neg_neg, Real.neg_zero] at this; exact this))
          rw [Real.mul_zero, Real.add_zero]
          exact Real.add_pos_of_pos_of_nonneg hp (Real.sq_nonneg v1.x)
        have h1 : dot3 v1 w = 0 := by
          unfold dot3 w
          rw [Real.mul_zero, Real.add_zero, Real.mul_neg, Real.mul_comm v1.y v1.x, Real.neg_add]
        have h2 : dot3 v2 w = 0 := by
          unfold dot3 w
          rw [Real.mul_zero, Real.add_zero]
          have heq : v2.x * -v1.y + v2.y * v1.x = c.z := by
            unfold c cross3
            rw [Real.mul_neg, Real.mul_comm v2.x v1.y, Real.mul_comm v2.y v1.x, Real.add_comm, ← Real.sub_eq_add_neg]
          rw [heq, hcz]
        exact hnorm w hw h1 h2
      · have hv1y0 : v1.y = 0 := Classical.byContradiction hv1y
        -- Now v1 = (0, 0, v1.z). Pick w orthogonal to v2 in the xy-plane!
        by_cases hv2x : v2.x ≠ 0
        · let w : Vec3 := ⟨-v2.y, v2.x, 0⟩
          have hw : 0 < normSq3 w := by
            unfold normSq3 w
            have hp := hsq_pos v2.x hv2x
            rw [Real.mul_zero, Real.add_zero, Real.add_comm]
            exact Real.add_pos_of_pos_of_nonneg hp (Real.sq_nonneg (-v2.y))
          have h1 : dot3 v1 w = 0 := by
            unfold dot3 w; rw [hv1x0, hv1y0]; simp [Real.zero_mul, Real.mul_zero, Real.add_zero]
          have h2 : dot3 v2 w = 0 := by
            unfold dot3 w; rw [Real.mul_zero, Real.add_zero, Real.mul_neg, Real.mul_comm v2.y v2.x, Real.neg_add]
          exact hnorm w hw h1 h2
        · have hv2x0 : v2.x = 0 := Classical.byContradiction hv2x
          -- Both v1.x = 0 and v2.x = 0 -> u = (1, 0, 0) works directly!
          refine ⟨⟨1, 0, 0⟩, ?_, ?_, ?_⟩
          · unfold onUnitSphere3 normSq3; simp [Real.mul_one, Real.mul_zero, Real.add_zero]
          · unfold dot3; rw [hv1x0]; simp [Real.zero_mul, Real.mul_zero, Real.add_zero]
          · unfold dot3; rw [hv2x0]; simp [Real.zero_mul, Real.mul_zero, Real.add_zero]
  · exact hnorm c ⟨normSq3_nonneg c, fun e => hc e.symm⟩ (dot3_cross3_left v1 v2) (dot3_cross3_right v1 v2)

/-- **MAIN THEOREM 2 (Proof of O'Rourke's 3D `n = 2` Uselessness Observation)**:
For ANY two lines `L1, L2` in ℝ³, there exists an antipodal pair `u, -u` on the unit sphere
such that EVERY tube path from `u` to `-u` using `[L1, L2]` has length `≥ 2`. -/
theorem tubes_3d_n2_diameter_ge_2 (L1 L2 : Line3) :
    ∃ u : Vec3, onUnitSphere3 u ∧ onUnitSphere3 u.neg ∧
      ∀ P : TubePath3 [L1, L2] u u.neg, Real.ofRat 2 ≤ P.length := by
  obtain ⟨u, hu, h1, h2⟩ := exists_unit_orth_2 L1.dir L2.dir
  have hu_neg : onUnitSphere3 u.neg := by
    unfold onUnitSphere3 normSq3 Vec3.neg
    rw [Real.neg_mul_neg, Real.neg_mul_neg, Real.neg_mul_neg]
    exact hu
  refine ⟨u, hu, hu_neg, fun P => ?_⟩
  have horth : ∀ L, L ∈ [L1, L2] → dot3 L.dir u = 0 := by
    intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl
    · exact h1
    · exact h2
  have hproj := TubePath3.proj_le_length hu horth P
  have h2eq : dot3 (u.sub u.neg) u = Real.ofRat 2 := by
    have hre : dot3 (u.sub u.neg) u = Real.ofRat 2 * normSq3 u := by
      unfold dot3 normSq3 Vec3.sub Vec3.neg
      rcases u with ⟨ux, uy, uz⟩
      refine Quotient.inductionOn₃ ux uy uz fun s1 s2 s3 =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((s1.seq n + -(-s1.seq n)) * s1.seq n + (s2.seq n + -(-s2.seq n)) * s2.seq n +
          (s3.seq n + -(-s3.seq n)) * s3.seq n) -
        (2 * (s1.seq n * s1.seq n + s2.seq n * s2.seq n + s3.seq n * s3.seq n)) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hre, hu, Real.mul_one]
  rw [h2eq] at hproj
  exact hproj

def TubePath3.liftSingle {L : Line3} {a b : Vec3} :
    TubePath3 [L] a b → TubePath3 [L, L] a b
  | .nil p => .nil p
  | .offTube rest => .offTube rest.liftSingle
  | .onTube L' hL' ha hb rest =>
    .onTube L' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hL' ⊢; exact Or.inl hL') ha hb rest.liftSingle

theorem TubePath3.liftSingle_length {L : Line3} {a b : Vec3} (Q : TubePath3 [L] a b) :
    Q.liftSingle.length = Q.length := by
  induction Q with
  | nil _ => rfl
  | offTube _ ih => simp [TubePath3.liftSingle, TubePath3.length, ih]
  | onTube _ _ _ _ _ ih => simp [TubePath3.liftSingle, TubePath3.length, ih]

/-- **COROLLARY (Proof of O'Rourke's 3D `n = 1` Uselessness Observation)**:
For ANY single line `L` in ℝ³, there exists an antipodal pair `u, -u` on the unit sphere
such that EVERY tube path from `u` to `-u` using `[L]` has length `≥ 2`. -/
theorem tubes_3d_n1_diameter_ge_2 (L : Line3) :
    ∃ u : Vec3, onUnitSphere3 u ∧ onUnitSphere3 u.neg ∧
      ∀ P : TubePath3 [L] u u.neg, Real.ofRat 2 ≤ P.length := by
  obtain ⟨u, hu, hu_neg, hge⟩ := tubes_3d_n2_diameter_ge_2 L L
  refine ⟨u, hu, hu_neg, fun P => ?_⟩
  rw [← TubePath3.liftSingle_length P]
  exact hge P.liftSingle

/-- **MAIN THEOREM 3 (3D `n = 3` Coordinate Axes Upper Bound `2√(2/3)`)**:
With the three coordinate axes in ℝ³, EVERY pair of points in the closed unit ball
is connected by a strict inside-ball tube path of length at most `2 * √(2/3)`. -/
def axisX3 : Line3 := ⟨⟨0, 0, 0⟩, ⟨1, 0, 0⟩⟩
def axisY3 : Line3 := ⟨⟨0, 0, 0⟩, ⟨0, 1, 0⟩⟩
def axisZ3 : Line3 := ⟨⟨0, 0, 0⟩, ⟨0, 0, 1⟩⟩
def axes3Lines : List Line3 := [axisX3, axisY3, axisZ3]

theorem axes3_path_to_origin (p : Vec3) (hp : inUnitBall3 p) :
    ∃ P : TubePath3 axes3Lines p ⟨0, 0, 0⟩, P.strictInBall ∧ P.length ≤ Real.sqrt (Real.ofRat (2 / 3)) := by
  rcases p with ⟨x, y, z⟩
  have hX : axisX3 ∈ axes3Lines := by simp [axes3Lines]
  have hY : axisY3 ∈ axes3Lines := by simp [axes3Lines]
  have hZ : axisZ3 ∈ axes3Lines := by simp [axes3Lines]
  have horig : inUnitBall3 ⟨0, 0, 0⟩ := by
    unfold inUnitBall3 normSq3; simp only [Real.mul_zero, Real.add_zero]; exact Real.ofRat_le (by grind)
  -- At least one of (y^2+z^2), (x^2+z^2), (x^2+y^2) is ≤ 2/3, since their sum is 2(x^2+y^2+z^2) ≤ 2!
  have hsum_le : (y * y + z * z) + (x * x + z * z) + (x * x + y * y) ≤ Real.ofRat 2 := by
    have hre : (y * y + z * z) + (x * x + z * z) + (x * x + y * y) =
        Real.ofRat 2 * (x * x + y * y + z * z) := by
      refine Quotient.inductionOn₃ x y z fun s1 s2 s3 =>
        Quotient.sound fun ε hε => ⟨0, fun n _ => ?_⟩
      dsimp [CauchySeq.add, CauchySeq.mul, CauchySeq.neg, CauchySeq.const]
      have h0 : ((s2.seq n * s2.seq n + s3.seq n * s3.seq n) +
          (s1.seq n * s1.seq n + s3.seq n * s3.seq n) +
          (s1.seq n * s1.seq n + s2.seq n * s2.seq n)) -
        (2 * (s1.seq n * s1.seq n + s2.seq n * s2.seq n + s3.seq n * s3.seq n)) = 0 := by grind
      rw [h0]; unfold ratAbs; grind
    rw [hre]
    have hmul := Real.mul_le_mul_of_nonneg_left hp (Real.ofRat_le (by grind) : (0 : Real) ≤ Real.ofRat 2)
    rw [Real.mul_one] at hmul; exact hmul
  have hor : y * y + z * z ≤ Real.ofRat (2 / 3) ∨
      x * x + z * z ≤ Real.ofRat (2 / 3) ∨
      x * x + y * y ≤ Real.ofRat (2 / 3) := by
    apply Classical.byContradiction; intro h
    have h1 : Real.ofRat (2 / 3) < y * y + z * z := Real.lt_of_not_le (fun hle => h (Or.inl hle))
    have h2 : Real.ofRat (2 / 3) < x * x + z * z := Real.lt_of_not_le (fun hle => h (Or.inr (Or.inl hle)))
    have h3 : Real.ofRat (2 / 3) < x * x + y * y := Real.lt_of_not_le (fun hle => h (Or.inr (Or.inr hle)))
    have hsum_gt : Real.ofRat 2 < (y * y + z * z) + (x * x + z * z) + (x * x + y * y) := by
      have ha := Real.add_lt_add (Real.add_lt_add h1 h2) h3
      have hr : Real.ofRat (2 / 3) + Real.ofRat (2 / 3) + Real.ofRat (2 / 3) = Real.ofRat 2 := by
        rw [← Real.ofRat_add, ← Real.ofRat_add]; exact real_ofRat_eq (by grind)
      rw [hr] at ha; exact ha
    exact Real.not_le_of_lt hsum_gt hsum_le
  rcases hor with hyz | hxz | hxy
  · -- project to (x, 0, 0) ∈ axisX3 ∩ B^3
    have hq_ball : inUnitBall3 ⟨x, 0, 0⟩ := by
      unfold inUnitBall3 normSq3 at hp ⊢
      simp only [Real.mul_zero, Real.add_zero]
      have h1 := Real.add_le_add_left (Real.sq_nonneg y) (x * x); rw [Real.add_zero] at h1
      have h2 := Real.add_le_add_left (Real.sq_nonneg z) (x * x + y * y); rw [Real.add_zero] at h2
      exact Real.le_trans (Real.le_trans h1 h2) hp
    have hx_on : axisX3.contains ⟨x, 0, 0⟩ :=
      ⟨x, by unfold axisX3 Vec3.add Vec3.smul; simp only [Real.mul_one, Real.mul_zero, Real.zero_add]⟩
    have h0_on : axisX3.contains ⟨0, 0, 0⟩ :=
      ⟨0, by unfold axisX3 Vec3.add Vec3.smul; simp only [Real.zero_mul, Real.add_zero]⟩
    let P : TubePath3 axes3Lines ⟨x, y, z⟩ ⟨0, 0, 0⟩ :=
      .offTube (b := ⟨x, 0, 0⟩) (.onTube axisX3 hX hx_on h0_on (.nil ⟨0, 0, 0⟩))
    refine ⟨P, ⟨hp, hq_ball, horig⟩, ?_⟩
    simp only [P, TubePath3.length, Real.add_zero]
    apply Real.sqrt_le_sqrt (normSq3_nonneg _)
    unfold normSq3 Vec3.sub
    simp only [Real.sub_self, Real.mul_zero, Real.zero_add]
    have hy0 : y - 0 = y := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    have hz0 : z - 0 = z := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    rw [hy0, hz0]; exact hyz
  · -- project to (0, y, 0) ∈ axisY3 ∩ B^3
    have hq_ball : inUnitBall3 ⟨0, y, 0⟩ := by
      unfold inUnitBall3 normSq3 at hp ⊢
      simp only [Real.mul_zero, Real.zero_add, Real.add_zero]
      have h1 := Real.add_le_add_right (Real.sq_nonneg x) (y * y); rw [Real.zero_add] at h1
      have h2 := Real.add_le_add_left (Real.sq_nonneg z) (x * x + y * y); rw [Real.add_zero] at h2
      exact Real.le_trans (Real.le_trans h1 h2) hp
    have hy_on : axisY3.contains ⟨0, y, 0⟩ :=
      ⟨y, by unfold axisY3 Vec3.add Vec3.smul; simp only [Real.mul_one, Real.mul_zero, Real.zero_add]⟩
    have h0_on : axisY3.contains ⟨0, 0, 0⟩ :=
      ⟨0, by unfold axisY3 Vec3.add Vec3.smul; simp only [Real.zero_mul, Real.add_zero]⟩
    let P : TubePath3 axes3Lines ⟨x, y, z⟩ ⟨0, 0, 0⟩ :=
      .offTube (b := ⟨0, y, 0⟩) (.onTube axisY3 hY hy_on h0_on (.nil ⟨0, 0, 0⟩))
    refine ⟨P, ⟨hp, hq_ball, horig⟩, ?_⟩
    simp only [P, TubePath3.length, Real.add_zero]
    apply Real.sqrt_le_sqrt (normSq3_nonneg _)
    unfold normSq3 Vec3.sub
    simp only [Real.sub_self, Real.mul_zero, Real.add_zero]
    have hx0 : x - 0 = x := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    have hz0 : z - 0 = z := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    rw [hx0, hz0]; exact hxz
  · -- project to (0, 0, z) ∈ axisZ3 ∩ B^3
    have hq_ball : inUnitBall3 ⟨0, 0, z⟩ := by
      unfold inUnitBall3 normSq3 at hp ⊢
      simp only [Real.mul_zero, Real.zero_add]
      have h1 := Real.add_le_add_right (Real.add_nonneg (Real.sq_nonneg x) (Real.sq_nonneg y)) (z * z)
      rw [Real.zero_add] at h1
      exact Real.le_trans h1 hp
    have hz_on : axisZ3.contains ⟨0, 0, z⟩ :=
      ⟨z, by unfold axisZ3 Vec3.add Vec3.smul; simp only [Real.mul_one, Real.mul_zero, Real.zero_add]⟩
    have h0_on : axisZ3.contains ⟨0, 0, 0⟩ :=
      ⟨0, by unfold axisZ3 Vec3.add Vec3.smul; simp only [Real.zero_mul, Real.add_zero]⟩
    let P : TubePath3 axes3Lines ⟨x, y, z⟩ ⟨0, 0, 0⟩ :=
      .offTube (b := ⟨0, 0, z⟩) (.onTube axisZ3 hZ hz_on h0_on (.nil ⟨0, 0, 0⟩))
    refine ⟨P, ⟨hp, hq_ball, horig⟩, ?_⟩
    simp only [P, TubePath3.length, Real.add_zero]
    apply Real.sqrt_le_sqrt (normSq3_nonneg _)
    unfold normSq3 Vec3.sub
    simp only [Real.sub_self, Real.mul_zero, Real.add_zero]
    have hx0 : x - 0 = x := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    have hy0 : y - 0 = y := by rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
    rw [hx0, hy0]; exact hxy

theorem tubes_3d_axes_diameter_le (p q : Vec3) (hp : inUnitBall3 p) (hq : inUnitBall3 q) :
    ∃ P : TubePath3 axes3Lines p q, P.strictInBall ∧
      P.length ≤ Real.sqrt (Real.ofRat (2 / 3)) + Real.sqrt (Real.ofRat (2 / 3)) := by
  obtain ⟨Pp, hPps, hPpl⟩ := axes3_path_to_origin p hp
  obtain ⟨Pq, hPqs, hPql⟩ := axes3_path_to_origin q hq
  refine ⟨Pp.append Pq.reverse,
    TubePath3.append_strictInBall Pp Pq.reverse hPps (TubePath3.reverse_strictInBall Pq hPqs), ?_⟩
  rw [TubePath3.append_length, TubePath3.reverse_length]
  exact Real.add_le_add hPpl hPql

end TubesInSpace

/-! ## Axiom Audits for All Main Theorems -/
#print axioms TubesInSpace.disproof_orourke_2d_strict_n4
#print axioms TubesInSpace.disproof_orourke_2d_unrestricted_n2
#print axioms TubesInSpace.tubes_3d_n2_diameter_ge_2
#print axioms TubesInSpace.tubes_3d_n1_diameter_ge_2
#print axioms TubesInSpace.tubes_3d_axes_diameter_le


