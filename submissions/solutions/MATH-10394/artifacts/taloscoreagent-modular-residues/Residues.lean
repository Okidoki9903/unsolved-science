import Mathlib

/-!
A four-modulus reduction of the Erdős–Straus conjecture (MATH-10394).
The Type II identity follows equations (2.15), (2.18) and (2.20) of Elsholtz and Tao.
The last theorem counts the covered parameters in every progression modulo 840.
-/

namespace ErdosStraus

def Egyptian (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

theorem egyptian_of_parameters {n m a c d : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hm : m + 1 = 4 * a * c * d) (h : m ∣ c * n + a) : Egyptian n := by
  obtain ⟨b, hb⟩ := h
  have hbpos : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at hb
    omega
  have hbalance : 4 * a * b * c * d = c * n + a + b := by
    calc
      4 * a * b * c * d = (4 * a * c * d) * b := by ring
      _ = (m + 1) * b := by rw [hm]
      _ = c * n + a + b := by rw [add_mul, one_mul, ← hb]
  have hQ : 4 * (a : ℚ) * b * c * d = c * n + a + b := by
    exact_mod_cast hbalance
  have an : (a : ℚ) ≠ 0 := by positivity
  have bn : (b : ℚ) ≠ 0 := by positivity
  have cn : (c : ℚ) ≠ 0 := by positivity
  have dn : (d : ℚ) ≠ 0 := by positivity
  have nn : (n : ℚ) ≠ 0 := by positivity
  refine ⟨a*b*d, b*c*n*d, a*c*n*d, by positivity, by positivity, by positivity, ?_⟩
  push_cast
  field_simp
  linear_combination hQ

def factorTriples (t : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range t).flatMap fun i =>
    let a := i + 1
    ((List.range (t / a)).filterMap fun j =>
      let c := j + 1
      let d := t / (a*c)
      if a*c*d = t then some (a,c,d) else none)

def goodParameters (m r : ℕ) (v : ℕ × ℕ × ℕ) : Bool :=
  let (a,c,d) := v
  decide (0 < a ∧ 0 < c ∧ 0 < d ∧ m+1 = 4*a*c*d ∧ (c*r+a) % m = 0)

def covered (m : ℕ) : List ℕ :=
  (List.range m).filter fun r => (factorTriples ((m+1)/4)).any (goodParameters m r)

theorem factorTriples_complete {a c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) :
    (a,c,d) ∈ factorTriples (a*c*d) := by
  cases a with
  | zero => omega
  | succ i =>
    cases c with
    | zero => omega
    | succ j =>
      have hac := Nat.mul_pos ha hc
      have hai := Nat.le_mul_of_pos_right (i+1) (Nat.mul_pos hc hd)
      have hcj := Nat.le_mul_of_pos_right (j+1) hd
      apply List.mem_flatMap.mpr
      refine ⟨i, List.mem_range.mpr ?_, List.mem_filterMap.mpr ⟨j, ?_, ?_⟩⟩
      · rw [Nat.mul_assoc]
        omega
      · apply List.mem_range.mpr
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ ha]
        omega
      · simp [Nat.mul_div_cancel_left _ hac]

def hasParameters (m n : ℕ) : Prop :=
  ∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ m+1 = 4*a*c*d ∧ m ∣ c*n+a

theorem coverage_iff {n m : ℕ} (hmpos : 0 < m) :
    n % m ∈ covered m ↔ hasParameters m n := by
  constructor
  · intro hr
    obtain ⟨_, hv⟩ := List.mem_filter.mp hr
    obtain ⟨⟨a,c,d⟩, _, hv⟩ := List.any_eq_true.mp hv
    change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at hv
    obtain ⟨ha, hc, hd, hm, h⟩ := of_decide_eq_true hv
    refine ⟨a, c, d, ha, hc, hd, hm, Nat.dvd_of_mod_eq_zero ?_⟩
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using h
  · rintro ⟨a, c, d, ha, hc, hd, hm, h⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt _ hmpos), List.any_eq_true.mpr ?_⟩
    have ht : (m+1)/4 = a*c*d := Nat.div_eq_of_eq_mul_left (by decide) (by rw [hm]; ring)
    refine ⟨(a,c,d), ht ▸ factorTriples_complete ha hc hd, ?_⟩
    apply decide_eq_true
    refine ⟨ha,hc,hd,hm,?_⟩
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using Nat.mod_eq_zero_of_dvd h

theorem egyptian_of_covered {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hr : n % m ∈ covered m) : Egyptian n := by
  obtain ⟨a, c, d, ha, hc, hd, hm, h⟩ := (coverage_iff hm).mp hr
  exact egyptian_of_parameters hn ha hc hd hm h

theorem residues47 : covered 47 =
    [11, 15, 22, 23, 30, 31, 35, 39, 41, 43, 44, 45, 46] := by decide +kernel

theorem residues59 : covered 59 =
    [18, 23, 39, 44, 47, 54, 55, 56, 58] := by decide +kernel

theorem residues71 : covered 71 =
    [23, 31, 34, 35, 47, 53, 55, 59, 62, 63, 65, 67, 68, 69, 70] := by decide +kernel

theorem residues239 : covered 239 =
    [39, 47, 56, 59, 73, 78, 79, 95, 112, 117, 118, 119, 139, 141, 143, 156, 158, 159, 167, 175, 178, 179, 190, 191, 199, 203, 207, 209, 215, 219, 223, 224, 227, 229, 231, 233, 234, 235, 236, 237, 238] := by decide +kernel

theorem example2521 (k : ℕ) : Egyptian (39480*k + 2521) := by
  apply egyptian_of_covered (m := 47) (by omega) (by decide)
  rw [residues47, Nat.add_mod, Nat.mul_mod]
  norm_num

abbrev Period := 47 * (59 * (71 * 239))
abbrev Coordinates := ZMod 47 × ZMod 59 × ZMod 71 × ZMod 239

def coordinates : ZMod Period ≃+* Coordinates :=
  (ZMod.chineseRemainder (m := 47) (n := 59*(71*239)) (by decide)).trans
    ((RingEquiv.refl _).prodCongr
      ((ZMod.chineseRemainder (m := 59) (n := 71*239) (by decide)).trans
        ((RingEquiv.refl _).prodCongr
          (ZMod.chineseRemainder (m := 71) (n := 239) (by decide)))))

def misses (m : ℕ) (z : ZMod m) : Prop := z.val ∉ covered m

def missesAll (v : Coordinates) : Prop :=
  misses 47 v.1 ∧ misses 59 v.2.1 ∧ misses 71 v.2.2.1 ∧ misses 239 v.2.2.2

theorem misses_nat (n : ℕ) :
    missesAll (coordinates n) ↔
      n%47 ∉ covered 47 ∧ n%59 ∉ covered 59 ∧
      n%71 ∉ covered 71 ∧ n%239 ∉ covered 239 := by
  rw [map_natCast]
  simp [missesAll, misses, ZMod.val_natCast]

theorem residual_reduction :
    (∀ n : ℕ, 2 ≤ n → Egyptian n) ↔
      ∀ n : ℕ, 2 ≤ n → missesAll (coordinates n) → Egyptian n := by
  constructor
  · exact fun h n hn _ => h n hn
  · intro h n hn
    by_cases hm : missesAll (coordinates n)
    · exact h n hn hm
    rw [misses_nat] at hm
    by_contra he
    exact hm ⟨fun hr => he (egyptian_of_covered (by omega) (by decide : 0 < 47) hr),
      fun hr => he (egyptian_of_covered (by omega) (by decide : 0 < 59) hr),
      fun hr => he (egyptian_of_covered (by omega) (by decide : 0 < 71) hr),
      fun hr => he (egyptian_of_covered (by omega) (by decide : 0 < 239) hr)⟩

theorem missed_card :
    Nat.card {z : ZMod Period // missesAll (coordinates z)} = 18849600 := by
  have factor (m : ℕ) (f : ℕ) (R : List ℕ) (hr : covered m = R)
      [Fintype (ZMod m)] (h : Fintype.card {z : ZMod m // z.val ∉ R} = f) :
      Nat.card {z : ZMod m // misses m z} = f := by
    simpa only [misses, hr, Nat.card_eq_fintype_card] using h
  have c47 := factor 47 34 _ residues47 (by decide +kernel)
  have c59 := factor 59 50 _ residues59 (by decide +kernel)
  have c71 := factor 71 56 _ residues71 (by decide +kernel)
  have c239 := factor 239 198 _ residues239 (by decide +kernel)
  let e : {z : ZMod Period // missesAll (coordinates z)} ≃
      {z // misses 47 z} × {z // misses 59 z} × {z // misses 71 z} × {z // misses 239 z} :=
    (coordinates.toEquiv.subtypeEquivOfSubtype (p := missesAll)).trans
      (Equiv.subtypeProdEquivProd.trans ((Equiv.refl _).prodCongr
        (Equiv.subtypeProdEquivProd.trans ((Equiv.refl _).prodCongr Equiv.subtypeProdEquivProd))))
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod, c47, c59, c71, c239]

private theorem complement_card {α : Type} [Fintype α] (P : α → Prop) :
    Nat.card {x : α // ¬P x} = Nat.card α - Nat.card {x : α // P x} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

theorem covered_card :
    Nat.card {z : ZMod Period // ¬missesAll (coordinates z)} = 28205437 := by
  rw [complement_card, missed_card, Nat.card_eq_fintype_card, ZMod.card]
  decide

theorem some_survive : missesAll (coordinates 3361) := by
  apply (misses_nat 3361).2
  rw [residues47, residues59, residues71, residues239]
  decide

/-- Every progression modulo 840 encounters the same number of certified residues. -/
theorem progression_card (r : ZMod Period) :
    Nat.card {k : ZMod Period // ¬missesAll (coordinates (840*k+r))} = 28205437 := by
  let affine : Equiv.Perm (ZMod Period) :=
    (ZMod.unitOfCoprime 840 (by decide : Nat.Coprime 840 Period)).mulLeft.trans (Equiv.addRight r)
  have e := affine.subtypeEquivOfSubtype (p := fun z => ¬missesAll (coordinates z))
  exact (Nat.card_congr e).trans covered_card

end ErdosStraus
