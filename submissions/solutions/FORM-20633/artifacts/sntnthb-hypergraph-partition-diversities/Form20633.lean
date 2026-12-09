/-
  FORM-20633: Minimal Distortion Embeddings of Diversities in l_1
  (Bryant & Tupper, arXiv:1712.01960)

  Standalone, Init-only Lean 4 (v4.36.0) first-principles formalization of:
  1. Exact l_1 diversity definition, distortion, and universal cut-decomposition.
  2. Sharp Omega(k) lower bound for k-uniform hypergraph Steiner diversities
     via the affine plane F_p^2 (lines vs. parabolas), proving linear-in-k
     optimality of Theorem 3 (O(k log n)) in arXiv:1712.01960 up to log n.
  3. Exact constant-2 upper bound for all non-negative linear combinations of
     partition diversities (improving O(log^2 n) in Section 2.6 and O(log n)
     via Jozefiak-Shepherd 2023), together with the exact minimal l_1
     distortion 2(n-1)/n (even n) and 2n/(n+1) (odd n) of discrete diversities.
-/

namespace Form20633

/-! ## Section 1: Exact Rational Numbers `Q` -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def mkFrac (n : Int) (d : Nat) (hd : 0 < d) : Q := ⟨n, d, hd⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q :=
  ⟨if a.num < 0 then -a.num else a.num, a.den, a.den_pos⟩

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def max (a b : Q) : Q :=
  if a.num * (b.den : Int) ≤ b.num * (a.den : Int) then b else a

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.den : Int) := den_int_pos b
  have ha : (0 : Int) < (a.den : Int) := den_int_pos a
  have hc : (0 : Int) < (c.den : Int) := den_int_pos c
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hL : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have hR : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [hL, hR]
    exact Int.le_trans h1' (hmid ▸ h2')
  exact Int.le_of_mul_le_mul_right h3 hb

theorem le_of_eqv {a b : Q} (h : eqv a b) : le a b := Int.le_of_eq h

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c :=
  Int.le_antisymm (le_trans (le_of_eqv h1) (le_of_eqv h2))
    (le_trans (le_of_eqv (eqv_symm h2)) (le_of_eqv (eqv_symm h1)))

theorem le_max_left (a b : Q) : le a (max a b) := by
  unfold max le
  split
  · assumption
  · exact Int.le_refl _

theorem le_max_right (a b : Q) : le b (max a b) := by
  unfold max le
  split
  · exact Int.le_refl _
  · rename_i h
    omega

theorem max_le {a b c : Q} (ha : le a c) (hb : le b c) : le (max a b) c := by
  unfold max
  split
  · exact hb
  · exact ha

theorem abs_nonneg (a : Q) : le (ofNat 0) (abs a) := by
  simp only [le, ofNat, abs]
  split <;> omega

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_int_pos a)
  have hb : (0 : Int) ≤ (b.den : Int) := Int.le_of_lt (den_int_pos b)
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have hd : (0 : Int) ≤ (d.den : Int) := Int.le_of_lt (den_int_pos d)
  have h1' : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) ≤
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hc hd)
  have h2' : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) ≤
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg ha hb)
  have hsum := Int.add_le_add h1' h2'
  have hL : (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (d.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) +
      c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  have hR : (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) +
      d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul]; congr 1 <;> ac_rfl
  rw [hL, hR]
  exact hsum

theorem add_eqv_add {a b c d : Q} (h1 : eqv a b) (h2 : eqv c d) : eqv (add a c) (add b d) :=
  Int.le_antisymm (add_le_add (le_of_eqv h1) (le_of_eqv h2))
    (add_le_add (le_of_eqv (eqv_symm h1)) (le_of_eqv (eqv_symm h2)))

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hc : le (ofNat 0) c) (h : le a b) :
    le (mul c a) (mul c b) := by
  simp only [le, mul, ofNat, Int.natCast_mul] at *
  have hc0 : (0 : Int) ≤ c.num := by omega
  have hcd : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have h1 : a.num * (b.den : Int) * (c.num * (c.den : Int)) ≤
      b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hc0 hcd)
  have hL : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      a.num * (b.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  have hR : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      b.num * (a.den : Int) * (c.num * (c.den : Int)) := by ac_rfl
  rw [hL, hR]
  exact h1

theorem mul_comm_eqv (a b : Q) : eqv (mul a b) (mul b a) := by
  simp only [eqv, mul, Int.natCast_mul]; ac_rfl

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hc : le (ofNat 0) c) (h : le a b) :
    le (mul a c) (mul b c) :=
  le_trans (le_of_eqv (mul_comm_eqv a c))
    (le_trans (mul_le_mul_of_nonneg_left hc h) (le_of_eqv (mul_comm_eqv c b)))

theorem mul_eqv_mul_left {a b c : Q} (h : eqv a b) : eqv (mul c a) (mul c b) := by
  simp only [eqv, mul, Int.natCast_mul] at *
  have h1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have h2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [h1, h2, h]

theorem mul_assoc_eqv (a b c : Q) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  simp only [eqv, mul, Int.natCast_mul]; ac_rfl

theorem mul_add_eqv (a b c : Q) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  simp only [eqv, mul, add, Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem max_eqv_max {a b c d : Q} (h1 : eqv a c) (h2 : eqv b d) : eqv (max a b) (max c d) := by
  apply Int.le_antisymm
  · exact max_le (le_trans (le_of_eqv h1) (le_max_left c d))
      (le_trans (le_of_eqv h2) (le_max_right c d))
  · exact max_le (le_trans (le_of_eqv (eqv_symm h1)) (le_max_left a b))
      (le_trans (le_of_eqv (eqv_symm h2)) (le_max_right a b))

theorem mul_max_of_nonneg_eqv {c a b : Q} (hc : le (ofNat 0) c) :
    eqv (mul c (max a b)) (max (mul c a) (mul c b)) := by
  apply Int.le_antisymm
  · unfold max
    split
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact max_le (mul_le_mul_of_nonneg_left hc (le_max_left a b))
      (mul_le_mul_of_nonneg_left hc (le_max_right a b))

theorem le_of_lt {a b : Q} (h : lt a b) : le a b := Int.le_of_lt h

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : le (ofNat m) (ofNat n) := by
  simp only [le, ofNat]; omega

theorem ofNat_add_eqv (m n : Nat) : eqv (add (ofNat m) (ofNat n)) (ofNat (m + n)) := by
  simp only [eqv, add, ofNat]; omega

theorem ofNat_mul_eqv (m n : Nat) : eqv (mul (ofNat m) (ofNat n)) (ofNat (m * n)) := by
  simp only [eqv, mul, ofNat, Int.natCast_mul]; omega

end Q

/-! ## Section 2: Finite Subsets, Sums, Diversities, and l_1 Embeddings -/

def allFin (n : Nat) : List (Fin n) :=
  List.finRange n

theorem mem_allFin {n : Nat} (x : Fin n) : x ∈ allFin n :=
  List.mem_finRange x

def subsetCard {n : Nat} (A : Fin n → Bool) : Nat :=
  ((allFin n).filter A).length

def subsetUnion {n : Nat} (A B : Fin n → Bool) : Fin n → Bool :=
  fun x => A x || B x

def isCut {n : Nat} (S A : Fin n → Bool) : Bool :=
  (allFin n).any (fun x => A x && S x) && (allFin n).any (fun x => A x && !S x)

def isNonTrivialCut {n : Nat} (S : Fin n → Bool) : Bool :=
  (allFin n).any (fun x => S x) && (allFin n).any (fun x => !S x)

def IsDiversity {n : Nat} (δ : (Fin n → Bool) → Q) : Prop :=
  (∀ A, Q.le (Q.ofNat 0) (δ A)) ∧
  (∀ A, Q.eqv (δ A) (Q.ofNat 0) ↔ subsetCard A ≤ 1) ∧
  (∀ A B C, (∃ x, C x = true) →
    Q.le (δ (subsetUnion A B)) (Q.add (δ (subsetUnion A C)) (δ (subsetUnion B C))))

def listSumQ : List Q → Q
  | [] => Q.ofNat 0
  | x :: xs => Q.add x (listSumQ xs)

def listMaxQ : List Q → Q
  | [] => Q.ofNat 0
  | x :: xs => Q.max x (listMaxQ xs)

def coordSpread {n : Nat} (f : Fin n → Q) (A : Fin n → Bool) : Q :=
  let pts := (allFin n).filter A
  listMaxQ (pts.flatMap (fun a => pts.map (fun b => Q.abs (Q.sub (f a) (f b)))))

def l1Diversity {n d : Nat} (phi : Fin n → Fin d → Q) (A : Fin n → Bool) : Q :=
  listSumQ ((allFin d).map (fun i => coordSpread (fun x => phi x i) A))

def HasDistortion {n d : Nat} (δ : (Fin n → Bool) → Q)
    (phi : Fin n → Fin d → Q) (c1 c2 : Q) : Prop :=
  Q.lt (Q.ofNat 0) c1 ∧ Q.lt (Q.ofNat 0) c2 ∧
  ∀ A : Fin n → Bool,
    Q.le (δ A) (Q.mul c1 (l1Diversity phi A)) ∧
    Q.le (l1Diversity phi A) (Q.mul c2 (δ A))

/-! ## Section 3: Universal Cut-Decomposition of l_1 Diversities -/

inductive Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Forall2 R [] []
  | cons {a b l1 l2} : R a b → Forall2 R l1 l2 → Forall2 R (a :: l1) (b :: l2)

def listProdNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProdNat xs

theorem listProdNat_pos : ∀ (l : List Nat), (∀ x ∈ l, 0 < x) → 0 < listProdNat l
  | [], _ => Nat.zero_lt_one
  | x :: xs, h =>
    Nat.mul_pos (h x (List.Mem.head _)) (listProdNat_pos xs (fun y hy => h y (List.Mem.tail _ hy)))

theorem dvd_listProdNat : ∀ (l : List Nat) (x : Nat), x ∈ l → x ∣ listProdNat l
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases h with
    | head => exact Nat.dvd_mul_right y (listProdNat ys)
    | tail _ h' => exact Nat.dvd_mul_left_of_dvd (dvd_listProdNat ys x h') y

def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.max x (listMaxNat xs)

theorem le_listMaxNat : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ listMaxNat l
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases h with
    | head => exact Nat.le_max_left y (listMaxNat ys)
    | tail _ h' => exact Nat.le_trans (le_listMaxNat h') (Nat.le_max_right y _)

theorem listMaxNat_le : ∀ {l : List Nat} {b : Nat}, (∀ x ∈ l, x ≤ b) → listMaxNat l ≤ b
  | [], _, _ => Nat.zero_le _
  | y :: _, _, h =>
    Nat.max_le.mpr ⟨h y (List.Mem.head _), listMaxNat_le (fun z hz => h z (List.Mem.tail _ hz))⟩

def intCoordSpread {n : Nat} (g : Fin n → Int) (A : Fin n → Bool) : Nat :=
  let pts := (allFin n).filter A
  listMaxNat (pts.flatMap (fun a => pts.map (fun b => Int.natAbs (g a - g b))))

def scaleInt (D : Nat) (q : Q) : Int :=
  q.num * ((D / q.den : Nat) : Int)

theorem mul_ofNat_scaleInt {D : Nat} (q : Q) (hdvd : q.den ∣ D) :
    Q.eqv (Q.mul (Q.ofNat D) q) (Q.ofInt (scaleInt D q)) := by
  simp only [Q.eqv, Q.mul, Q.ofNat, Q.ofInt, scaleInt, Nat.one_mul, Int.natCast_one, Int.mul_one]
  have hmul : q.den * (D / q.den) = D := Nat.mul_div_cancel' hdvd
  have hmulI : (q.den : Int) * ((D / q.den : Nat) : Int) = (D : Int) := by
    rw [← Int.natCast_mul, hmul]
  calc (D : Int) * q.num = ((q.den : Int) * ((D / q.den : Nat) : Int)) * q.num := by rw [hmulI]
    _ = q.num * ((D / q.den : Nat) : Int) * (q.den : Int) := by ac_rfl

theorem mul_ofNat_abs_sub_scaleInt {D : Nat} (hD : 0 < D) (a b : Q)
    (ha : a.den ∣ D) (hb : b.den ∣ D) :
    Q.eqv (Q.mul (Q.ofNat D) (Q.abs (Q.sub a b)))
      (Q.ofNat (Int.natAbs (scaleInt D a - scaleInt D b))) := by
  have h1 : (D : Int) * a.num = scaleInt D a * (a.den : Int) := by
    have := mul_ofNat_scaleInt a ha
    simp only [Q.eqv, Q.mul, Q.ofNat, Q.ofInt, Nat.one_mul, Int.natCast_one, Int.mul_one] at this
    exact this
  have h2 : (D : Int) * b.num = scaleInt D b * (b.den : Int) := by
    have := mul_ofNat_scaleInt b hb
    simp only [Q.eqv, Q.mul, Q.ofNat, Q.ofInt, Nat.one_mul, Int.natCast_one, Int.mul_one] at this
    exact this
  simp only [Q.eqv, Q.mul, Q.ofNat, Q.abs, Q.sub, Q.add, Q.neg, Nat.one_mul, Int.natCast_one,
    Int.mul_one, Int.natCast_mul]
  have hdiff : (D : Int) * (a.num * (b.den : Int) + -b.num * (a.den : Int)) =
      (scaleInt D a - scaleInt D b) * ((a.den : Int) * (b.den : Int)) := by
    have h1' : (D : Int) * a.num * (b.den : Int) = scaleInt D a * (a.den : Int) * (b.den : Int) := by
      rw [h1]
    have h2' : (D : Int) * b.num * (a.den : Int) = scaleInt D b * (b.den : Int) * (a.den : Int) := by
      rw [h2]
    have h3 : (D : Int) * (a.num * (b.den : Int) + -b.num * (a.den : Int)) =
        (D : Int) * a.num * (b.den : Int) - (D : Int) * b.num * (a.den : Int) := by
      rw [Int.mul_add, Int.neg_mul, Int.mul_neg, Int.sub_eq_add_neg]; congr 1
      · ac_rfl
      · congr 1; ac_rfl
    rw [h3, h1', h2', Int.sub_mul]
    congr 1 <;> ac_rfl
  have hpos : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Q.den_int_pos a) (Q.den_int_pos b)
  have hDpos : (0 : Int) < (D : Int) := Int.ofNat_lt.mpr hD
  by_cases hneg : a.num * (b.den : Int) + -b.num * (a.den : Int) < 0
  · simp only [hneg, ↓reduceIte]
    have hlt : (scaleInt D a - scaleInt D b) * ((a.den : Int) * (b.den : Int)) < 0 := by
      rw [← hdiff]
      exact Int.mul_neg_of_pos_of_neg hDpos hneg
    have hneg2 : scaleInt D a - scaleInt D b < 0 := by
      by_cases h : scaleInt D a - scaleInt D b < 0
      · exact h
      · have h' : 0 ≤ scaleInt D a - scaleInt D b := by omega
        have := Int.mul_nonneg h' (Int.le_of_lt hpos)
        omega
    have habs : ((Int.natAbs (scaleInt D a - scaleInt D b) : Nat) : Int) =
        -(scaleInt D a - scaleInt D b) := by omega
    rw [habs, Int.mul_neg, hdiff, Int.neg_mul]
  · simp only [hneg, ↓reduceIte]
    have hge : 0 ≤ (scaleInt D a - scaleInt D b) * ((a.den : Int) * (b.den : Int)) := by
      rw [← hdiff]
      exact Int.mul_nonneg (Int.le_of_lt hDpos) (by omega)
    have hnn2 : 0 ≤ scaleInt D a - scaleInt D b := by
      by_cases h : 0 ≤ scaleInt D a - scaleInt D b
      · exact h
      · have h' : scaleInt D a - scaleInt D b < 0 := by omega
        have := Int.mul_neg_of_neg_of_pos h' hpos
        omega
    have habs : ((Int.natAbs (scaleInt D a - scaleInt D b) : Nat) : Int) =
        scaleInt D a - scaleInt D b := by omega
    rw [habs, hdiff]

theorem mul_listMaxQ_ofNat {D : Nat} : ∀ {l1 : List Q} {l2 : List Nat},
    Forall2 (fun q k => Q.eqv (Q.mul (Q.ofNat D) q) (Q.ofNat k)) l1 l2 →
    Q.eqv (Q.mul (Q.ofNat D) (listMaxQ l1)) (Q.ofNat (listMaxNat l2))
  | [], [], .nil => by simp only [Q.eqv, Q.mul, Q.ofNat, listMaxQ, listMaxNat]; omega
  | q :: qs, k :: ks, .cons hq hqs => by
    have ih := mul_listMaxQ_ofNat hqs
    have hD0 : Q.le (Q.ofNat 0) (Q.ofNat D) := Q.ofNat_le_ofNat (Nat.zero_le D)
    have h1 := Q.mul_max_of_nonneg_eqv hD0 (a := q) (b := listMaxQ qs)
    have h2 := Q.max_eqv_max hq ih
    have h3 : Q.eqv (Q.max (Q.ofNat k) (Q.ofNat (listMaxNat ks)))
        (Q.ofNat (Nat.max k (listMaxNat ks))) := by
      simp only [Q.max, Q.eqv, Q.ofNat, Int.natCast_one, Int.mul_one]
      by_cases h : (k : Int) ≤ (listMaxNat ks : Int)
      · simp only [h, ↓reduceIte]
        have hnat : k ≤ listMaxNat ks := by omega
        have hmax : Nat.max k (listMaxNat ks) = listMaxNat ks := Nat.max_eq_right hnat
        rw [hmax]; omega
      · simp only [h, ↓reduceIte]
        have hnat : listMaxNat ks ≤ k := by omega
        have hmax : Nat.max k (listMaxNat ks) = k := Nat.max_eq_left hnat
        rw [hmax]; omega
    exact Q.eqv_trans h1 (Q.eqv_trans h2 h3)

theorem mul_listSumQ_ofNat {D : Nat} : ∀ {l1 : List Q} {l2 : List Nat},
    Forall2 (fun q k => Q.eqv (Q.mul (Q.ofNat D) q) (Q.ofNat k)) l1 l2 →
    Q.eqv (Q.mul (Q.ofNat D) (listSumQ l1)) (Q.ofNat l2.sum)
  | [], [], .nil => by simp only [Q.eqv, Q.mul, Q.ofNat, listSumQ, List.sum_nil]; omega
  | q :: qs, k :: ks, .cons hq hqs => by
    have ih := mul_listSumQ_ofNat hqs
    have h1 := Q.mul_add_eqv (Q.ofNat D) q (listSumQ qs)
    have h2 := Q.add_eqv_add hq ih
    have h3 := Q.ofNat_add_eqv k ks.sum
    exact Q.eqv_trans h1 (Q.eqv_trans h2 h3)

theorem forall2_map {α β γ : Type} (R : β → γ → Prop) (f : α → β) (g : α → γ) :
    ∀ (l : List α), (∀ a ∈ l, R (f a) (g a)) → Forall2 R (l.map f) (l.map g)
  | [], _ => .nil
  | a :: as, h =>
    .cons (h a (List.Mem.head _)) (forall2_map R f g as (fun x hx => h x (List.Mem.tail _ hx)))

theorem forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : Forall2 R l1 r1) (h2 : Forall2 R l2 r2) :
    Forall2 R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

theorem forall2_flatMap {α β γ : Type} (R : β → γ → Prop)
    (f : α → List β) (g : α → List γ) :
    ∀ (l : List α), (∀ a ∈ l, Forall2 R (f a) (g a)) →
    Forall2 R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | a :: as, h =>
    forall2_append (h a (List.Mem.head _))
      (forall2_flatMap R f g as (fun x hx => h x (List.Mem.tail _ hx)))

theorem mul_coordSpread_eqv {n D : Nat} (hD : 0 < D) (f : Fin n → Q) (A : Fin n → Bool)
    (hdvd : ∀ x : Fin n, (f x).den ∣ D) :
    Q.eqv (Q.mul (Q.ofNat D) (coordSpread f A))
      (Q.ofNat (intCoordSpread (fun x => scaleInt D (f x)) A)) := by
  unfold coordSpread intCoordSpread
  apply mul_listMaxQ_ofNat
  apply forall2_flatMap
  intro a _
  apply forall2_map
  intro b _
  exact mul_ofNat_abs_sub_scaleInt hD (f a) (f b) (hdvd a) (hdvd b)

/-! Threshold cuts for an integer function `g : Fin n → Int` -/

def intBound {n : Nat} (g : Fin n → Int) : Nat :=
  ((allFin n).map (fun x => Int.natAbs (g x))).sum

theorem le_listSum_of_mem : ∀ {l : List Nat} {x : Nat}, x ∈ l → x ≤ l.sum
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    cases h with
    | head => exact Nat.le_add_right y ys.sum
    | tail _ h' => exact Nat.le_trans (le_listSum_of_mem h') (Nat.le_add_left ys.sum y)

theorem intBound_le {n : Nat} (g : Fin n → Int) (x : Fin n) :
    -((intBound g : Nat) : Int) ≤ g x ∧ g x ≤ (intBound g : Int) := by
  have hmem : Int.natAbs (g x) ∈ (allFin n).map (fun y => Int.natAbs (g y)) :=
    List.mem_map.mpr ⟨x, mem_allFin x, rfl⟩
  have hle : Int.natAbs (g x) ≤ intBound g := le_listSum_of_mem hmem
  omega

def thresholdCuts {n : Nat} (g : Fin n → Int) : List (Fin n → Bool) :=
  let B := intBound g
  (List.range (2 * B)).map (fun (k : Nat) => fun x => decide (g x ≤ (k : Int) - (B : Int)))

theorem count_range_interval (N a b : Nat) (hab : a ≤ b) (hbN : b ≤ N) :
    ((List.range N).filter (fun k => decide (a ≤ k) && decide (k < b))).length = b - a := by
  induction N generalizing b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0; rfl
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hlt : b ≤ N
    · have hih := ih b hab hlt
      have hlast : ([N].filter (fun k => decide (a ≤ k) && decide (k < b))).length = 0 := by
        simp only [List.filter_cons, List.filter_nil]
        have : (decide (a ≤ N) && decide (N < b)) = false := by
          cases h1 : decide (a ≤ N) <;> cases h2 : decide (N < b) <;> simp_all <;> omega
        rw [this]; rfl
      rw [hih, hlast, Nat.add_zero]
    · have hbEq : b = N + 1 := by omega
      subst hbEq
      by_cases haN : a ≤ N
      · have hih := ih N haN (Nat.le_refl N)
        have hfilt : (List.range N).filter (fun k => decide (a ≤ k) && decide (k < N + 1)) =
            (List.range N).filter (fun k => decide (a ≤ k) && decide (k < N)) := by
          apply List.filter_congr
          intro k hk
          have hkN : k < N := List.mem_range.mp hk
          have h1 : decide (k < N + 1) = true := decide_eq_true (by omega)
          have h2 : decide (k < N) = true := decide_eq_true hkN
          rw [h1, h2]
        have hlast : ([N].filter (fun k => decide (a ≤ k) && decide (k < N + 1))).length = 1 := by
          simp only [List.filter_cons, List.filter_nil]
          have : (decide (a ≤ N) && decide (N < N + 1)) = true := by
            rw [decide_eq_true haN, decide_eq_true (Nat.lt_succ_self N)]; rfl
          rw [this]; rfl
        rw [hfilt, hih, hlast]
        omega
      · have haEq : a = N + 1 := by omega
        subst haEq
        have h1 : ((List.range N).filter (fun k => decide (N + 1 ≤ k) && decide (k < N + 1))).length = 0 := by
          apply List.length_eq_zero_iff.mpr
          apply List.filter_eq_nil_iff.mpr
          intro k hk
          have hkN : k < N := List.mem_range.mp hk
          have : decide (N + 1 ≤ k) = false := decide_eq_false (by omega)
          simp [this]
        have h2 : ([N].filter (fun k => decide (N + 1 ≤ k) && decide (k < N + 1))).length = 0 := by
          simp only [List.filter_cons, List.filter_nil]
          have : decide (N + 1 ≤ N) = false := decide_eq_false (by omega)
          simp [this]
        rw [h1, h2]; omega

theorem exists_min_max_int {α : Type} (g : α → Int) : ∀ (l : List α), l ≠ [] →
    ∃ xMin ∈ l, ∃ xMax ∈ l, ∀ x ∈ l, g xMin ≤ g x ∧ g x ≤ g xMax
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.Mem.head _, a, List.Mem.head _, fun x hx => by
      cases hx with
      | head => exact ⟨Int.le_refl _, Int.le_refl _⟩
      | tail _ h => nomatch h⟩
  | a :: b :: bs, _ => by
    obtain ⟨xMin, hxMin, xMax, hxMax, hbound⟩ := exists_min_max_int g (b :: bs) (List.cons_ne_nil b bs)
    refine ⟨if g a ≤ g xMin then a else xMin, ?_, if g xMax ≤ g a then a else xMax, ?_, ?_⟩
    · split
      · exact List.Mem.head _
      · exact List.Mem.tail _ hxMin
    · split
      · exact List.Mem.head _
      · exact List.Mem.tail _ hxMax
    · intro x hx
      cases hx with
      | head =>
        constructor <;> split <;> omega
      | tail _ hx' =>
        have ⟨h1, h2⟩ := hbound x hx'
        constructor <;> split <;> omega

theorem thresholdCuts_count {n : Nat} (g : Fin n → Int) (A : Fin n → Bool) :
    ((thresholdCuts g).filter (fun S => isCut S A)).length = intCoordSpread g A := by
  unfold thresholdCuts intCoordSpread
  dsimp only
  generalize hB : intBound g = B
  generalize hpts : (allFin n).filter A = pts
  by_cases hptsNil : pts = []
  · have hAfalse : ∀ x : Fin n, A x = false := by
      intro x
      by_cases hx : A x = true
      · have hmem : x ∈ pts := hpts ▸ List.mem_filter.mpr ⟨mem_allFin x, hx⟩
        rw [hptsNil] at hmem; nomatch hmem
      · cases hAx : A x <;> simp_all
    have hL : (((List.range (2 * B)).map (fun (k : Nat) x => decide (g x ≤ (k : Int) - (B : Int)))).filter
        (fun S => isCut S A)).length = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro S _
      unfold isCut
      have : (allFin n).any (fun x => A x && S x) = false := by
        apply List.any_eq_false.mpr
        intro x _; simp [hAfalse x]
      simp [this]
    rw [hL, hptsNil]; rfl
  · obtain ⟨xMin, hxMin, xMax, hxMax, hbound⟩ := exists_min_max_int g pts hptsNil
    have hxMinA : A xMin = true := (List.mem_filter.mp (hpts ▸ hxMin)).2
    have hxMaxA : A xMax = true := (List.mem_filter.mp (hpts ▸ hxMax)).2
    have hmin_le_max : g xMin ≤ g xMax := (hbound xMin hxMin).2
    have hspread : listMaxNat (pts.flatMap (fun a => pts.map (fun b => Int.natAbs (g a - g b)))) =
        Int.natAbs (g xMax - g xMin) := by
      apply Nat.le_antisymm
      · apply listMaxNat_le
        intro v hv
        obtain ⟨a, ha, hv'⟩ := List.mem_flatMap.mp hv
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv'
        have ha' := hbound a ha
        have hb' := hbound b hb
        omega
      · apply le_listMaxNat
        apply List.mem_flatMap.mpr
        exact ⟨xMax, hxMax, List.mem_map.mpr ⟨xMin, hxMin, rfl⟩⟩
    rw [hspread]
    have hMinB := hB ▸ intBound_le g xMin
    have hMaxB := hB ▸ intBound_le g xMax
    let a := Int.toNat (g xMin + (B : Int))
    let b := Int.toNat (g xMax + (B : Int))
    have hab : a ≤ b := by omega
    have hb2B : b ≤ 2 * B := by omega
    have hba : b - a = Int.natAbs (g xMax - g xMin) := by omega
    rw [← hba, ← count_range_interval (2 * B) a b hab hb2B]
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro k _
    show isCut (fun x => decide (g x ≤ (k : Int) - (B : Int))) A = (decide (a ≤ k) && decide (k < b))
    unfold isCut
    have h1 : (allFin n).any (fun x => A x && decide (g x ≤ (k : Int) - (B : Int))) = decide (a ≤ k) := by
      by_cases hk : a ≤ k
      · rw [decide_eq_true hk]
        apply List.any_eq_true.mpr
        refine ⟨xMin, mem_allFin xMin, ?_⟩
        rw [hxMinA, Bool.true_and, decide_eq_true (by omega)]
      · rw [decide_eq_false hk]
        apply List.any_eq_false.mpr
        intro x _
        by_cases hx : A x = true
        · have hxpts : x ∈ pts := hpts ▸ List.mem_filter.mpr ⟨mem_allFin x, hx⟩
          have hgx := (hbound x hxpts).1
          rw [hx, Bool.true_and, decide_eq_false (by omega)]
          simp
        · cases hAx : A x <;> simp_all
    have h2 : (allFin n).any (fun x => A x && !decide (g x ≤ (k : Int) - (B : Int))) = decide (k < b) := by
      by_cases hk : k < b
      · rw [decide_eq_true hk]
        apply List.any_eq_true.mpr
        refine ⟨xMax, mem_allFin xMax, ?_⟩
        rw [hxMaxA, Bool.true_and]
        have : decide (g xMax ≤ (k : Int) - (B : Int)) = false := decide_eq_false (by omega)
        rw [this]; rfl
      · rw [decide_eq_false hk]
        apply List.any_eq_false.mpr
        intro x _
        by_cases hx : A x = true
        · have hxpts : x ∈ pts := hpts ▸ List.mem_filter.mpr ⟨mem_allFin x, hx⟩
          have hgx := (hbound x hxpts).2
          rw [hx, Bool.true_and]
          have : decide (g x ≤ (k : Int) - (B : Int)) = true := decide_eq_true (by omega)
          rw [this]; simp
        · cases hAx : A x <;> simp_all
    rw [h1, h2]

theorem length_filter_flatMap {α β : Type} (p : β → Bool) (f : α → List β) :
    ∀ (l : List α), ((l.flatMap f).filter p).length = (l.map (fun a => ((f a).filter p).length)).sum
  | [] => rfl
  | a :: as => by
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons]
    rw [length_filter_flatMap p f as]

theorem l1Diversity_as_cut_sum {n d : Nat} (phi : Fin n → Fin d → Q) :
    ∃ (D : Nat) (cuts : List (Fin n → Bool)),
      0 < D ∧
      (∀ A : Fin n → Bool,
        Q.eqv (Q.mul (Q.ofNat D) (l1Diversity phi A))
          (Q.ofNat ((cuts.filter (fun S => isCut S A)).length))) := by
  let dens := (allFin n).flatMap (fun x => (allFin d).map (fun i => (phi x i).den))
  let D := listProdNat dens
  have hDpos : 0 < D := by
    apply listProdNat_pos
    intro v hv
    obtain ⟨x, _, hv'⟩ := List.mem_flatMap.mp hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv'
    exact (phi x i).den_pos
  have hdvd : ∀ (x : Fin n) (i : Fin d), (phi x i).den ∣ D := by
    intro x i
    apply dvd_listProdNat
    apply List.mem_flatMap.mpr
    exact ⟨x, mem_allFin x, List.mem_map.mpr ⟨i, mem_allFin i, rfl⟩⟩
  let cuts := (allFin d).flatMap (fun i => thresholdCuts (fun x => scaleInt D (phi x i)))
  refine ⟨D, cuts, hDpos, fun A => ?_⟩
  have hlen : ((cuts.filter (fun S => isCut S A)).length) =
      ((allFin d).map (fun i => intCoordSpread (fun x => scaleInt D (phi x i)) A)).sum := by
    change (((allFin d).flatMap (fun i => thresholdCuts (fun x => scaleInt D (phi x i)))).filter
      (fun S => isCut S A)).length = _
    rw [length_filter_flatMap]
    congr 1
    apply List.map_congr_left
    intro i _
    exact thresholdCuts_count (fun x => scaleInt D (phi x i)) A
  rw [hlen]
  unfold l1Diversity
  apply mul_listSumQ_ofNat
  apply forall2_map
  intro i _
  exact mul_coordSpread_eqv hDpos (fun x => phi x i) A (fun x => hdvd x i)

end Form20633

/-! ## Section 4: Master Double-Counting Cut-Ratio Lower Bound -/

namespace Form20633

theorem sum_map_filter_swap {α β : Type} (R : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      (xs.map (fun a => (ys.filter (fun b => R a b)).length)).sum =
      (ys.map (fun b => (xs.filter (fun a => R a b)).length)).sum
  | [], ys => by
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons _ _ ih =>
      rw [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil, ← ih]; rfl
  | x :: xs, ys => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_filter_swap R xs ys]
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      rw [List.filter_cons, List.filter_cons]
      cases R x y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [↓reduceIte, List.length_cons]
        omega

theorem list_sum_map_le {α : Type} (f g : α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.Mem.head _))
      (list_sum_map_le f g as (fun x hx => h x (List.Mem.tail _ hx)))

theorem list_sum_map_mul_right {α : Type} (f : α → Nat) (c : Nat) :
    ∀ (l : List α), (l.map (fun a => f a * c)).sum = (l.map f).sum * c
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.sum_cons]
    rw [list_sum_map_mul_right f c as, Nat.add_mul]

theorem listSumQ_le_listSumQ : ∀ {l1 l2 : List Q},
    Forall2 Q.le l1 l2 → Q.le (listSumQ l1) (listSumQ l2)
  | [], [], .nil => Q.le_refl _
  | _ :: _, _ :: _, .cons h1 h2 => Q.add_le_add h1 (listSumQ_le_listSumQ h2)

theorem mul_listSumQ_eqv (c : Q) : ∀ (l : List Q),
    Q.eqv (Q.mul c (listSumQ l)) (listSumQ (l.map (Q.mul c)))
  | [] => by simp only [Q.eqv, Q.mul, Q.ofNat, listSumQ, List.map_nil]; omega
  | x :: xs => by
    simp only [listSumQ, List.map_cons]
    exact Q.eqv_trans (Q.mul_add_eqv c x (listSumQ xs))
      (Q.add_eqv_add (Q.eqv_refl _) (mul_listSumQ_eqv c xs))

theorem Q.mul_left_comm_eqv (a b c : Q) : Q.eqv (Q.mul a (Q.mul b c)) (Q.mul b (Q.mul a c)) := by
  simp only [Q.eqv, Q.mul, Int.natCast_mul]; ac_rfl

theorem Q.le_of_mul_ofNat_le {D : Nat} (hD : 0 < D) {a b : Q}
    (h : Q.le (Q.mul (Q.ofNat D) a) (Q.mul (Q.ofNat D) b)) : Q.le a b := by
  simp only [Q.le, Q.mul, Q.ofNat, Nat.one_mul] at h
  have hD' : (0 : Int) < (D : Int) := Int.ofNat_lt.mpr hD
  have h1 : a.num * (b.den : Int) * (D : Int) = (D : Int) * a.num * (b.den : Int) := by ac_rfl
  have h2 : b.num * (a.den : Int) * (D : Int) = (D : Int) * b.num * (a.den : Int) := by ac_rfl
  exact Int.le_of_mul_le_mul_right (h1.symm ▸ h2.symm ▸ h) hD'

theorem distortion_lb_of_cut_ratio {n d : Nat}
    (δ : (Fin n → Bool) → Q) (phi : Fin n → Fin d → Q) (c1 c2 : Q)
    (hdist : HasDistortion δ phi c1 c2)
    (Ylist Zlist : List (Fin n → Bool))
    (a b : Nat)
    (hcut : ∀ S : Fin n → Bool,
      ((Ylist.filter (fun A => isCut S A)).length) * a ≤
      ((Zlist.filter (fun A => isCut S A)).length) * b) :
    Q.le (Q.mul (Q.ofNat a) (listSumQ (Ylist.map δ)))
      (Q.mul (Q.mul c1 c2) (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δ)))) := by
  obtain ⟨hc1pos, hc2pos, hbound⟩ := hdist
  obtain ⟨D, cuts, hDpos, hcuts⟩ := l1Diversity_as_cut_sum phi
  have hD_le : (Ylist.map (fun A => (cuts.filter (fun S => isCut S A)).length)).sum * a ≤
      (Zlist.map (fun B => (cuts.filter (fun S => isCut S B)).length)).sum * b := by
    rw [← sum_map_filter_swap (fun S A => isCut S A) cuts Ylist,
        ← sum_map_filter_swap (fun S B => isCut S B) cuts Zlist,
        ← list_sum_map_mul_right _ a cuts,
        ← list_sum_map_mul_right _ b cuts]
    exact list_sum_map_le _ _ cuts (fun S _ => hcut S)
  have hY_eqv : Q.eqv (Q.mul (Q.ofNat D) (listSumQ (Ylist.map (l1Diversity phi))))
      (Q.ofNat (Ylist.map (fun A => (cuts.filter (fun S => isCut S A)).length)).sum) := by
    apply mul_listSumQ_ofNat
    exact forall2_map _ _ _ Ylist (fun A _ => hcuts A)
  have hZ_eqv : Q.eqv (Q.mul (Q.ofNat D) (listSumQ (Zlist.map (l1Diversity phi))))
      (Q.ofNat (Zlist.map (fun B => (cuts.filter (fun S => isCut S B)).length)).sum) := by
    apply mul_listSumQ_ofNat
    exact forall2_map _ _ _ Zlist (fun B _ => hcuts B)
  have hL1_le : Q.le (Q.mul (Q.ofNat a) (listSumQ (Ylist.map (l1Diversity phi))))
      (Q.mul (Q.ofNat b) (listSumQ (Zlist.map (l1Diversity phi)))) := by
    apply Q.le_of_mul_ofNat_le hDpos
    have hL1 : Q.eqv (Q.mul (Q.ofNat D) (Q.mul (Q.ofNat a) (listSumQ (Ylist.map (l1Diversity phi)))))
        (Q.ofNat ((Ylist.map (fun A => (cuts.filter (fun S => isCut S A)).length)).sum * a)) := by
      have s3 : Q.eqv (Q.mul (Q.ofNat D) (Q.mul (Q.ofNat a) (listSumQ (Ylist.map (l1Diversity phi)))))
          (Q.mul (Q.ofNat a) (Q.mul (Q.ofNat D) (listSumQ (Ylist.map (l1Diversity phi))))) := by
        have t1 := Q.eqv_symm (Q.mul_assoc_eqv (Q.ofNat D) (Q.ofNat a) (listSumQ (Ylist.map (l1Diversity phi))))
        have t2 : Q.eqv (Q.mul (Q.mul (Q.ofNat D) (Q.ofNat a)) (listSumQ (Ylist.map (l1Diversity phi))))
            (Q.mul (Q.mul (Q.ofNat a) (Q.ofNat D)) (listSumQ (Ylist.map (l1Diversity phi)))) := by
          exact Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.eqv_trans (Q.mul_eqv_mul_left (Q.mul_comm_eqv _ _)) (Q.mul_comm_eqv _ _))
        have t3 := Q.mul_assoc_eqv (Q.ofNat a) (Q.ofNat D) (listSumQ (Ylist.map (l1Diversity phi)))
        exact Q.eqv_trans t1 (Q.eqv_trans t2 t3)
      have s4 := Q.mul_eqv_mul_left (c := Q.ofNat a) hY_eqv
      exact Q.eqv_trans s3 (Q.eqv_trans s4 (Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.ofNat_mul_eqv _ a)))
    have hR1 : Q.eqv (Q.mul (Q.ofNat D) (Q.mul (Q.ofNat b) (listSumQ (Zlist.map (l1Diversity phi)))))
        (Q.ofNat ((Zlist.map (fun B => (cuts.filter (fun S => isCut S B)).length)).sum * b)) := by
      have s3 : Q.eqv (Q.mul (Q.ofNat D) (Q.mul (Q.ofNat b) (listSumQ (Zlist.map (l1Diversity phi)))))
          (Q.mul (Q.ofNat b) (Q.mul (Q.ofNat D) (listSumQ (Zlist.map (l1Diversity phi))))) := by
        have t1 := Q.eqv_symm (Q.mul_assoc_eqv (Q.ofNat D) (Q.ofNat b) (listSumQ (Zlist.map (l1Diversity phi))))
        have t2 : Q.eqv (Q.mul (Q.mul (Q.ofNat D) (Q.ofNat b)) (listSumQ (Zlist.map (l1Diversity phi))))
            (Q.mul (Q.mul (Q.ofNat b) (Q.ofNat D)) (listSumQ (Zlist.map (l1Diversity phi)))) :=
          Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.eqv_trans (Q.mul_eqv_mul_left (Q.mul_comm_eqv _ _)) (Q.mul_comm_eqv _ _))
        have t3 := Q.mul_assoc_eqv (Q.ofNat b) (Q.ofNat D) (listSumQ (Zlist.map (l1Diversity phi)))
        exact Q.eqv_trans t1 (Q.eqv_trans t2 t3)
      have s4 := Q.mul_eqv_mul_left (c := Q.ofNat b) hZ_eqv
      exact Q.eqv_trans s3 (Q.eqv_trans s4 (Q.eqv_trans (Q.mul_comm_eqv _ _) (Q.ofNat_mul_eqv _ b)))
    exact Q.le_trans (Q.le_of_eqv hL1)
      (Q.le_trans (Q.ofNat_le_ofNat hD_le) (Q.le_of_eqv (Q.eqv_symm hR1)))
  -- Now relate δ to l1Diversity on Ylist and Zlist
  have hYδ : Q.le (listSumQ (Ylist.map δ)) (Q.mul c1 (listSumQ (Ylist.map (l1Diversity phi)))) := by
    have h1 : Q.le (listSumQ (Ylist.map δ)) (listSumQ ((Ylist.map (l1Diversity phi)).map (Q.mul c1))) := by
      rw [List.map_map]
      apply listSumQ_le_listSumQ
      exact forall2_map _ _ _ Ylist (fun A _ => (hbound A).1)
    exact Q.le_trans h1 (Q.le_of_eqv (Q.eqv_symm (mul_listSumQ_eqv c1 _)))
  have hZδ : Q.le (listSumQ (Zlist.map (l1Diversity phi))) (Q.mul c2 (listSumQ (Zlist.map δ))) := by
    have h1 : Q.le (listSumQ (Zlist.map (l1Diversity phi))) (listSumQ ((Zlist.map δ).map (Q.mul c2))) := by
      rw [List.map_map]
      apply listSumQ_le_listSumQ
      exact forall2_map _ _ _ Zlist (fun B _ => (hbound B).2)
    exact Q.le_trans h1 (Q.le_of_eqv (Q.eqv_symm (mul_listSumQ_eqv c2 _)))
  have ha0 : Q.le (Q.ofNat 0) (Q.ofNat a) := Q.ofNat_le_ofNat (Nat.zero_le a)
  have hb0 : Q.le (Q.ofNat 0) (Q.ofNat b) := Q.ofNat_le_ofNat (Nat.zero_le b)
  have hc10 : Q.le (Q.ofNat 0) c1 := Q.le_of_lt hc1pos
  have step1 : Q.le (Q.mul (Q.ofNat a) (listSumQ (Ylist.map δ)))
      (Q.mul c1 (Q.mul (Q.ofNat a) (listSumQ (Ylist.map (l1Diversity phi))))) :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left ha0 hYδ) (Q.le_of_eqv (Q.mul_left_comm_eqv _ _ _))
  have step2 : Q.le (Q.mul c1 (Q.mul (Q.ofNat a) (listSumQ (Ylist.map (l1Diversity phi)))))
      (Q.mul c1 (Q.mul (Q.ofNat b) (listSumQ (Zlist.map (l1Diversity phi))))) :=
    Q.mul_le_mul_of_nonneg_left hc10 hL1_le
  have step3 : Q.le (Q.mul c1 (Q.mul (Q.ofNat b) (listSumQ (Zlist.map (l1Diversity phi)))))
      (Q.mul (Q.mul c1 c2) (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δ)))) := by
    have h1 := Q.mul_le_mul_of_nonneg_left hc10 (Q.mul_le_mul_of_nonneg_left hb0 hZδ)
    have h2 := Q.eqv_trans (Q.mul_eqv_mul_left (c := c1) (Q.mul_left_comm_eqv (Q.ofNat b) c2 (listSumQ (Zlist.map δ))))
      (Q.eqv_symm (Q.mul_assoc_eqv c1 c2 (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δ)))))
    exact Q.le_trans h1 (Q.le_of_eqv h2)
  exact Q.le_trans step1 (Q.le_trans step2 step3)

end Form20633

/-! ## Section 5: Partition Diversity Combinations (Constant 2) & Exact Minimal Distortion of Discrete Diversities -/

namespace Form20633

/-! ### 5.1 Coordinate Embedding from a Weighted Cut List -/

def cutListEmbedding {n : Nat} (terms : List (Q × (Fin n → Bool))) :
    Fin n → Fin terms.length → Q :=
  fun x i => if (terms.get i).2 x then (terms.get i).1 else Q.ofNat 0

theorem coordSpread_cut {n : Nat} (w : Q) (hw : Q.le (Q.ofNat 0) w)
    (S A : Fin n → Bool) :
    Q.eqv (coordSpread (fun x => if S x then w else Q.ofNat 0) A)
      (if isCut S A then w else Q.ofNat 0) := by
  unfold coordSpread
  dsimp only
  have hsub00 : Q.eqv (Q.abs (Q.sub (Q.ofNat 0) (Q.ofNat 0))) (Q.ofNat 0) := by
    simp only [Q.eqv, Q.abs, Q.sub, Q.add, Q.neg, Q.ofNat]; decide
  have hsubww : Q.eqv (Q.abs (Q.sub w w)) (Q.ofNat 0) := by
    simp only [Q.eqv, Q.abs, Q.sub, Q.add, Q.neg, Q.ofNat, Int.natCast_zero, Int.zero_mul,
      Int.natCast_one, Int.mul_one]
    have h0 : w.num * (w.den : Int) + -w.num * (w.den : Int) = 0 := by
      rw [Int.neg_mul]; omega
    by_cases hlt : w.num * (w.den : Int) + -w.num * (w.den : Int) < 0
    · omega
    · simp only [hlt, ↓reduceIte]; exact h0
  have hsubw0 : Q.eqv (Q.abs (Q.sub w (Q.ofNat 0))) w := by
    simp only [Q.eqv, Q.abs, Q.sub, Q.add, Q.neg, Q.ofNat, Nat.mul_one, Int.natCast_zero,
      Int.neg_zero, Int.zero_mul, Int.add_zero, Int.natCast_one, Int.mul_one]
    have hw0 : (0 : Int) ≤ w.num := by simp only [Q.le, Q.ofNat, Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at hw; exact hw
    have hnot : ¬(w.num < 0) := by omega
    simp only [hnot, ↓reduceIte]
  have hsub0w : Q.eqv (Q.abs (Q.sub (Q.ofNat 0) w)) w := by
    simp only [Q.eqv, Q.abs, Q.sub, Q.add, Q.neg, Q.ofNat, Nat.one_mul, Int.natCast_zero,
      Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one]
    have hw0 : (0 : Int) ≤ w.num := by simp only [Q.le, Q.ofNat, Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at hw; exact hw
    by_cases hneg : -w.num < 0
    · simp only [hneg, ↓reduceIte, Int.neg_neg]
    · simp only [hneg, ↓reduceIte]
      have hwz : w.num = 0 := by omega
      rw [hwz]; simp
  have hle_max : ∀ (l : List Q) (q : Q), q ∈ l → Q.le q (listMaxQ l) := by
    intro l q hq
    induction l with
    | nil => nomatch hq
    | cons x xs ih =>
      cases hq with
      | head => exact Q.le_max_left q (listMaxQ xs)
      | tail _ h' => exact Q.le_trans (ih h') (Q.le_max_right x (listMaxQ xs))
  have hmax_le : ∀ (l : List Q) (b : Q), Q.le (Q.ofNat 0) b → (∀ q ∈ l, Q.le q b) → Q.le (listMaxQ l) b := by
    intro l b hb h
    induction l with
    | nil => exact hb
    | cons x xs ih =>
      exact Q.max_le (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))
  have hle_max_zero : ∀ (l : List Q), Q.le (Q.ofNat 0) (listMaxQ l) := by
    intro l
    induction l with
    | nil => exact Q.le_refl _
    | cons x xs ih => exact Q.le_trans ih (Q.le_max_right x (listMaxQ xs))
  by_cases hcut : isCut S A = true
  · simp only [hcut, ↓reduceIte]
    apply Int.le_antisymm
    · apply hmax_le _ w hw
      intro q hq
      obtain ⟨a, _, hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq'
      cases S a <;> cases S b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact Q.le_trans (Q.le_of_eqv hsub00) hw
      · exact Q.le_of_eqv hsub0w
      · exact Q.le_of_eqv hsubw0
      · exact Q.le_trans (Q.le_of_eqv hsubww) hw
    · unfold isCut at hcut
      have h1 : (allFin n).any (fun x => A x && S x) = true := (Bool.and_eq_true _ _).mp hcut |>.1
      have h2 : (allFin n).any (fun x => A x && !S x) = true := (Bool.and_eq_true _ _).mp hcut |>.2
      obtain ⟨a, ha, haSA⟩ := List.any_eq_true.mp h1
      obtain ⟨b, hb, hbSA⟩ := List.any_eq_true.mp h2
      have haA : A a = true := (Bool.and_eq_true _ _).mp haSA |>.1
      have haS : S a = true := (Bool.and_eq_true _ _).mp haSA |>.2
      have hbA : A b = true := (Bool.and_eq_true _ _).mp hbSA |>.1
      have hbS : S b = false := by
        have := (Bool.and_eq_true _ _).mp hbSA |>.2
        cases hSb : S b <;> simp_all
      have hmem : Q.abs (Q.sub (if S a then w else Q.ofNat 0) (if S b then w else Q.ofNat 0)) ∈
          ((allFin n).filter A).flatMap (fun a => ((allFin n).filter A).map (fun b =>
            Q.abs (Q.sub (if S a then w else Q.ofNat 0) (if S b then w else Q.ofNat 0)))) := by
        apply List.mem_flatMap.mpr
        refine ⟨a, List.mem_filter.mpr ⟨ha, haA⟩, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, hbA⟩, rfl⟩⟩
      have hle := hle_max _ _ hmem
      simp only [haS, hbS, Bool.false_eq_true, ↓reduceIte] at hle
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm hsubw0)) hle
  · simp only [hcut]
    apply Int.le_antisymm
    · apply hmax_le _ (Q.ofNat 0) (Q.le_refl _)
      intro q hq
      obtain ⟨a, ha, hq'⟩ := List.mem_flatMap.mp hq
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq'
      have haA : A a = true := (List.mem_filter.mp ha).2
      have hbA : A b = true := (List.mem_filter.mp hb).2
      have hsame : S a = S b := by
        cases hSa : S a <;> cases hSb : S b
        · rfl
        · exfalso; apply hcut
          unfold isCut
          rw [Bool.and_eq_true]
          exact ⟨List.any_eq_true.mpr ⟨b, mem_allFin b, by simp [hbA, hSb]⟩,
                 List.any_eq_true.mpr ⟨a, mem_allFin a, by simp [haA, hSa]⟩⟩
        · exfalso; apply hcut
          unfold isCut
          rw [Bool.and_eq_true]
          exact ⟨List.any_eq_true.mpr ⟨a, mem_allFin a, by simp [haA, hSa]⟩,
                 List.any_eq_true.mpr ⟨b, mem_allFin b, by simp [hbA, hSb]⟩⟩
        · rfl
      rw [hsame]
      cases S b
      · exact Q.le_of_eqv hsub00
      · exact Q.le_of_eqv hsubww
    · exact hle_max_zero _

theorem listSumQ_eqv_of_forall2 : ∀ {l1 l2 : List Q},
    Forall2 Q.eqv l1 l2 → Q.eqv (listSumQ l1) (listSumQ l2)
  | [], [], .nil => Q.eqv_refl _
  | _ :: _, _ :: _, .cons h1 h2 => Q.add_eqv_add h1 (listSumQ_eqv_of_forall2 h2)

theorem map_finRange_get {α β : Type} (l : List α) (f : α → β) :
    (allFin l.length).map (fun i => f (l.get i)) = l.map f := by
  unfold allFin
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map,
      List.get_eq_getElem]
    congr 1

theorem l1Diversity_cutListEmbedding {n : Nat} (terms : List (Q × (Fin n → Bool)))
    (hw : ∀ t ∈ terms, Q.le (Q.ofNat 0) t.1) (A : Fin n → Bool) :
    Q.eqv (l1Diversity (cutListEmbedding terms) A)
      (listSumQ (terms.map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0))) := by
  unfold l1Diversity cutListEmbedding
  rw [map_finRange_get terms (fun t => coordSpread (fun x => if t.2 x then t.1 else Q.ofNat 0) A)]
  apply listSumQ_eqv_of_forall2
  apply forall2_map
  intro t ht
  exact coordSpread_cut t.1 (hw t ht) t.2 A

/-! ### 5.2 Partition Diversities and Non-Negative Linear Combinations (Constant 2) -/

def partitionDiversity {n m : Nat} (π : Fin n → Fin m) (A : Fin n → Bool) : Q :=
  if (allFin n).any (fun a => (allFin n).any (fun b => A a && A b && decide (π a ≠ π b)))
  then Q.ofNat 1 else Q.ofNat 0

def discreteDiversity {n : Nat} (A : Fin n → Bool) : Q :=
  partitionDiversity (fun x => x) A

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

theorem pow2_pos (k : Nat) : 0 < pow2 k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => unfold pow2; omega

def bitAt (mask i : Nat) : Bool :=
  decide ((mask / pow2 i) % 2 = 1)

def flipBit (mask i : Nat) : Nat :=
  if bitAt mask i then mask - pow2 i else mask + pow2 i

theorem le_of_div_odd {mask d : Nat} (h : (mask / d) % 2 = 1) : d ≤ mask := by
  have h1 : 0 < mask / d := by
    cases hq : mask / d with
    | zero => simp [hq] at h
    | succ _ => exact Nat.zero_lt_succ _
  have h2 : d ≤ d * (mask / d) := Nat.le_mul_of_pos_right d h1
  have h3 := Nat.div_add_mod mask d
  omega

theorem flipBit_lt {m mask i : Nat} (hmask : mask < pow2 m) (hi : i < m) :
    flipBit mask i < pow2 m := by
  have hsplit : ∀ k : Nat, pow2 (i + 1 + k) = 2 * pow2 i * pow2 k := by
    intro k
    induction k with
    | zero => simp [pow2]
    | succ k ih =>
      have : i + 1 + (k + 1) = (i + 1 + k) + 1 := by omega
      rw [this, pow2, ih, pow2]; ac_rfl
  have hmul : pow2 m = 2 * pow2 i * pow2 (m - (i + 1)) := by
    have hm : m = i + 1 + (m - (i + 1)) := by omega
    conv => lhs; rw [hm]
    exact hsplit (m - (i + 1))
  unfold flipBit bitAt
  have hpi : 0 < pow2 i := pow2_pos i
  have hq : mask = (mask / pow2 i) * pow2 i + mask % pow2 i := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod mask (pow2 i)).symm
  have hmod : mask % pow2 i < pow2 i := Nat.mod_lt mask hpi
  by_cases hb : (mask / pow2 i) % 2 = 1
  · simp only [decide_eq_true hb, ↓reduceIte]; omega
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
    have hq_even : (mask / pow2 i) % 2 = 0 := by omega
    have hq_lt : mask / pow2 i < 2 * pow2 (m - (i + 1)) := by
      have hprod : pow2 m = pow2 i * (2 * pow2 (m - (i + 1))) := by rw [hmul]; ac_rfl
      have hlt' : mask < pow2 i * (2 * pow2 (m - (i + 1))) := hprod ▸ hmask
      exact Nat.div_lt_of_lt_mul hlt'
    have hq_le : mask / pow2 i + 2 ≤ 2 * pow2 (m - (i + 1)) := by omega
    have h1 : (mask / pow2 i + 2) * pow2 i ≤ 2 * pow2 (m - (i + 1)) * pow2 i :=
      Nat.mul_le_mul_right (pow2 i) hq_le
    have h2 : 2 * pow2 (m - (i + 1)) * pow2 i = pow2 m := by rw [hmul]; ac_rfl
    rw [Nat.add_mul, h2] at h1
    omega

theorem flipBit_invol {mask i : Nat} : flipBit (flipBit mask i) i = mask := by
  have hpi : 0 < pow2 i := pow2_pos i
  unfold flipBit bitAt
  by_cases hb : (mask / pow2 i) % 2 = 1
  · simp only [decide_eq_true hb, ↓reduceIte]
    have hge : pow2 i ≤ mask := le_of_div_odd hb
    have hdiv : (mask - pow2 i) / pow2 i + 1 = mask / pow2 i := by
      have h1 : mask - pow2 i + pow2 i = mask := Nat.sub_add_cancel hge
      have h2 := Nat.add_div_right (mask - pow2 i) hpi
      rw [h1] at h2; exact h2.symm
    have hnot : ¬((mask - pow2 i) / pow2 i % 2 = 1) := by omega
    simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
    have hdiv : (mask + pow2 i) / pow2 i = mask / pow2 i + 1 := Nat.add_div_right mask hpi
    have hyes : (mask + pow2 i) / pow2 i % 2 = 1 := by omega
    simp only [decide_eq_true hyes, ↓reduceIte]
    omega

theorem bitAt_flipBit_self (mask i : Nat) : bitAt (flipBit mask i) i = !bitAt mask i := by
  have hpi : 0 < pow2 i := pow2_pos i
  unfold flipBit bitAt
  by_cases hb : (mask / pow2 i) % 2 = 1
  · simp only [decide_eq_true hb, ↓reduceIte]
    have hge : pow2 i ≤ mask := le_of_div_odd hb
    have hdiv : (mask - pow2 i) / pow2 i + 1 = mask / pow2 i := by
      have h1 : mask - pow2 i + pow2 i = mask := Nat.sub_add_cancel hge
      have h2 := Nat.add_div_right (mask - pow2 i) hpi
      rw [h1] at h2; exact h2.symm
    have hnot : ¬((mask - pow2 i) / pow2 i % 2 = 1) := by omega
    simp [decide_eq_false hnot]
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
    have hdiv : (mask + pow2 i) / pow2 i = mask / pow2 i + 1 := Nat.add_div_right mask hpi
    have hyes : (mask + pow2 i) / pow2 i % 2 = 1 := by omega
    simp [decide_eq_true hyes]

theorem pow2_dvd_pow2 {a b : Nat} (h : a ≤ b) : pow2 a ∣ pow2 b := by
  have hb : b = a + (b - a) := by omega
  rw [hb]
  generalize b - a = k
  induction k with
  | zero => exact Nat.dvd_refl _
  | succ k ih =>
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this, pow2]
    exact Nat.dvd_mul_left_of_dvd ih 2

theorem bitAt_flipBit_ne {mask i j : Nat} (hne : i ≠ j) : bitAt (flipBit mask i) j = bitAt mask j := by
  have hpi : 0 < pow2 i := pow2_pos i
  have hpj : 0 < pow2 j := pow2_pos j
  unfold flipBit bitAt
  by_cases hlt : i < j
  · have h2pi_dvd : 2 * pow2 i ∣ pow2 j := by
      have : 2 * pow2 i = pow2 (i + 1) := rfl
      rw [this]
      exact pow2_dvd_pow2 hlt
    obtain ⟨c, hc⟩ := h2pi_dvd
    have hmod_lt : mask % pow2 j < pow2 j := Nat.mod_lt mask hpj
    have hq_i : mask / pow2 i = (mask / pow2 j) * (2 * c) + (mask % pow2 j) / pow2 i := by
      have hdiv : mask = (mask / pow2 j) * pow2 j + mask % pow2 j := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod mask (pow2 j)).symm
      have hrearr : mask = mask % pow2 j + (mask / pow2 j * (2 * c)) * pow2 i := by
        calc mask = (mask / pow2 j) * pow2 j + mask % pow2 j := hdiv
          _ = (mask / pow2 j) * (2 * pow2 i * c) + mask % pow2 j := by rw [hc]
          _ = mask % pow2 j + (mask / pow2 j * (2 * c)) * pow2 i := by ac_rfl
      conv => lhs; rw [hrearr]
      rw [Nat.add_mul_div_right _ _ hpi, Nat.add_comm]
    have hmod2_eq : ((mask % pow2 j) / pow2 i) % 2 = (mask / pow2 i) % 2 := by
      rw [hq_i]
      have h1 : mask / pow2 j * (2 * c) = 2 * (mask / pow2 j * c) := by ac_rfl
      rw [h1]; omega
    by_cases hb : (mask / pow2 i) % 2 = 1
    · simp only [decide_eq_true hb, ↓reduceIte]
      have hrem_ge : pow2 i ≤ mask % pow2 j := le_of_div_odd (by omega)
      have hdiv_eq : (mask - pow2 i) / pow2 j = mask / pow2 j := by
        have hdiv : mask = (mask / pow2 j) * pow2 j + mask % pow2 j := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod mask (pow2 j)).symm
        have hsub : mask - pow2 i = (mask % pow2 j - pow2 i) + (mask / pow2 j) * pow2 j := by omega
        rw [hsub, Nat.add_mul_div_right _ _ hpj]
        have hlt2 : mask % pow2 j - pow2 i < pow2 j := by omega
        rw [Nat.div_eq_of_lt hlt2, Nat.zero_add]
      rw [hdiv_eq]
    · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
      have hrem_lt : mask % pow2 j + pow2 i < pow2 j := by
        have h1 : ((mask % pow2 j) / pow2 i) % 2 = 0 := by omega
        have h2 : (mask % pow2 j) / pow2 i < 2 * c := by
          have hprod : pow2 j = pow2 i * (2 * c) := by rw [hc]; ac_rfl
          have hlt' : mask % pow2 j < pow2 i * (2 * c) := hprod ▸ hmod_lt
          exact Nat.div_lt_of_lt_mul hlt'
        have h3 : (mask % pow2 j) / pow2 i + 2 ≤ 2 * c := by omega
        have h4 : mask % pow2 j = ((mask % pow2 j) / pow2 i) * pow2 i + (mask % pow2 j) % pow2 i := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod (mask % pow2 j) (pow2 i)).symm
        have h5 := Nat.mod_lt (mask % pow2 j) hpi
        have h6 : ((mask % pow2 j) / pow2 i + 2) * pow2 i ≤ (2 * c) * pow2 i :=
          Nat.mul_le_mul_right (pow2 i) h3
        have h7 : (2 * c) * pow2 i = pow2 j := by rw [hc]; ac_rfl
        rw [Nat.add_mul, h7] at h6
        omega
      have hdiv_eq : (mask + pow2 i) / pow2 j = mask / pow2 j := by
        have hdiv : mask = (mask / pow2 j) * pow2 j + mask % pow2 j := by
          rw [Nat.mul_comm]; exact (Nat.div_add_mod mask (pow2 j)).symm
        have hadd : mask + pow2 i = (mask % pow2 j + pow2 i) + (mask / pow2 j) * pow2 j := by omega
        rw [hadd, Nat.add_mul_div_right _ _ hpj, Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
      rw [hdiv_eq]
  · have hgt : j < i := by omega
    have h2pj_dvd : 2 * pow2 j ∣ pow2 i := by
      have : 2 * pow2 j = pow2 (j + 1) := rfl
      rw [this]
      exact pow2_dvd_pow2 hgt
    obtain ⟨c, hc⟩ := h2pj_dvd
    by_cases hb : (mask / pow2 i) % 2 = 1
    · simp only [decide_eq_true hb, ↓reduceIte]
      have hge : pow2 i ≤ mask := le_of_div_odd hb
      have h1 : mask - pow2 i + (2 * c) * pow2 j = mask := by
        have : (2 * c) * pow2 j = pow2 i := by rw [hc]; ac_rfl
        omega
      have h2 : (mask - pow2 i + (2 * c) * pow2 j) / pow2 j = (mask - pow2 i) / pow2 j + 2 * c :=
        Nat.add_mul_div_right _ _ hpj
      rw [h1] at h2
      have hmod_eq : ((mask - pow2 i) / pow2 j) % 2 = (mask / pow2 j) % 2 := by omega
      rw [hmod_eq]
    · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte]
      have h1 : mask + pow2 i = mask + (2 * c) * pow2 j := by
        have : (2 * c) * pow2 j = pow2 i := by rw [hc]; ac_rfl
        omega
      rw [h1, Nat.add_mul_div_right _ _ hpj]
      have hmod_eq : (mask / pow2 j + 2 * c) % 2 = (mask / pow2 j) % 2 := by omega
      rw [hmod_eq]

theorem length_filter_le_of_inj {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (l1 : List α) (l2 : List β),
      l1.Nodup → (∀ a ∈ l1, f a ∈ l2) →
      (∀ a1 ∈ l1, ∀ a2 ∈ l1, f a1 = f a2 → a1 = a2) →
      l1.length ≤ l2.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: as, l2, hnd, hmem, hinj => by
    have hnd_a : a ∉ as := (List.nodup_cons.mp hnd).1
    have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
    have hfa : f a ∈ l2 := hmem a (List.Mem.head _)
    have hlen_erase : (l2.erase (f a)).length + 1 = l2.length := by
      have := List.length_erase_of_mem hfa
      have hpos : 0 < l2.length := List.length_pos_of_mem hfa
      omega
    have hsub : as.length ≤ (l2.erase (f a)).length := by
      apply length_filter_le_of_inj f as (l2.erase (f a)) hnd_as
      · intro x hx
        have hfx : f x ∈ l2 := hmem x (List.Mem.tail _ hx)
        have hne : f x ≠ f a := by
          intro heq
          have : x = a := hinj x (List.Mem.tail _ hx) a (List.Mem.head _) heq
          exact hnd_a (this ▸ hx)
        exact List.mem_erase_of_ne hne |>.mpr hfx
      · intro x hx y hy hxy
        exact hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) hxy
    simp only [List.length_cons]
    omega

theorem count_masks_diff_bits {m i j : Nat} (hi : i < m) (_hj : j < m) (hne : i ≠ j) :
    2 * ((List.range (pow2 m)).filter (fun mask => decide (bitAt mask i ≠ bitAt mask j))).length =
    pow2 m := by
  let Sdiff := (List.range (pow2 m)).filter (fun mask => decide (bitAt mask i ≠ bitAt mask j))
  let Ssame := (List.range (pow2 m)).filter (fun mask => !decide (bitAt mask i ≠ bitAt mask j))
  have hsum : Sdiff.length + Ssame.length = pow2 m := by
    have h1 : ∀ (l : List Nat) (p : Nat → Bool),
        (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p x <;> simp <;> omega
    have := h1 (List.range (pow2 m)) (fun mask => decide (bitAt mask i ≠ bitAt mask j))
    rw [List.length_range] at this
    exact this
  have hnd_range : (List.range (pow2 m)).Nodup := List.nodup_range
  have hle1 : Sdiff.length ≤ Ssame.length := by
    apply length_filter_le_of_inj (fun mask => flipBit mask i) Sdiff Ssame
    · exact hnd_range.filter _
    · intro mask hmask
      have h1 := List.mem_filter.mp hmask
      have hlt : mask < pow2 m := List.mem_range.mp h1.1
      have hdiff : bitAt mask i ≠ bitAt mask j := of_decide_eq_true h1.2
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (flipBit_lt hlt hi), ?_⟩
      rw [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hcontra
      rw [bitAt_flipBit_self, bitAt_flipBit_ne hne] at hcontra
      cases hbi : bitAt mask i <;> cases hbj : bitAt mask j <;> simp_all
    · intro a _ b _ hab
      have := congrArg (fun mask => flipBit mask i) hab
      rw [flipBit_invol, flipBit_invol] at this
      exact this
  have hle2 : Ssame.length ≤ Sdiff.length := by
    apply length_filter_le_of_inj (fun mask => flipBit mask i) Ssame Sdiff
    · exact hnd_range.filter _
    · intro mask hmask
      have h1 := List.mem_filter.mp hmask
      have hlt : mask < pow2 m := List.mem_range.mp h1.1
      have hsame : bitAt mask i = bitAt mask j := by
        have h2 : decide (bitAt mask i ≠ bitAt mask j) = false := by
          cases hd : decide (bitAt mask i ≠ bitAt mask j) <;> simp_all
        have h3 := of_decide_eq_false h2
        cases hbi : bitAt mask i <;> cases hbj : bitAt mask j <;> simp_all
      apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr (flipBit_lt hlt hi), ?_⟩
      rw [decide_eq_true_iff, bitAt_flipBit_self, bitAt_flipBit_ne hne, hsame]
      cases bitAt mask j <;> simp
    · intro a _ b _ hab
      have := congrArg (fun mask => flipBit mask i) hab
      rw [flipBit_invol, flipBit_invol] at this
      exact this
  change 2 * Sdiff.length = pow2 m
  omega

def partitionCutTerms {n m : Nat} (α : Q) (π : Fin n → Fin m) : List (Q × (Fin n → Bool)) :=
  let w := Q.mul α (Q.mkFrac 1 (pow2 m) (pow2_pos m))
  (List.range (pow2 m)).map (fun mask => (w, fun x => bitAt mask (π x).val))

theorem listSumQ_const_nat (w : Q) : ∀ (l : List Bool),
    Q.eqv (listSumQ (l.map (fun b => if b then w else Q.ofNat 0)))
      (Q.mul (Q.ofNat (l.filter (fun b => b)).length) w)
  | [] => by simp only [List.map_nil, listSumQ, List.filter_nil, List.length_nil, Q.eqv, Q.mul, Q.ofNat, Int.natCast_zero, Int.zero_mul]
  | b :: bs => by
    have ih := listSumQ_const_nat w bs
    simp only [List.map_cons, listSumQ, List.filter_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 : Q.eqv (Q.add (Q.ofNat 0) (listSumQ (bs.map (fun b => if b then w else Q.ofNat 0))))
          (listSumQ (bs.map (fun b => if b then w else Q.ofNat 0))) := by
        simp only [Q.eqv, Q.add, Q.ofNat, Nat.one_mul, Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one]
      exact Q.eqv_trans h0 ih
    · simp only [↓reduceIte, List.length_cons]
      have h1 := Q.add_eqv_add (Q.eqv_refl w) ih
      have h2 : Q.eqv (Q.add w (Q.mul (Q.ofNat (bs.filter (fun b => b)).length) w))
          (Q.mul (Q.ofNat ((bs.filter (fun b => b)).length + 1)) w) := by
        simp only [Q.eqv, Q.add, Q.mul, Q.ofNat, Nat.one_mul, Int.natCast_mul]
        have hsucc : ((((bs.filter (fun b => b)).length + 1 : Nat) : Int)) =
            ((bs.filter (fun b => b)).length : Int) + 1 := by omega
        rw [hsucc, Int.add_mul, Int.add_mul, Int.one_mul, Int.add_mul]
        have t1 : w.num * (w.den : Int) * (w.den : Int) = w.num * ((w.den : Int) * (w.den : Int)) := by ac_rfl
        have t2 : ((bs.filter (fun b => b)).length : Int) * w.num * (w.den : Int) * (w.den : Int) =
            ((bs.filter (fun b => b)).length : Int) * w.num * ((w.den : Int) * (w.den : Int)) := by ac_rfl
        rw [t1, t2]; omega
      exact Q.eqv_trans h1 h2

theorem partitionCutTerms_bounds {n m : Nat} (α : Q) (hα : Q.le (Q.ofNat 0) α)
    (π : Fin n → Fin m) (A : Fin n → Bool) :
    let val := listSumQ ((partitionCutTerms α π).map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0))
    Q.le (Q.mul α (partitionDiversity π A)) (Q.mul (Q.ofNat 2) val) ∧
    Q.le val (Q.mul α (partitionDiversity π A)) := by
  dsimp only
  unfold partitionCutTerms partitionDiversity
  dsimp only
  let w := Q.mul α (Q.mkFrac 1 (pow2 m) (pow2_pos m))
  rw [List.map_map]
  have hsum_eqv : Q.eqv
      (listSumQ ((List.range (pow2 m)).map (fun mask =>
        if isCut (fun x => bitAt mask (π x).val) A then w else Q.ofNat 0)))
      (Q.mul (Q.ofNat (((List.range (pow2 m)).filter (fun mask => isCut (fun x => bitAt mask (π x).val) A)).length)) w) := by
    have hmap : (List.range (pow2 m)).map (fun mask =>
        if isCut (fun x => bitAt mask (π x).val) A then w else Q.ofNat 0) =
      ((List.range (pow2 m)).map (fun mask => isCut (fun x => bitAt mask (π x).val) A)).map
        (fun b => if b then w else Q.ofNat 0) := by rw [List.map_map]; rfl
    rw [hmap]
    have hlen : (((List.range (pow2 m)).map (fun mask => isCut (fun x => bitAt mask (π x).val) A)).filter (fun b => b)).length =
        ((List.range (pow2 m)).filter (fun mask => isCut (fun x => bitAt mask (π x).val) A)).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [← hlen]
    exact listSumQ_const_nat w _
  let cnt := ((List.range (pow2 m)).filter (fun mask => isCut (fun x => bitAt mask (π x).val) A)).length
  by_cases hdiv : (allFin n).any (fun a => (allFin n).any (fun b => A a && A b && decide (π a ≠ π b))) = true
  · simp only [hdiv, ↓reduceIte]
    obtain ⟨a, _, hb_ex⟩ := List.any_eq_true.mp hdiv
    obtain ⟨b, _, hab⟩ := List.any_eq_true.mp hb_ex
    have hAa : A a = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hab).1).1
    have hAb : A b = true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hab).1).2
    have hne_fin : π a ≠ π b := of_decide_eq_true ((Bool.and_eq_true _ _).mp hab).2
    have hne : (π a).val ≠ (π b).val := fun h => hne_fin (Fin.ext h)
    have hcnt_lb : pow2 m ≤ 2 * cnt := by
      have hdiff := count_masks_diff_bits (π a).isLt (π b).isLt hne
      have hsub : ((List.range (pow2 m)).filter (fun mask => decide (bitAt mask (π a).val ≠ bitAt mask (π b).val))).length ≤ cnt := by
        apply length_filter_le_of_inj id
        · exact List.nodup_range.filter _
        · intro mask hmask
          have hm := List.mem_filter.mp hmask
          apply List.mem_filter.mpr
          refine ⟨hm.1, ?_⟩
          have hbit : bitAt mask (π a).val ≠ bitAt mask (π b).val := of_decide_eq_true hm.2
          unfold isCut
          rw [Bool.and_eq_true]
          cases hba : bitAt mask (π a).val <;> cases hbb : bitAt mask (π b).val
          · exact absurd (hba.trans hbb.symm) hbit
          · exact ⟨List.any_eq_true.mpr ⟨b, mem_allFin b, by simp [hAb, hbb]⟩,
                   List.any_eq_true.mpr ⟨a, mem_allFin a, by simp [hAa, hba]⟩⟩
          · exact ⟨List.any_eq_true.mpr ⟨a, mem_allFin a, by simp [hAa, hba]⟩,
                   List.any_eq_true.mpr ⟨b, mem_allFin b, by simp [hAb, hbb]⟩⟩
          · exact absurd (hba.trans hbb.symm) hbit
        · intro _ _ _ _ h; exact h
      omega
    have hcnt_ub : cnt ≤ pow2 m := by
      have := List.length_filter_le (fun mask => isCut (fun x => bitAt mask (π x).val) A) (List.range (pow2 m))
      rw [List.length_range] at this
      exact this
    have hα1 : Q.eqv (Q.mul α (Q.ofNat 1)) α := by
      simp only [Q.eqv, Q.mul, Q.ofNat, Nat.mul_one, Int.natCast_one, Int.mul_one]
    constructor
    · have hstep : Q.le α (Q.mul (Q.ofNat 2) (Q.mul (Q.ofNat cnt) w)) := by
        simp only [w, Q.le, Q.mul, Q.ofNat, Q.mkFrac, Nat.one_mul, Int.mul_one, Int.natCast_mul]
        have hα0 : (0 : Int) ≤ α.num := by simp only [Q.le, Q.ofNat, Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at hα; exact hα
        have hpm : (pow2 m : Int) ≤ ((2 : Nat) : Int) * (cnt : Int) := by omega
        have h1 := Int.mul_le_mul_of_nonneg_left hpm (Int.mul_nonneg hα0 (Int.le_of_lt (Q.den_int_pos α)))
        have hL : α.num * ((α.den : Int) * (pow2 m : Int)) = α.num * (α.den : Int) * (pow2 m : Int) := by ac_rfl
        have hR : ((2 : Nat) : Int) * ((cnt : Int) * α.num) * (α.den : Int) =
            α.num * (α.den : Int) * (((2 : Nat) : Int) * (cnt : Int)) := by ac_rfl
        rw [hL, hR]; exact h1
      exact Q.le_trans (Q.le_of_eqv hα1) (Q.le_trans hstep (Q.le_of_eqv (Q.mul_eqv_mul_left (Q.eqv_symm hsum_eqv))))
    · have hstep : Q.le (Q.mul (Q.ofNat cnt) w) α := by
        simp only [w, Q.le, Q.mul, Q.ofNat, Q.mkFrac, Nat.one_mul, Int.mul_one, Int.natCast_mul]
        have hα0 : (0 : Int) ≤ α.num := by simp only [Q.le, Q.ofNat, Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at hα; exact hα
        have hpm : (cnt : Int) ≤ (pow2 m : Int) := by omega
        have h1 := Int.mul_le_mul_of_nonneg_left hpm (Int.mul_nonneg hα0 (Int.le_of_lt (Q.den_int_pos α)))
        have hL : (cnt : Int) * α.num * (α.den : Int) = α.num * (α.den : Int) * (cnt : Int) := by ac_rfl
        have hR : α.num * ((α.den : Int) * (pow2 m : Int)) = α.num * (α.den : Int) * (pow2 m : Int) := by ac_rfl
        rw [hL, hR]; exact h1
      exact Q.le_trans (Q.le_of_eqv hsum_eqv) (Q.le_trans hstep (Q.le_of_eqv (Q.eqv_symm hα1)))
  · simp only [hdiv]
    have hcnt0 : cnt = 0 := by
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro mask _
      by_cases hc : isCut (fun x => bitAt mask (π x).val) A = true
      · exfalso; apply hdiv
        unfold isCut at hc
        have h1 := ((Bool.and_eq_true _ _).mp hc).1
        have h2 := ((Bool.and_eq_true _ _).mp hc).2
        obtain ⟨a, ha, hAaS⟩ := List.any_eq_true.mp h1
        obtain ⟨b, hb, hAbS⟩ := List.any_eq_true.mp h2
        have hAa := ((Bool.and_eq_true _ _).mp hAaS).1
        have hSa : bitAt mask (π a).val = true := ((Bool.and_eq_true _ _).mp hAaS).2
        have hAb := ((Bool.and_eq_true _ _).mp hAbS).1
        have hSb : bitAt mask (π b).val = false := by
          have := ((Bool.and_eq_true _ _).mp hAbS).2
          cases h : bitAt mask (π b).val <;> simp_all
        have hne : π a ≠ π b := by intro heq; rw [heq] at hSa; simp [hSb] at hSa
        exact List.any_eq_true.mpr ⟨a, ha, List.any_eq_true.mpr ⟨b, hb, by simp [hAa, hAb, hne]⟩⟩
      · cases h : isCut (fun x => bitAt mask (π x).val) A <;> simp_all
    have hval0 : Q.eqv (listSumQ ((List.range (pow2 m)).map (fun mask =>
        if isCut (fun x => bitAt mask (π x).val) A then w else Q.ofNat 0))) (Q.ofNat 0) := by
      refine Q.eqv_trans hsum_eqv ?_
      change Q.eqv (Q.mul (Q.ofNat cnt) w) (Q.ofNat 0)
      rw [hcnt0]
      simp only [Q.eqv, Q.mul, Q.ofNat, Int.natCast_zero, Int.zero_mul]
    have hα0 : Q.eqv (Q.mul α (Q.ofNat 0)) (Q.ofNat 0) := by
      simp only [Q.eqv, Q.mul, Q.ofNat, Int.natCast_zero, Int.mul_zero, Int.zero_mul]
    constructor
    · exact Q.le_trans (Q.le_of_eqv hα0) (Q.le_of_eqv (Q.eqv_symm (Q.eqv_trans (Q.mul_eqv_mul_left hval0)
        (by simp only [Q.eqv, Q.mul, Q.ofNat, Int.natCast_zero, Int.mul_zero, Int.zero_mul]))))
    · exact Q.le_trans (Q.le_of_eqv hval0) (Q.le_of_eqv (Q.eqv_symm hα0))

def partitionCombo {n : Nat} (ps : List (Q × Σ m : Nat, (Fin n → Fin m))) (A : Fin n → Bool) : Q :=
  listSumQ (ps.map (fun p => Q.mul p.1 (partitionDiversity p.2.2 A)))

theorem listSumQ_append_eqv : ∀ (l1 l2 : List Q),
    Q.eqv (listSumQ (l1 ++ l2)) (Q.add (listSumQ l1) (listSumQ l2))
  | [], l2 => by
    simp only [List.nil_append, listSumQ, Q.eqv, Q.add, Q.ofNat, Nat.one_mul, Int.natCast_zero,
      Int.zero_mul, Int.zero_add, Int.natCast_one, Int.mul_one]
  | x :: xs, l2 => by
    simp only [List.cons_append, listSumQ]
    have ih := listSumQ_append_eqv xs l2
    have h1 := Q.add_eqv_add (Q.eqv_refl x) ih
    have hassoc : Q.eqv (Q.add x (Q.add (listSumQ xs) (listSumQ l2)))
        (Q.add (Q.add x (listSumQ xs)) (listSumQ l2)) := by
      simp only [Q.eqv, Q.add, Int.natCast_mul]
      rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have t1 : x.num * (((listSumQ xs).den : Int) * ((listSumQ l2).den : Int)) *
          ((x.den : Int) * ((listSumQ xs).den : Int) * ((listSumQ l2).den : Int)) =
          x.num * ((listSumQ xs).den : Int) * ((listSumQ l2).den : Int) *
          ((x.den : Int) * (((listSumQ xs).den : Int) * ((listSumQ l2).den : Int))) := by ac_rfl
      have t2 : (listSumQ xs).num * ((listSumQ l2).den : Int) * (x.den : Int) *
          ((x.den : Int) * ((listSumQ xs).den : Int) * ((listSumQ l2).den : Int)) =
          (listSumQ xs).num * (x.den : Int) * ((listSumQ l2).den : Int) *
          ((x.den : Int) * (((listSumQ xs).den : Int) * ((listSumQ l2).den : Int))) := by ac_rfl
      have t3 : (listSumQ l2).num * ((listSumQ xs).den : Int) * (x.den : Int) *
          ((x.den : Int) * ((listSumQ xs).den : Int) * ((listSumQ l2).den : Int)) =
          (listSumQ l2).num * ((x.den : Int) * ((listSumQ xs).den : Int)) *
          ((x.den : Int) * (((listSumQ xs).den : Int) * ((listSumQ l2).den : Int))) := by ac_rfl
      rw [t1, t2, t3]
      omega
    exact Q.eqv_trans h1 hassoc

theorem partitionCombo_terms_bounds {n : Nat}
    (ps : List (Q × Σ m : Nat, (Fin n → Fin m)))
    (hnonneg : ∀ p ∈ ps, Q.le (Q.ofNat 0) p.1) (A : Fin n → Bool) :
    let terms := ps.flatMap (fun p => partitionCutTerms p.1 p.2.2)
    let val := listSumQ (terms.map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0))
    Q.le (partitionCombo ps A) (Q.mul (Q.ofNat 2) val) ∧
    Q.le val (partitionCombo ps A) := by
  dsimp only
  induction ps with
  | nil =>
    simp only [partitionCombo, List.map_nil, List.flatMap_nil, listSumQ]
    constructor
    · simp only [Q.le, Q.mul, Q.ofNat, Int.natCast_zero, Int.mul_zero, Int.zero_mul]; omega
    · exact Q.le_refl _
  | cons p ps' ih =>
    have hp := hnonneg p (List.Mem.head _)
    have ⟨ih1, ih2⟩ := ih (fun q hq => hnonneg q (List.Mem.tail _ hq))
    have ⟨hb1, hb2⟩ := partitionCutTerms_bounds p.1 hp p.2.2 A
    simp only [partitionCombo, List.map_cons, List.flatMap_cons, List.map_append, listSumQ]
    have happ := listSumQ_append_eqv
      ((partitionCutTerms p.1 p.2.2).map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0))
      ((ps'.flatMap (fun q => partitionCutTerms q.1 q.2.2)).map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0))
    constructor
    · have hadd := Q.add_le_add hb1 ih1
      have hdist2 := Q.eqv_symm (Q.mul_add_eqv (Q.ofNat 2)
        (listSumQ ((partitionCutTerms p.1 p.2.2).map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0)))
        (listSumQ ((ps'.flatMap (fun q => partitionCutTerms q.1 q.2.2)).map (fun t => if isCut t.2 A then t.1 else Q.ofNat 0))))
      exact Q.le_trans hadd (Q.le_trans (Q.le_of_eqv hdist2) (Q.le_of_eqv (Q.mul_eqv_mul_left (Q.eqv_symm happ))))
    · exact Q.le_trans (Q.le_of_eqv happ) (Q.add_le_add hb2 ih2)

/-- Main Theorem B1: Every non-negative linear combination of partition diversities
    embeds into an l_1 diversity with distortion at most 2 (c1 = 2, c2 = 1).
    This improves the O(log^2 n) bound of Bryant-Tupper (arXiv:1712.01960, Section 2.6)
    and the O(log n) bound via Jozefiak-Shepherd (2023) to the sharp constant 2. -/
theorem partition_combo_l1_distortion_le_two {n : Nat}
    (ps : List (Q × Σ m : Nat, (Fin n → Fin m)))
    (hnonneg : ∀ p ∈ ps, Q.le (Q.ofNat 0) p.1) :
    ∃ (d : Nat) (phi : Fin n → Fin d → Q),
      HasDistortion (partitionCombo ps) phi (Q.ofNat 2) (Q.ofNat 1) := by
  let terms := ps.flatMap (fun p => partitionCutTerms p.1 p.2.2)
  have hw : ∀ t ∈ terms, Q.le (Q.ofNat 0) t.1 := by
    intro t ht
    obtain ⟨p, hp, ht'⟩ := List.mem_flatMap.mp ht
    unfold partitionCutTerms at ht'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht'
    have hα := hnonneg p hp
    have h1 : Q.le (Q.ofNat 0) (Q.mkFrac 1 (pow2 p.2.1) (pow2_pos p.2.1)) := by
      simp only [Q.le, Q.ofNat, Q.mkFrac, Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one]; omega
    have h2 : Q.le (Q.mul p.1 (Q.ofNat 0)) (Q.mul p.1 (Q.mkFrac 1 (pow2 p.2.1) (pow2_pos p.2.1))) :=
      Q.mul_le_mul_of_nonneg_left hα h1
    have h0 : Q.le (Q.ofNat 0) (Q.mul p.1 (Q.ofNat 0)) := by
      simp only [Q.le, Q.mul, Q.ofNat, Int.natCast_zero, Int.mul_zero, Int.zero_mul]; omega
    exact Q.le_trans h0 h2
  refine ⟨terms.length, cutListEmbedding terms, ?_, ?_, fun A => ?_⟩
  · simp only [Q.lt, Q.ofNat]; decide
  · simp only [Q.lt, Q.ofNat]; decide
  · have hl1 := l1Diversity_cutListEmbedding terms hw A
    have h1 := partitionCombo_terms_bounds ps hnonneg A
    have hmul1 : Q.eqv (Q.mul (Q.ofNat 1) (partitionCombo ps A)) (partitionCombo ps A) := by
      simp only [Q.eqv, Q.mul, Q.ofNat, Nat.one_mul, Int.natCast_one, Int.one_mul]
    exact ⟨Q.le_trans h1.1 (Q.le_of_eqv (Q.mul_eqv_mul_left (Q.eqv_symm hl1))),
           Q.le_trans (Q.le_of_eqv hl1) (Q.le_trans h1.2 (Q.le_of_eqv (Q.eqv_symm hmul1)))⟩

end Form20633

/-! ### 5.3 Exact Minimal l_1 Distortion of Discrete Diversities -/

namespace Form20633

def optNum (n : Nat) : Nat :=
  if n % 2 = 0 then 2 * (n - 1) else 2 * n

def optDen (n : Nat) : Nat :=
  if n % 2 = 0 then n else n + 1

theorem optDen_pos {n : Nat} (hn : 2 ≤ n) : 0 < optDen n := by
  unfold optDen; split <;> omega

theorem optNum_pos {n : Nat} (hn : 2 ≤ n) : 0 < optNum n := by
  unfold optNum; split <;> omega

def pairSet {n : Nat} (a b : Fin n) : Fin n → Bool :=
  fun x => decide (x = a) || decide (x = b)

def allOrderedPairs (n : Nat) : List (Fin n × Fin n) :=
  (allFin n).flatMap (fun a => ((allFin n).filter (fun b => decide (a ≠ b))).map (fun b => (a, b)))

theorem allOrderedPairs_length (n : Nat) :
    (allOrderedPairs n).length = n * (n - 1) := by
  unfold allOrderedPairs
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (k : Nat),
      (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hk a (List.Mem.head _), ih (fun x hx => hk x (List.Mem.tail _ hx)), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hflat (allFin n) _ (n - 1)]
  · unfold allFin; rw [List.length_finRange]
  · intro a _
    rw [List.length_map]
    have hsplit : ((allFin n).filter (fun b => decide (a ≠ b))).length +
        ((allFin n).filter (fun b => !decide (a ≠ b))).length = (allFin n).length := by
      have h1 : ∀ {α : Type} (l : List α) (p : α → Bool),
          (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
        intro α l p
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons, List.length_cons]
          cases p x <;> simp <;> omega
      exact h1 (allFin n) _
    have hEq1 : ((allFin n).filter (fun b => !decide (a ≠ b))).length = 1 := by
      have hnd : (allFin n).Nodup := List.nodup_finRange n
      have hmem : a ∈ (allFin n).filter (fun b => !decide (a ≠ b)) := by
        apply List.mem_filter.mpr
        refine ⟨mem_allFin a, ?_⟩
        simp
      have huniq : ∀ b ∈ (allFin n).filter (fun b => !decide (a ≠ b)), b = a := by
        intro b hb
        have h2 := (List.mem_filter.mp hb).2
        by_cases hba : a = b
        · exact hba.symm
        · simp [hba] at h2
      have hndF : ((allFin n).filter (fun b => !decide (a ≠ b))).Nodup := hnd.filter _
      cases hL : (allFin n).filter (fun b => !decide (a ≠ b)) with
      | nil => rw [hL] at hmem; nomatch hmem
      | cons x xs =>
        cases xs with
        | nil => rfl
        | cons y ys =>
          rw [hL] at hndF huniq
          have hx : x = a := huniq x (List.Mem.head _)
          have hy : y = a := huniq y (List.Mem.tail _ (List.Mem.head _))
          have hnot : x ∉ y :: ys := (List.nodup_cons.mp hndF).1
          rw [hx, ← hy] at hnot
          exact absurd (List.Mem.head _) hnot
    have hlen : (allFin n).length = n := List.length_finRange
    have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
    omega

theorem isCut_pairSet {n : Nat} (S : Fin n → Bool) (a b : Fin n) :
    isCut S (pairSet a b) = decide (S a ≠ S b) := by
  unfold isCut pairSet
  cases hSa : S a <;> cases hSb : S b
  · have h1 : (allFin n).any (fun x => (decide (x = a) || decide (x = b)) && S x) = false := by
      apply List.any_eq_false.mpr
      intro x _
      by_cases hxa : x = a
      · subst hxa; simp [hSa]
      · by_cases hxb : x = b
        · subst hxb; simp [hSb]
        · simp [hxa, hxb]
    rw [h1]; rfl
  · have h1 : (allFin n).any (fun x => (decide (x = a) || decide (x = b)) && S x) = true :=
      List.any_eq_true.mpr ⟨b, mem_allFin b, by simp [hSb]⟩
    have h2 : (allFin n).any (fun x => (decide (x = a) || decide (x = b)) && !S x) = true :=
      List.any_eq_true.mpr ⟨a, mem_allFin a, by simp [hSa]⟩
    rw [h1, h2]; rfl
  · have h1 : (allFin n).any (fun x => (decide (x = a) || decide (x = b)) && S x) = true :=
      List.any_eq_true.mpr ⟨a, mem_allFin a, by simp [hSa]⟩
    have h2 : (allFin n).any (fun x => (decide (x = a) || decide (x = b)) && !S x) = true :=
      List.any_eq_true.mpr ⟨b, mem_allFin b, by simp [hSb]⟩
    rw [h1, h2]; rfl
  · have h2 : (allFin n).any (fun x => (decide (x = a) || decide (x = b)) && !S x) = false := by
      apply List.any_eq_false.mpr
      intro x _
      by_cases hxa : x = a
      · subst hxa; simp [hSa]
      · by_cases hxb : x = b
        · subst hxb; simp [hSb]
        · simp [hxa, hxb]
    rw [h2, Bool.and_false]; rfl

theorem count_orderedPairs_cut {n : Nat} (S : Fin n → Bool) :
    ((allOrderedPairs n).filter (fun p => isCut S (pairSet p.1 p.2))).length =
    2 * subsetCard S * (n - subsetCard S) := by
  unfold allOrderedPairs subsetCard
  have hcompl : ((allFin n).filter (fun x => !S x)).length = n - ((allFin n).filter S).length := by
    have h1 : ∀ {α : Type} (l : List α) (p : α → Bool),
        (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
      intro α l p
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases p x <;> simp <;> omega
    have h := h1 (allFin n) S
    have hlen : (allFin n).length = n := List.length_finRange
    omega
  rw [← hcompl]
  rw [length_filter_flatMap]
  have hinner : ∀ a : Fin n,
      ((((allFin n).filter (fun b => decide (a ≠ b))).map (fun b => (a, b))).filter
        (fun p => isCut S (pairSet p.1 p.2))).length =
      if S a then ((allFin n).filter (fun x => !S x)).length else ((allFin n).filter S).length := by
    intro a
    rw [List.filter_map, List.length_map, List.filter_filter]
    cases hSa : S a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply List.filter_congr
      intro b _
      dsimp only [Function.comp_apply]
      rw [isCut_pairSet, hSa]
      cases hSb : S b
      · simp
      · have hne : a ≠ b := by intro h; rw [h] at hSa; rw [hSa] at hSb; cases hSb
        simp [hne]
    · simp only [↓reduceIte]
      congr 1
      apply List.filter_congr
      intro b _
      dsimp only [Function.comp_apply]
      rw [isCut_pairSet, hSa]
      cases hSb : S b
      · have hne : a ≠ b := by intro h; rw [h] at hSa; rw [hSa] at hSb; cases hSb
        simp [hne]
      · simp
  have hmap_eq : (allFin n).map (fun a =>
      ((((allFin n).filter (fun b => decide (a ≠ b))).map (fun b => (a, b))).filter
        (fun p => isCut S (pairSet p.1 p.2))).length) =
      (allFin n).map (fun a => if S a then ((allFin n).filter (fun x => !S x)).length else ((allFin n).filter S).length) := by
    apply List.map_congr_left
    intro a _
    exact hinner a
  rw [hmap_eq]
  have hsum_ite : ∀ {α : Type} (l : List α) (p : α → Bool) (c1 c2 : Nat),
      (l.map (fun a => if p a then c1 else c2)).sum =
      (l.filter p).length * c1 + (l.filter (fun a => !p a)).length * c2 := by
    intro α l p c1 c2
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases p x <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        List.length_cons, ih] <;> rw [Nat.add_mul, Nat.one_mul] <;> omega
  rw [hsum_ite (allFin n) S]
  have hcomm : ((allFin n).filter (fun x => !S x)).length * ((allFin n).filter S).length =
      ((allFin n).filter S).length * ((allFin n).filter (fun x => !S x)).length := Nat.mul_comm _ _
  rw [hcomm, Nat.mul_assoc, Nat.two_mul]

theorem discrete_pair_eq_one {n : Nat} {a b : Fin n} (hne : a ≠ b) :
    discreteDiversity (pairSet a b) = Q.ofNat 1 := by
  unfold discreteDiversity partitionDiversity pairSet
  have h : (allFin n).any (fun x => (allFin n).any (fun y =>
      (decide (x = a) || decide (x = b)) && (decide (y = a) || decide (y = b)) && decide (x ≠ y))) = true := by
    apply List.any_eq_true.mpr
    refine ⟨a, mem_allFin a, List.any_eq_true.mpr ⟨b, mem_allFin b, ?_⟩⟩
    simp [hne]
  simp only [h, ↓reduceIte]

theorem discrete_full_eq_one {n : Nat} (hn : 2 ≤ n) :
    discreteDiversity (fun _ : Fin n => true) = Q.ofNat 1 := by
  unfold discreteDiversity partitionDiversity
  have h : (allFin n).any (fun x => (allFin n).any (fun y => true && true && decide (x ≠ y))) = true := by
    let x0 : Fin n := ⟨0, by omega⟩
    let x1 : Fin n := ⟨1, by omega⟩
    have hne : x0 ≠ x1 := by intro h; have := congrArg Fin.val h; simp [x0, x1] at this
    exact List.any_eq_true.mpr ⟨x0, mem_allFin x0, List.any_eq_true.mpr ⟨x1, mem_allFin x1, by simp [hne]⟩⟩
  simp only [h, ↓reduceIte]

theorem listSumQ_all_one : ∀ (l : List Q), (∀ q ∈ l, q = Q.ofNat 1) →
    Q.eqv (listSumQ l) (Q.ofNat l.length)
  | [], _ => Q.eqv_refl _
  | q :: qs, h => by
    have hq : q = Q.ofNat 1 := h q (List.Mem.head _)
    have ih := listSumQ_all_one qs (fun x hx => h x (List.Mem.tail _ hx))
    simp only [listSumQ, List.length_cons, hq]
    have h1 := Q.add_eqv_add (Q.eqv_refl (Q.ofNat 1)) ih
    have h2 := Q.ofNat_add_eqv 1 qs.length
    have hcomm : 1 + qs.length = qs.length + 1 := Nat.add_comm _ _
    rw [hcomm] at h2
    exact Q.eqv_trans h1 h2

/-- Main Theorem B2a (Lower Bound): Any l_1 embedding of the discrete diversity on n >= 2 points
    must have distortion c1 * c2 >= 2(n-1)/n (even n) and >= 2n/(n+1) (odd n). -/
theorem discrete_diversity_distortion_lb {n d : Nat} (hn : 2 ≤ n)
    (phi : Fin n → Fin d → Q) (c1 c2 : Q)
    (hdist : HasDistortion (discreteDiversity (n := n)) phi c1 c2) :
    Q.le (Q.mkFrac (optNum n : Int) (optDen n) (optDen_pos hn)) (Q.mul c1 c2) := by
  let Ylist := (allOrderedPairs n).map (fun p => pairSet p.1 p.2)
  let Zlist : List (Fin n → Bool) := [fun _ => true]
  let b := if n % 2 = 0 then n * n else (n - 1) * (n + 1)
  have hcut : ∀ S : Fin n → Bool,
      (Ylist.filter (fun A => isCut S A)).length * 2 ≤
      (Zlist.filter (fun A => isCut S A)).length * b := by
    intro S
    have hY : (Ylist.filter (fun A => isCut S A)).length = 2 * subsetCard S * (n - subsetCard S) := by
      simp only [Ylist, List.filter_map, List.length_map]
      exact count_orderedPairs_cut S
    rw [hY]
    generalize hs : subsetCard S = s
    have hs_le : s ≤ n := by
      rw [← hs]; unfold subsetCard
      have := List.length_filter_le S (allFin n)
      have hlen : (allFin n).length = n := List.length_finRange
      omega
    by_cases hs0 : s = 0
    · rw [hs0]; simp
    · by_cases hsn : s = n
      · rw [hsn, Nat.sub_self]; simp
      · have hZ1 : (Zlist.filter (fun A => isCut S A)).length = 1 := by
          have hcutAll : isCut S (fun _ => true) = true := by
            unfold isCut
            rw [Bool.and_eq_true]
            unfold subsetCard at hs
            constructor
            · have hpos : 0 < ((allFin n).filter S).length := by omega
              cases hf : (allFin n).filter S with
              | nil => rw [hf] at hpos; simp at hpos
              | cons x _ =>
                have hx := List.mem_filter.mp (hf ▸ List.Mem.head _)
                exact List.any_eq_true.mpr ⟨x, hx.1, by simp [hx.2]⟩
            · have hcompl : ((allFin n).filter (fun x => !S x)).length = n - s := by
                have h1 : ∀ {α : Type} (l : List α) (p : α → Bool),
                    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
                  intro α l p
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    simp only [List.filter_cons, List.length_cons]
                    cases p x <;> simp <;> omega
                have := h1 (allFin n) S
                have hlen : (allFin n).length = n := List.length_finRange
                omega
              have hpos : 0 < ((allFin n).filter (fun x => !S x)).length := by omega
              cases hf : (allFin n).filter (fun x => !S x) with
              | nil => rw [hf] at hpos; simp at hpos
              | cons x _ =>
                have hx := List.mem_filter.mp (hf ▸ List.Mem.head _)
                exact List.any_eq_true.mpr ⟨x, hx.1, by simp [hx.2]⟩
          simp [Zlist, hcutAll]
        rw [hZ1, Nat.one_mul]
        have h4eq : 2 * s * (n - s) * 2 = 4 * s * (n - s) := by
          calc 2 * s * (n - s) * 2 = (2 * 2) * s * (n - s) := by ac_rfl
            _ = 4 * s * (n - s) := rfl
        rw [h4eq]
        by_cases heven : n % 2 = 0
        · simp only [b, heven, ↓reduceIte]
          have hdiff : (n : Int) * (n : Int) - 4 * (s : Int) * ((n - s : Nat) : Int) =
              ((n : Int) - 2 * (s : Int)) * ((n : Int) - 2 * (s : Int)) := by
            have hns : ((n - s : Nat) : Int) = (n : Int) - (s : Int) := by omega
            rw [hns, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
            have a1 : (n : Int) * (2 * (s : Int)) = 2 * (s : Int) * (n : Int) := by ac_rfl
            have a2 : 2 * (s : Int) * (2 * (s : Int)) = 4 * (s : Int) * (s : Int) := by ac_rfl
            have a3 : 4 * (s : Int) * (n : Int) = 2 * (2 * (s : Int) * (n : Int)) := by
              calc 4 * (s : Int) * (n : Int) = (2 * 2) * (s : Int) * (n : Int) := rfl
                _ = 2 * (2 * (s : Int) * (n : Int)) := by ac_rfl
            rw [a1, a2, a3]; omega
          have hnn : (0 : Int) ≤ ((n : Int) - 2 * (s : Int)) * ((n : Int) - 2 * (s : Int)) := by
            by_cases h : 0 ≤ (n : Int) - 2 * (s : Int)
            · exact Int.mul_nonneg h h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          have hleI : 4 * (s : Int) * ((n - s : Nat) : Int) ≤ (n : Int) * (n : Int) := by omega
          have hleN : ((4 * s * (n - s) : Nat) : Int) ≤ ((n * n : Nat) : Int) := by
            simp only [Int.natCast_mul]; exact hleI
          exact Int.ofNat_le.mp hleN
        · simp only [b, heven, ↓reduceIte]
          have hge1 : (1 : Int) ≤ ((n : Int) - 2 * (s : Int)) * ((n : Int) - 2 * (s : Int)) := by
            by_cases h : 1 ≤ (n : Int) - 2 * (s : Int)
            · exact Int.le_trans (by omega : (1 : Int) ≤ 1 * 1) (Int.mul_le_mul h h (by omega) (by omega))
            · have hle : (n : Int) - 2 * (s : Int) ≤ -1 := by omega
              have hpos : 1 ≤ -((n : Int) - 2 * (s : Int)) := by omega
              have hmul := Int.mul_le_mul hpos hpos (by omega) (by omega)
              rw [Int.neg_mul_neg] at hmul
              omega
          have hdiff : ((n - 1 : Nat) : Int) * ((n + 1 : Nat) : Int) - 4 * (s : Int) * ((n - s : Nat) : Int) =
              ((n : Int) - 2 * (s : Int)) * ((n : Int) - 2 * (s : Int)) - 1 := by
            have hns : ((n - s : Nat) : Int) = (n : Int) - (s : Int) := by omega
            have hn1 : ((n - 1 : Nat) : Int) = (n : Int) - 1 := by omega
            have hnp1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
            rw [hns, hn1, hnp1, Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one,
                Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
            have a1 : (n : Int) * (2 * (s : Int)) = 2 * (s : Int) * (n : Int) := by ac_rfl
            have a2 : 2 * (s : Int) * (2 * (s : Int)) = 4 * (s : Int) * (s : Int) := by ac_rfl
            have a3 : 4 * (s : Int) * (n : Int) = 2 * (2 * (s : Int) * (n : Int)) := by
              calc 4 * (s : Int) * (n : Int) = (2 * 2) * (s : Int) * (n : Int) := rfl
                _ = 2 * (2 * (s : Int) * (n : Int)) := by ac_rfl
            rw [a1, a2, a3]; omega
          have hleI : 4 * (s : Int) * ((n - s : Nat) : Int) ≤ ((n - 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by omega
          have hleN : ((4 * s * (n - s) : Nat) : Int) ≤ (((n - 1) * (n + 1) : Nat) : Int) := by
            simp only [Int.natCast_mul]; exact hleI
          exact Int.ofNat_le.mp hleN
  have hmain := distortion_lb_of_cut_ratio discreteDiversity phi c1 c2 hdist Ylist Zlist 2 b hcut
  have hYsum : Q.eqv (listSumQ (Ylist.map discreteDiversity)) (Q.ofNat (n * (n - 1))) := by
    have hall1 : ∀ q ∈ Ylist.map discreteDiversity, q = Q.ofNat 1 := by
      intro q hq
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
      unfold allOrderedPairs at hp
      obtain ⟨a, _, hp'⟩ := List.mem_flatMap.mp hp
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hp'
      have hne : a ≠ b' := of_decide_eq_true (List.mem_filter.mp hb').2
      exact discrete_pair_eq_one hne
    have h := listSumQ_all_one (Ylist.map discreteDiversity) hall1
    have hlen : (Ylist.map discreteDiversity).length = n * (n - 1) := by
      rw [List.length_map, List.length_map, allOrderedPairs_length]
    rw [hlen] at h
    exact h
  have hZsum : Q.eqv (listSumQ (Zlist.map discreteDiversity)) (Q.ofNat 1) := by
    simp only [Zlist, List.map_cons, List.map_nil, listSumQ, discrete_full_eq_one hn]
    simp only [Q.eqv, Q.add, Q.ofNat]; decide
  have hLHS : Q.eqv (Q.mul (Q.ofNat 2) (listSumQ (Ylist.map discreteDiversity)))
      (Q.ofNat (2 * (n * (n - 1)))) :=
    Q.eqv_trans (Q.mul_eqv_mul_left hYsum) (Q.ofNat_mul_eqv 2 (n * (n - 1)))
  have hRHS : Q.eqv (Q.mul (Q.ofNat b) (listSumQ (Zlist.map discreteDiversity))) (Q.ofNat b) := by
    refine Q.eqv_trans (Q.mul_eqv_mul_left hZsum) ?_
    simp only [Q.eqv, Q.mul, Q.ofNat, Nat.mul_one, Int.natCast_one, Int.mul_one]
  have hbound : Q.le (Q.ofNat (2 * (n * (n - 1)))) (Q.mul (Q.mul c1 c2) (Q.ofNat b)) :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm hLHS))
      (Q.le_trans hmain (Q.le_of_eqv (Q.mul_eqv_mul_left hRHS)))
  simp only [Q.le, Q.mkFrac, Q.mul, Q.ofNat, Nat.mul_one, Int.natCast_one, Int.mul_one,
    Int.natCast_mul] at hbound ⊢
  by_cases heven : n % 2 = 0
  · simp only [optNum, optDen, b, heven, ↓reduceIte] at hbound ⊢
    -- hbound: 2 * (n * (n - 1)) * (c1.den * c2.den) ≤ c1.num * c2.num * (n * n)
    -- goal:   (2 * (n - 1)) * (c1.den * c2.den) ≤ c1.num * c2.num * n
    have hn_pos : (0 : Int) < (n : Int) := by omega
    have h1 : (((2 * (n - 1) : Nat) : Int) * ((c1.den : Int) * (c2.den : Int))) * (n : Int) =
        ((2 : Nat) : Int) * ((n : Int) * ((n - 1 : Nat) : Int)) * ((c1.den : Int) * (c2.den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have h2 : (c1.num * c2.num * (n : Int)) * (n : Int) = c1.num * c2.num * ((n : Int) * (n : Int)) := by ac_rfl
    exact Int.le_of_mul_le_mul_right (h1.symm ▸ h2.symm ▸ hbound) hn_pos
  · simp only [optNum, optDen, b, heven, ↓reduceIte] at hbound ⊢
    -- hbound: 2 * (n * (n - 1)) * (c1.den * c2.den) ≤ c1.num * c2.num * ((n - 1) * (n + 1))
    -- goal:   (2 * n) * (c1.den * c2.den) ≤ c1.num * c2.num * (n + 1)
    have hn1_pos : (0 : Int) < ((n - 1 : Nat) : Int) := by omega
    have h1 : (((2 * n : Nat) : Int) * ((c1.den : Int) * (c2.den : Int))) * ((n - 1 : Nat) : Int) =
        ((2 : Nat) : Int) * ((n : Int) * ((n - 1 : Nat) : Int)) * ((c1.den : Int) * (c2.den : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have h2 : (c1.num * c2.num * ((n + 1 : Nat) : Int)) * ((n - 1 : Nat) : Int) =
        c1.num * c2.num * (((n - 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) := by ac_rfl
    exact Int.le_of_mul_le_mul_right (h1.symm ▸ h2.symm ▸ hbound) hn1_pos

end Form20633

/-! ## Section 6: Sharp Omega(k) Lower Bound for k-Uniform Hypergraph Steiner Diversities (Affine Plane F_p^2) -/

namespace Form20633

/-! ### 6.1 Prime Arithmetic and Modular Inverse -/

def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem natPrime_coprime {p a : Nat} (hp : NatPrime p) (ha0 : 0 < a) (hap : a < p) :
    Nat.gcd a p = 1 := by
  have hdvd : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
  cases hp.2 (Nat.gcd a p) hdvd with
  | inl h1 => exact h1
  | inr h2 =>
    have hle : Nat.gcd a p ≤ a := Nat.le_of_dvd ha0 (Nat.gcd_dvd_left a p)
    omega

theorem natPrime_dvd_mul {p a b : Nat} (hp : NatPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  cases hp.2 (Nat.gcd p a) hdvd with
  | inr h2 =>
    left
    rw [← h2]
    exact Nat.gcd_dvd_right p a
  | inl h1 =>
    right
    exact Nat.Coprime.dvd_of_dvd_mul_left h1 h

theorem natPrime_mod_mul_eq_zero {p a b : Nat} (hp : NatPrime p)
    (ha : a < p) (hb : b < p) (h : (a * b) % p = 0) : a = 0 ∨ b = 0 := by
  have hdvd : p ∣ a * b := Nat.dvd_of_mod_eq_zero h
  cases natPrime_dvd_mul hp hdvd with
  | inl hpa =>
    left
    by_cases ha0 : a = 0
    · exact ha0
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hpa; omega
  | inr hpb =>
    right
    by_cases hb0 : b = 0
    · exact hb0
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hpb; omega

def egcd : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q := b / (a + 1)
    let (x, y) := egcd r (a + 1)
    (y - (q : Int) * x, x)
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.zero_lt_succ a)

theorem egcd_spec (a b : Nat) :
    (egcd a b).1 * (a : Int) + (egcd a b).2 * (b : Int) = (Nat.gcd a b : Int) := by
  match a with
  | 0 => simp [egcd, Nat.gcd_zero_left]
  | a + 1 =>
    unfold egcd
    dsimp only
    have ih := egcd_spec (b % (a + 1)) (a + 1)
    rw [Nat.gcd_rec]
    have hdiv : ((b % (a + 1) : Nat) : Int) = (b : Int) - ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := by
      have h1 := Nat.div_add_mod b (a + 1)
      have h2 := congrArg (fun z : Nat => (z : Int)) h1
      rw [Int.natCast_add, Int.natCast_mul] at h2
      have hcomm : ((a + 1 : Nat) : Int) * ((b / (a + 1) : Nat) : Int) =
          ((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int) := Int.mul_comm _ _
      omega
    rw [← ih, hdiv, Int.sub_mul, Int.mul_sub]
    have h1 : (egcd (b % (a + 1)) (a + 1)).1 * (((b / (a + 1) : Nat) : Int) * ((a + 1 : Nat) : Int)) =
        ((b / (a + 1) : Nat) : Int) * (egcd (b % (a + 1)) (a + 1)).1 * ((a + 1 : Nat) : Int) := by ac_rfl
    omega
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.zero_lt_succ a)

theorem natPrime_exists_inv {p a : Nat} (hp : NatPrime p) (ha0 : 0 < a) (hap : a < p) :
    ∃ inv : Nat, inv < p ∧ (a * inv) % p = 1 := by
  have hgcd : Nat.gcd a p = 1 := natPrime_coprime hp ha0 hap
  have hbez := egcd_spec a p
  rw [hgcd] at hbez
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let x := (egcd a p).1
  let y := (egcd a p).2
  have hbez' : x * (a : Int) + y * (p : Int) = 1 := hbez
  let r : Int := x % (p : Int)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr_lt : r < (p : Int) := Int.emod_lt_of_pos x hp_pos
  let inv : Nat := Int.toNat r
  have hinv_lt : inv < p := by omega
  have hinv_int : (inv : Int) = r := by omega
  refine ⟨inv, hinv_lt, ?_⟩
  have hmod : ((a : Int) * (inv : Int)) % (p : Int) = 1 := by
    rw [hinv_int]
    have h1 : ((a : Int) * (x % (p : Int))) % (p : Int) = ((a : Int) * x) % (p : Int) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a : Int) * x = 1 + (p : Int) * (-y) := by
      have hcomm : (a : Int) * x = x * (a : Int) := Int.mul_comm _ _
      have hcomm2 : (p : Int) * (-y) = -(y * (p : Int)) := by rw [Int.mul_neg, Int.mul_comm]
      omega
    rw [h2, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
  have hcast : (((a * inv) % p : Nat) : Int) = ((a : Int) * (inv : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  omega

/-! ### 6.2 Affine Plane F_p^2: Points, Lines, Parabolas, and Incidence Identities -/

def ptX (p : Nat) (v : Fin (p * p)) : Nat := v.val / p
def ptY (p : Nat) (v : Fin (p * p)) : Nat := v.val % p

theorem ptX_lt {p : Nat} (_hp : 0 < p) (v : Fin (p * p)) : ptX p v < p := by
  unfold ptX
  exact Nat.div_lt_of_lt_mul v.isLt

theorem ptY_lt {p : Nat} (hp : 0 < p) (v : Fin (p * p)) : ptY p v < p :=
  Nat.mod_lt v.val hp

def mkPt {p : Nat} (x y : Fin p) : Fin (p * p) :=
  ⟨x.val * p + y.val, by
    have hx : x.val + 1 ≤ p := x.isLt
    have h1 : (x.val + 1) * p ≤ p * p := Nat.mul_le_mul_right p hx
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem ptX_mkPt {p : Nat} (x y : Fin p) : ptX p (mkPt x y) = x.val := by
  unfold ptX mkPt
  dsimp only
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le x.val) x.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt y.isLt, Nat.zero_add]

theorem ptY_mkPt {p : Nat} (x y : Fin p) : ptY p (mkPt x y) = y.val := by
  unfold ptY mkPt
  dsimp only
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]

theorem mkPt_ptXY {p : Nat} (hp : 0 < p) (v : Fin (p * p)) :
    mkPt ⟨ptX p v, ptX_lt hp v⟩ ⟨ptY p v, ptY_lt hp v⟩ = v := by
  apply Fin.ext
  unfold mkPt ptX ptY
  dsimp only
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v.val p

theorem mkPt_inj {p : Nat} {x1 y1 x2 y2 : Fin p} (h : mkPt x1 y1 = mkPt x2 y2) :
    x1 = x2 ∧ y1 = y2 := by
  have hx := congrArg (ptX p) h
  have hy := congrArg (ptY p) h
  rw [ptX_mkPt, ptX_mkPt] at hx
  rw [ptY_mkPt, ptY_mkPt] at hy
  exact ⟨Fin.ext hx, Fin.ext hy⟩

abbrev LineIdx (p : Nat) := (Fin p × Fin p) ⊕ Fin p

def allLines (p : Nat) : List (LineIdx p) :=
  ((allFin p).flatMap (fun m => (allFin p).map (fun b => Sum.inl (m, b)))) ++
  ((allFin p).map Sum.inr)

theorem allLines_length (p : Nat) : (allLines p).length = p * (p + 1) := by
  unfold allLines
  rw [List.length_append, List.length_map]
  have hflat : ((allFin p).flatMap (fun m => (allFin p).map (fun b => Sum.inl (m, b) : Fin p → LineIdx p))).length =
      p * p := by
    have hgen : ∀ (l : List (Fin p)),
        (l.flatMap (fun m => (allFin p).map (fun b => Sum.inl (m, b) : Fin p → LineIdx p))).length = l.length * p := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
        unfold allFin; rw [List.length_finRange, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hgen (allFin p)]
    unfold allFin; rw [List.length_finRange]
  rw [hflat]
  unfold allFin; rw [List.length_finRange, Nat.mul_add, Nat.mul_one]

theorem mem_allLines {p : Nat} (l : LineIdx p) : l ∈ allLines p := by
  unfold allLines
  cases l with
  | inl mb =>
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨mb.1, mem_allFin mb.1, List.mem_map.mpr ⟨mb.2, mem_allFin mb.2, rfl⟩⟩
  | inr c =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨c, mem_allFin c, rfl⟩

theorem allLines_nodup (p : Nat) : (allLines p).Nodup := by
  unfold allLines
  have hndFin : (allFin p).Nodup := List.nodup_finRange p
  have hnd1 : ((allFin p).flatMap (fun m => (allFin p).map (fun b => Sum.inl (m, b) : Fin p → LineIdx p))).Nodup := by
    have hgen : ∀ (l : List (Fin p)), l.Nodup →
        (l.flatMap (fun m => (allFin p).map (fun b => Sum.inl (m, b) : Fin p → LineIdx p))).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons m ms ih =>
        rw [List.flatMap_cons]
        have hm_not : m ∉ ms := (List.nodup_cons.mp hl).1
        have hms : ms.Nodup := (List.nodup_cons.mp hl).2
        apply List.nodup_append.mpr
        refine ⟨?_, ih hms, ?_⟩
        · exact hndFin.map (f := fun b => (Sum.inl (m, b) : LineIdx p)) (fun _ _ h hEq => h (by cases hEq; rfl))
        · intro x hx y hy hxy
          subst hxy
          obtain ⟨b1, _, rfl⟩ := List.mem_map.mp hx
          obtain ⟨m2, hm2, hy'⟩ := List.mem_flatMap.mp hy
          obtain ⟨b2, _, hEq⟩ := List.mem_map.mp hy'
          cases hEq
          exact hm_not hm2
    exact hgen (allFin p) hndFin
  have hnd2 : ((allFin p).map (Sum.inr : Fin p → LineIdx p)).Nodup :=
    hndFin.map (f := (Sum.inr : Fin p → LineIdx p)) (fun _ _ h hEq => h (by cases hEq; rfl))
  apply List.nodup_append.mpr
  refine ⟨hnd1, hnd2, ?_⟩
  intro x hx y hy hxy
  subst hxy
  obtain ⟨m, _, hx'⟩ := List.mem_flatMap.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx'
  obtain ⟨c, _, hEq⟩ := List.mem_map.mp hy
  cases hEq

def lineSet {p : Nat} (l : LineIdx p) (v : Fin (p * p)) : Bool :=
  match l with
  | Sum.inl (m, b) => decide (ptY p v = (m.val * ptX p v + b.val) % p)
  | Sum.inr c => decide (ptX p v = c.val)

theorem lineSet_card {p : Nat} (hp : 0 < p) (l : LineIdx p) :
    subsetCard (lineSet l) = p := by
  unfold subsetCard
  have hnd : ((allFin (p * p)).filter (lineSet l)).Nodup := (List.nodup_finRange (p * p)).filter _
  have hlen : (allFin p).length = p := List.length_finRange
  cases l with
  | inl mb =>
    rcases mb with ⟨m, b⟩
    have hle1 : (allFin p).length ≤ ((allFin (p * p)).filter (lineSet (Sum.inl (m, b)))).length := by
      apply length_filter_le_of_inj
        (fun x : Fin p => mkPt x ⟨(m.val * x.val + b.val) % p, Nat.mod_lt _ hp⟩)
      · exact List.nodup_finRange p
      · intro x _
        apply List.mem_filter.mpr
        refine ⟨mem_allFin _, ?_⟩
        unfold lineSet
        rw [ptX_mkPt, ptY_mkPt]; simp
      · intro x1 _ x2 _ h
        exact (mkPt_inj h).1
    have hle2 : ((allFin (p * p)).filter (lineSet (Sum.inl (m, b)))).length ≤ (allFin p).length := by
      apply length_filter_le_of_inj (fun v : Fin (p * p) => (⟨ptX p v, ptX_lt hp v⟩ : Fin p))
      · exact hnd
      · intro v _; exact mem_allFin _
      · intro v1 hv1 v2 hv2 hx
        have hx' : ptX p v1 = ptX p v2 := congrArg Fin.val hx
        have h1 : ptY p v1 = (m.val * ptX p v1 + b.val) % p :=
          of_decide_eq_true (List.mem_filter.mp hv1).2
        have h2 : ptY p v2 = (m.val * ptX p v2 + b.val) % p :=
          of_decide_eq_true (List.mem_filter.mp hv2).2
        have hy' : ptY p v1 = ptY p v2 := by rw [h1, h2, hx']
        rw [← mkPt_ptXY hp v1, ← mkPt_ptXY hp v2]
        congr 1 <;> exact Fin.ext (by assumption)
    omega
  | inr c =>
    have hle1 : (allFin p).length ≤ ((allFin (p * p)).filter (lineSet (Sum.inr c))).length := by
      apply length_filter_le_of_inj (fun y : Fin p => mkPt c y)
      · exact List.nodup_finRange p
      · intro y _
        apply List.mem_filter.mpr
        refine ⟨mem_allFin _, ?_⟩
        unfold lineSet
        rw [ptX_mkPt]; simp
      · intro y1 _ y2 _ h
        exact (mkPt_inj h).2
    have hle2 : ((allFin (p * p)).filter (lineSet (Sum.inr c))).length ≤ (allFin p).length := by
      apply length_filter_le_of_inj (fun v : Fin (p * p) => (⟨ptY p v, ptY_lt hp v⟩ : Fin p))
      · exact hnd
      · intro v _; exact mem_allFin _
      · intro v1 hv1 v2 hv2 hy
        have hy' : ptY p v1 = ptY p v2 := congrArg Fin.val hy
        have h1 : ptX p v1 = c.val := of_decide_eq_true (List.mem_filter.mp hv1).2
        have h2 : ptX p v2 = c.val := of_decide_eq_true (List.mem_filter.mp hv2).2
        have hx' : ptX p v1 = ptX p v2 := by rw [h1, h2]
        rw [← mkPt_ptXY hp v1, ← mkPt_ptXY hp v2]
        congr 1 <;> exact Fin.ext (by assumption)
    omega

theorem lines_through_point {p : Nat} (hp : 0 < p) (v : Fin (p * p)) :
    ((allLines p).filter (fun l => lineSet l v)).length = p + 1 := by
  have hnd : ((allLines p).filter (fun l => lineSet l v)).Nodup := (allLines_nodup p).filter _
  -- Bijection with (Fin p) ⊕ Unit: slope m gives unique b = (y + p - (m*x)%p) % p, plus vertical line x.
  let f : Fin p ⊕ Unit → LineIdx p := fun s =>
    match s with
    | Sum.inl m =>
      let bVal := (ptY p v + p - (m.val * ptX p v) % p) % p
      Sum.inl (m, ⟨bVal, Nat.mod_lt _ hp⟩)
    | Sum.inr () => Sum.inr ⟨ptX p v, ptX_lt hp v⟩
  let g : LineIdx p → Fin p ⊕ Unit := fun l =>
    match l with
    | Sum.inl (m, _) => Sum.inl m
    | Sum.inr _ => Sum.inr ()
  let dom : List (Fin p ⊕ Unit) := (allFin p).map Sum.inl ++ [Sum.inr ()]
  have hdom_len : dom.length = p + 1 := by
    simp only [dom, List.length_append, List.length_map, List.length_singleton]
    unfold allFin; rw [List.length_finRange]
  have hdom_nd : dom.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_finRange p).map (f := (Sum.inl : Fin p → Fin p ⊕ Unit)) (fun _ _ h hEq => h (by cases hEq; rfl)),
      List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    cases List.mem_singleton.mp hy
  have hle1 : p + 1 ≤ ((allLines p).filter (fun l => lineSet l v)).length := by
    rw [← hdom_len]
    apply length_filter_le_of_inj f dom _ hdom_nd
    · intro s _
      apply List.mem_filter.mpr
      refine ⟨mem_allLines _, ?_⟩
      cases s with
      | inl m =>
        unfold f lineSet; dsimp only
        rw [decide_eq_true_iff]
        have hy : ptY p v < p := ptY_lt hp v
        have hmx : (m.val * ptX p v) % p < p := Nat.mod_lt _ hp
        have h1 : (m.val * ptX p v + (ptY p v + p - (m.val * ptX p v) % p) % p) % p =
            ((m.val * ptX p v) % p + (ptY p v + p - (m.val * ptX p v) % p)) % p := by
          rw [Nat.add_mod, Nat.mod_mod]; conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have h2 : (m.val * ptX p v) % p + (ptY p v + p - (m.val * ptX p v) % p) = ptY p v + p := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      | inr u => cases u; unfold f lineSet; simp
    · intro s1 _ s2 _ h
      cases s1 <;> cases s2 <;> simp [f] at h
      · exact congrArg Sum.inl h.1
      · rfl
  have hle2 : ((allLines p).filter (fun l => lineSet l v)).length ≤ p + 1 := by
    rw [← hdom_len]
    apply length_filter_le_of_inj g _ dom hnd
    · intro l _
      cases l with
      | inl mb => exact List.mem_append_left _ (List.mem_map.mpr ⟨mb.1, mem_allFin mb.1, rfl⟩)
      | inr _ => exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · intro l1 hl1 l2 hl2 hg
      have h1 := (List.mem_filter.mp hl1).2
      have h2 := (List.mem_filter.mp hl2).2
      cases l1 with
      | inl mb1 =>
        cases l2 with
        | inr _ => simp [g] at hg
        | inl mb2 =>
          rcases mb1 with ⟨m1, b1⟩; rcases mb2 with ⟨m2, b2⟩
          simp [g] at hg; subst hg
          unfold lineSet at h1 h2
          have e1 : ptY p v = (m1.val * ptX p v + b1.val) % p := of_decide_eq_true h1
          have e2 : ptY p v = (m1.val * ptX p v + b2.val) % p := of_decide_eq_true h2
          have hb_eq : b1.val = b2.val := by
            have hmod : (m1.val * ptX p v + b1.val) % p = (m1.val * ptX p v + b2.val) % p := by omega
            have hdiff : ((b1.val : Int) - (b2.val : Int)) % (p : Int) = 0 := by
              have hc1 : (((m1.val * ptX p v + b1.val) % p : Nat) : Int) =
                  (((m1.val * ptX p v + b2.val) % p : Nat) : Int) := congrArg Nat.cast hmod
              rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add] at hc1
              have hsub := congrArg (fun z => (z - ((m1.val * ptX p v : Nat) : Int) - (b2.val : Int)) % (p : Int)) hc1
              -- Direct modular cancellation:
              have hdiv : (p : Int) ∣ (((m1.val * ptX p v : Nat) : Int) + (b1.val : Int)) -
                  (((m1.val * ptX p v : Nat) : Int) + (b2.val : Int)) :=
                Int.dvd_of_emod_eq_zero (by
                  rw [Int.sub_emod, hc1, Int.sub_self, Int.zero_emod])
              have hsimp : (((m1.val * ptX p v : Nat) : Int) + (b1.val : Int)) -
                  (((m1.val * ptX p v : Nat) : Int) + (b2.val : Int)) = (b1.val : Int) - (b2.val : Int) := by omega
              rw [hsimp] at hdiv
              exact Int.emod_eq_zero_of_dvd hdiv
            have hb1 : b1.val < p := b1.isLt
            have hb2 : b2.val < p := b2.isLt
            have hdiv2 : (p : Int) ∣ (b1.val : Int) - (b2.val : Int) := Int.dvd_of_emod_eq_zero hdiff
            obtain ⟨k, hk⟩ := hdiv2
            by_cases hk0 : k = 0
            · subst hk0; omega
            · by_cases hkpos : 1 ≤ k
              · have := Int.mul_le_mul_of_nonneg_left hkpos (by omega : (0 : Int) ≤ (p : Int))
                rw [Int.mul_one] at this
                omega
              · have hkneg : k ≤ -1 := by omega
                have : (p : Int) * k ≤ -(p : Int) := by
                  have := Int.mul_le_mul_of_nonneg_left hkneg (by omega : (0 : Int) ≤ (p : Int))
                  omega
                omega
          exact congrArg Sum.inl (congrArg (Prod.mk m1) (Fin.ext hb_eq))
      | inr c1 =>
        cases l2 with
        | inl _ => simp [g] at hg
        | inr c2 =>
          unfold lineSet at h1 h2
          have e1 : ptX p v = c1.val := of_decide_eq_true h1
          have e2 : ptX p v = c2.val := of_decide_eq_true h2
          exact congrArg Sum.inr (Fin.ext (by omega))
  omega

theorem unique_line_through_pair {p : Nat} (hp : NatPrime p) {u v : Fin (p * p)} (hne : u ≠ v) :
    ((allLines p).filter (fun l => lineSet l u && lineSet l v)).length = 1 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hnd : ((allLines p).filter (fun l => lineSet l u && lineSet l v)).Nodup := (allLines_nodup p).filter _
  -- First show existence of a line l0 containing u and v
  have hex : ∃ l0 : LineIdx p, lineSet l0 u = true ∧ lineSet l0 v = true := by
    by_cases hx : ptX p u = ptX p v
    · refine ⟨Sum.inr ⟨ptX p u, ptX_lt hp0 u⟩, ?_, ?_⟩
      · unfold lineSet; simp
      · unfold lineSet; simp [hx]
    · -- Non-vertical: dx = (x_v + p - x_u) % p ∈ (0, p), dy = (y_v + p - y_u) % p
      let dx := (ptX p v + p - ptX p u) % p
      have hxu : ptX p u < p := ptX_lt hp0 u
      have hxv : ptX p v < p := ptX_lt hp0 v
      have hyu : ptY p u < p := ptY_lt hp0 u
      have hyv : ptY p v < p := ptY_lt hp0 v
      have hdx_pos : 0 < dx := by
        by_cases hlt : ptX p u < ptX p v
        · have : ptX p v + p - ptX p u = (ptX p v - ptX p u) + p := by omega
          simp only [dx, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : ptX p v - ptX p u < p)]; omega
        · have hgt : ptX p v < ptX p u := by omega
          simp only [dx, Nat.mod_eq_of_lt (by omega : ptX p v + p - ptX p u < p)]; omega
      have hdx_lt : dx < p := Nat.mod_lt _ hp0
      obtain ⟨inv, _, hinv⟩ := natPrime_exists_inv hp hdx_pos hdx_lt
      let dy := (ptY p v + p - ptY p u) % p
      let mVal := (dy * inv) % p
      let bVal := (ptY p u + p - (mVal * ptX p u) % p) % p
      refine ⟨Sum.inl (⟨mVal, Nat.mod_lt _ hp0⟩, ⟨bVal, Nat.mod_lt _ hp0⟩), ?_, ?_⟩
      · unfold lineSet; dsimp only; rw [decide_eq_true_iff]
        have h1 : (mVal * ptX p u + bVal) % p =
            ((mVal * ptX p u) % p + (ptY p u + p - (mVal * ptX p u) % p)) % p := by
          simp only [bVal]; rw [Nat.add_mod, Nat.mod_mod]
          conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have hmx : (mVal * ptX p u) % p < p := Nat.mod_lt _ hp0
        have h2 : (mVal * ptX p u) % p + (ptY p u + p - (mVal * ptX p u) % p) = ptY p u + p := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hyu]
      · unfold lineSet; dsimp only; rw [decide_eq_true_iff]
        have hm_dx : (mVal * dx) % p = dy := by
          have h1 : (mVal * dx) % p = ((dy * inv) * dx) % p := by
            simp only [mVal]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          rw [h1]
          have h2 : dy * inv * dx = dy * (dx * inv) := by ac_rfl
          rw [h2, Nat.mul_mod, hinv, Nat.mul_one, Nat.mod_mod]
          exact Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)
        have hmodI : (((mVal * ptX p v + bVal) % p : Nat) : Int) = (ptY p v : Int) := by
          have hbI : ((bVal : Int) + (mVal : Int) * (ptX p u : Int)) % (p : Int) = (ptY p u : Int) := by
            have h1 : (mVal * ptX p u + bVal) % p = ptY p u := by
              have s1 : (mVal * ptX p u + bVal) % p =
                  ((mVal * ptX p u) % p + (ptY p u + p - (mVal * ptX p u) % p)) % p := by
                simp only [bVal]; rw [Nat.add_mod, Nat.mod_mod]
                conv => rhs; rw [Nat.add_mod, Nat.mod_mod]
              rw [s1]
              have hmx : (mVal * ptX p u) % p < p := Nat.mod_lt _ hp0
              have s2 : (mVal * ptX p u) % p + (ptY p u + p - (mVal * ptX p u) % p) = ptY p u + p := by omega
              rw [s2, Nat.add_mod_right, Nat.mod_eq_of_lt hyu]
            have hc := congrArg (fun z : Nat => (z : Int)) h1
            rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul] at hc
            rw [Int.add_comm]; exact hc
          have hdxI : (dx : Int) % (p : Int) = ((ptX p v : Int) - (ptX p u : Int)) % (p : Int) := by
            simp only [dx]
            rw [Int.natCast_emod, Int.emod_emod]
            have hsub : ((ptX p v + p - ptX p u : Nat) : Int) = ((ptX p v : Int) - (ptX p u : Int)) + (p : Int) := by omega
            rw [hsub, Int.add_emod_right]
          have hdyI : (dy : Int) % (p : Int) = ((ptY p v : Int) - (ptY p u : Int)) % (p : Int) := by
            simp only [dy]
            rw [Int.natCast_emod, Int.emod_emod]
            have hsub : ((ptY p v + p - ptY p u : Nat) : Int) = ((ptY p v : Int) - (ptY p u : Int)) + (p : Int) := by omega
            rw [hsub, Int.add_emod_right]
          have hmdxI : ((mVal : Int) * ((ptX p v : Int) - (ptX p u : Int))) % (p : Int) =
              ((ptY p v : Int) - (ptY p u : Int)) % (p : Int) := by
            have hdy_lt : dy < p := Nat.mod_lt _ hp0
            have hdy_mod : (dy : Int) % (p : Int) = (dy : Int) := Int.emod_eq_of_lt (by omega) (by omega)
            have hcast_mdx : ((mVal : Int) * (dx : Int)) % (p : Int) = (((mVal * dx) % p : Nat) : Int) := by
              exact (Int.natCast_mul mVal dx ▸ (Int.natCast_emod (mVal * dx) p).symm)
            calc ((mVal : Int) * ((ptX p v : Int) - (ptX p u : Int))) % (p : Int)
                = ((mVal : Int) % (p : Int) * (((ptX p v : Int) - (ptX p u : Int)) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
              _ = ((mVal : Int) % (p : Int) * ((dx : Int) % (p : Int))) % (p : Int) := by rw [← hdxI]
              _ = ((mVal : Int) * (dx : Int)) % (p : Int) := (Int.mul_emod _ _ _).symm
              _ = (((mVal * dx) % p : Nat) : Int) := hcast_mdx
              _ = (dy : Int) := by rw [hm_dx]
              _ = (dy : Int) % (p : Int) := hdy_mod.symm
              _ = ((ptY p v : Int) - (ptY p u : Int)) % (p : Int) := hdyI
          rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul]
          have hrearr : (mVal : Int) * (ptX p v : Int) + (bVal : Int) =
              (mVal : Int) * ((ptX p v : Int) - (ptX p u : Int)) + ((bVal : Int) + (mVal : Int) * (ptX p u : Int)) := by
            rw [Int.mul_sub]; omega
          rw [hrearr, Int.add_emod, hmdxI, hbI]
          have hcancel : (((ptY p v : Int) - (ptY p u : Int)) % (p : Int) + (ptY p u : Int)) % (p : Int) =
              ((ptY p v : Int) - (ptY p u : Int) + (ptY p u : Int)) % (p : Int) := by
            rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
          rw [hcancel]
          have hsimp : (ptY p v : Int) - (ptY p u : Int) + (ptY p u : Int) = (ptY p v : Int) := by omega
          rw [hsimp]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        omega
  -- Now show uniqueness: any two lines containing both u and v are equal
  have huniq : ∀ l1 l2 : LineIdx p,
      lineSet l1 u = true → lineSet l1 v = true →
      lineSet l2 u = true → lineSet l2 v = true → l1 = l2 := by
    intro l1 l2 h1u h1v h2u h2v
    cases l1 with
    | inr c1 =>
      cases l2 with
      | inr c2 =>
        unfold lineSet at h1u h2u
        have e1 := of_decide_eq_true h1u
        have e2 := of_decide_eq_true h2u
        exact congrArg Sum.inr (Fin.ext (by omega))
      | inl mb2 =>
        rcases mb2 with ⟨m2, b2⟩
        unfold lineSet at h1u h1v h2u h2v
        have ex1 : ptX p u = c1.val := of_decide_eq_true h1u
        have ex2 : ptX p v = c1.val := of_decide_eq_true h1v
        have ey1 : ptY p u = (m2.val * ptX p u + b2.val) % p := of_decide_eq_true h2u
        have ey2 : ptY p v = (m2.val * ptX p v + b2.val) % p := of_decide_eq_true h2v
        exfalso; apply hne
        rw [← mkPt_ptXY hp0 u, ← mkPt_ptXY hp0 v]
        have hx_eq : ptX p u = ptX p v := by omega
        have hy_eq : ptY p u = ptY p v := by rw [ey1, ey2, hx_eq]
        congr 1
        · exact Fin.ext hx_eq
        · exact Fin.ext hy_eq
    | inl mb1 =>
      cases l2 with
      | inr c2 =>
        rcases mb1 with ⟨m1, b1⟩
        unfold lineSet at h1u h1v h2u h2v
        have ex1 : ptX p u = c2.val := of_decide_eq_true h2u
        have ex2 : ptX p v = c2.val := of_decide_eq_true h2v
        have ey1 : ptY p u = (m1.val * ptX p u + b1.val) % p := of_decide_eq_true h1u
        have ey2 : ptY p v = (m1.val * ptX p v + b1.val) % p := of_decide_eq_true h1v
        exfalso; apply hne
        rw [← mkPt_ptXY hp0 u, ← mkPt_ptXY hp0 v]
        have hx_eq : ptX p u = ptX p v := by omega
        have hy_eq : ptY p u = ptY p v := by rw [ey1, ey2, hx_eq]
        congr 1
        · exact Fin.ext hx_eq
        · exact Fin.ext hy_eq
      | inl mb2 =>
        rcases mb1 with ⟨m1, b1⟩; rcases mb2 with ⟨m2, b2⟩
        unfold lineSet at h1u h1v h2u h2v
        have e1u : ptY p u = (m1.val * ptX p u + b1.val) % p := of_decide_eq_true h1u
        have e1v : ptY p v = (m1.val * ptX p v + b1.val) % p := of_decide_eq_true h1v
        have e2u : ptY p u = (m2.val * ptX p u + b2.val) % p := of_decide_eq_true h2u
        have e2v : ptY p v = (m2.val * ptX p v + b2.val) % p := of_decide_eq_true h2v
        have hxu_ne_xv : ptX p u ≠ ptX p v := by
          intro hxeq; apply hne
          rw [← mkPt_ptXY hp0 u, ← mkPt_ptXY hp0 v]
          have hy_eq : ptY p u = ptY p v := by rw [e1u, e1v, hxeq]
          congr 1
          · exact Fin.ext hxeq
          · exact Fin.ext hy_eq
        -- Subtracting: (m1 - m2) * (x_u - x_v) ≡ 0 (mod p), so m1 = m2, then b1 = b2!
        have hm_eq : m1 = m2 := by
          have hd1 : (p : Int) ∣ ((m1.val : Int) * (ptX p u : Int) + (b1.val : Int)) -
              ((m2.val : Int) * (ptX p u : Int) + (b2.val : Int)) := by
            apply Int.dvd_of_emod_eq_zero
            have hc1 : (((m1.val * ptX p u + b1.val) % p : Nat) : Int) =
                (((m2.val * ptX p u + b2.val) % p : Nat) : Int) := congrArg Nat.cast (by omega)
            rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add,
                Int.natCast_mul, Int.natCast_mul] at hc1
            rw [Int.sub_emod, hc1, Int.sub_self, Int.zero_emod]
          have hd2 : (p : Int) ∣ ((m1.val : Int) * (ptX p v : Int) + (b1.val : Int)) -
              ((m2.val : Int) * (ptX p v : Int) + (b2.val : Int)) := by
            apply Int.dvd_of_emod_eq_zero
            have hc2 : (((m1.val * ptX p v + b1.val) % p : Nat) : Int) =
                (((m2.val * ptX p v + b2.val) % p : Nat) : Int) := congrArg Nat.cast (by omega)
            rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add,
                Int.natCast_mul, Int.natCast_mul] at hc2
            rw [Int.sub_emod, hc2, Int.sub_self, Int.zero_emod]
          have hd3 : (p : Int) ∣ ((m1.val : Int) - (m2.val : Int)) * ((ptX p u : Int) - (ptX p v : Int)) := by
            have hsub := Int.dvd_sub hd1 hd2
            have heq : (((m1.val : Int) * (ptX p u : Int) + (b1.val : Int)) -
                ((m2.val : Int) * (ptX p u : Int) + (b2.val : Int))) -
                (((m1.val : Int) * (ptX p v : Int) + (b1.val : Int)) -
                ((m2.val : Int) * (ptX p v : Int) + (b2.val : Int))) =
                ((m1.val : Int) - (m2.val : Int)) * ((ptX p u : Int) - (ptX p v : Int)) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
            exact heq ▸ hsub
          have hnat : p ∣ Int.natAbs ((m1.val : Int) - (m2.val : Int)) * Int.natAbs ((ptX p u : Int) - (ptX p v : Int)) := by
            rw [← Int.natAbs_mul]
            exact Int.ofNat_dvd_left.mp hd3
          cases natPrime_dvd_mul hp hnat with
          | inl hm =>
            have hlt : Int.natAbs ((m1.val : Int) - (m2.val : Int)) < p := by
              have := m1.isLt; have := m2.isLt; omega
            by_cases h0 : Int.natAbs ((m1.val : Int) - (m2.val : Int)) = 0
            · exact Fin.ext (by omega)
            · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hm; omega
          | inr hx =>
            have hlt : Int.natAbs ((ptX p u : Int) - (ptX p v : Int)) < p := by
              have := ptX_lt hp0 u; have := ptX_lt hp0 v; omega
            have hne0 : Int.natAbs ((ptX p u : Int) - (ptX p v : Int)) ≠ 0 := by omega
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hx; omega
        subst hm_eq
        have hb_eq : b1 = b2 := by
          have hd1 : (p : Int) ∣ (b1.val : Int) - (b2.val : Int) := by
            apply Int.dvd_of_emod_eq_zero
            have hc1 : (((m1.val * ptX p u + b1.val) % p : Nat) : Int) =
                (((m1.val * ptX p u + b2.val) % p : Nat) : Int) := congrArg Nat.cast (by omega)
            rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add] at hc1
            have hsub : (p : Int) ∣ (((m1.val * ptX p u : Nat) : Int) + (b1.val : Int)) -
                (((m1.val * ptX p u : Nat) : Int) + (b2.val : Int)) :=
              Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hc1, Int.sub_self, Int.zero_emod])
            have hsimp : (((m1.val * ptX p u : Nat) : Int) + (b1.val : Int)) -
                (((m1.val * ptX p u : Nat) : Int) + (b2.val : Int)) = (b1.val : Int) - (b2.val : Int) := by omega
            exact Int.emod_eq_zero_of_dvd (hsimp ▸ hsub)
          have hnat : p ∣ Int.natAbs ((b1.val : Int) - (b2.val : Int)) := Int.ofNat_dvd_left.mp hd1
          have hlt : Int.natAbs ((b1.val : Int) - (b2.val : Int)) < p := by
            have := b1.isLt; have := b2.isLt; omega
          by_cases h0 : Int.natAbs ((b1.val : Int) - (b2.val : Int)) = 0
          · exact Fin.ext (by omega)
          · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hnat; omega
        subst hb_eq; rfl
  obtain ⟨l0, h0u, h0v⟩ := hex
  have hmem : l0 ∈ (allLines p).filter (fun l => lineSet l u && lineSet l v) :=
    List.mem_filter.mpr ⟨mem_allLines l0, by simp [h0u, h0v]⟩
  cases hF : (allLines p).filter (fun l => lineSet l u && lineSet l v) with
  | nil => rw [hF] at hmem; nomatch hmem
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [hF] at hnd
      have hx := List.mem_filter.mp (hF ▸ List.Mem.head _)
      have hy := List.mem_filter.mp (hF ▸ List.Mem.tail _ (List.Mem.head _))
      have hxe := (Bool.and_eq_true _ _).mp hx.2
      have hye := (Bool.and_eq_true _ _).mp hy.2
      have heq : x = y := huniq x y hxe.1 hxe.2 hye.1 hye.2
      have hnot : x ∉ y :: ys := (List.nodup_cons.mp hnd).1
      rw [heq] at hnot
      exact absurd (List.Mem.head _) hnot

end Form20633

/-! ### 6.3 Parabolas, Cauchy-Schwarz, and Universal Cut-Ratio Inequality on F_p^2 -/

namespace Form20633

abbrev ParIdx (p : Nat) := Fin (p - 1) × Fin p × Fin p

def allParabolas (p : Nat) : List (ParIdx p) :=
  (allFin (p - 1)).flatMap (fun a =>
    (allFin p).flatMap (fun b =>
      (allFin p).map (fun c => (a, b, c))))

theorem allParabolas_length (p : Nat) :
    (allParabolas p).length = (p - 1) * (p * p) := by
  unfold allParabolas
  have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (k : Nat),
      (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = l.length * k := by
    intro α β l f k hk
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hk a (List.Mem.head _), ih (fun x hx => hk x (List.Mem.tail _ hx)), Nat.add_mul, Nat.one_mul, Nat.add_comm]
  rw [hflat (allFin (p - 1)) _ (p * p)]
  · unfold allFin; rw [List.length_finRange]
  · intro a _
    rw [hflat (allFin p) _ p]
    · unfold allFin; rw [List.length_finRange]
    · intro b _; rw [List.length_map]; unfold allFin; exact List.length_finRange

def parabolaSet {p : Nat} (idx : ParIdx p) (v : Fin (p * p)) : Bool :=
  let a := idx.1.val + 1
  let b := idx.2.1.val
  let c := idx.2.2.val
  let x := ptX p v
  decide (ptY p v = (a * x * x + b * x + c) % p)

theorem parabolaSet_card {p : Nat} (hp : 0 < p) (idx : ParIdx p) :
    subsetCard (parabolaSet idx) = p := by
  unfold subsetCard
  have hnd : ((allFin (p * p)).filter (parabolaSet idx)).Nodup := (List.nodup_finRange (p * p)).filter _
  have hlen : (allFin p).length = p := List.length_finRange
  let a := idx.1.val + 1
  let b := idx.2.1.val
  let c := idx.2.2.val
  have hle1 : (allFin p).length ≤ ((allFin (p * p)).filter (parabolaSet idx)).length := by
    apply length_filter_le_of_inj
      (fun x : Fin p => mkPt x ⟨(a * x.val * x.val + b * x.val + c) % p, Nat.mod_lt _ hp⟩)
    · exact List.nodup_finRange p
    · intro x _
      apply List.mem_filter.mpr
      refine ⟨mem_allFin _, ?_⟩
      unfold parabolaSet; dsimp only
      rw [ptX_mkPt, ptY_mkPt]; simp [a, b, c]
    · intro x1 _ x2 _ h; exact (mkPt_inj h).1
  have hle2 : ((allFin (p * p)).filter (parabolaSet idx)).length ≤ (allFin p).length := by
    apply length_filter_le_of_inj (fun v : Fin (p * p) => (⟨ptX p v, ptX_lt hp v⟩ : Fin p))
    · exact hnd
    · intro v _; exact mem_allFin _
    · intro v1 hv1 v2 hv2 hx
      have hx' : ptX p v1 = ptX p v2 := congrArg Fin.val hx
      have h1 : ptY p v1 = (a * ptX p v1 * ptX p v1 + b * ptX p v1 + c) % p :=
        of_decide_eq_true (List.mem_filter.mp hv1).2
      have h2 : ptY p v2 = (a * ptX p v2 * ptX p v2 + b * ptX p v2 + c) % p :=
        of_decide_eq_true (List.mem_filter.mp hv2).2
      have hy' : ptY p v1 = ptY p v2 := by rw [h1, h2, hx']
      rw [← mkPt_ptXY hp v1, ← mkPt_ptXY hp v2]
      have hxF : (⟨ptX p v1, ptX_lt hp v1⟩ : Fin p) = ⟨ptX p v2, ptX_lt hp v2⟩ := Fin.ext hx'
      have hyF : (⟨ptY p v1, ptY_lt hp v1⟩ : Fin p) = ⟨ptY p v2, ptY_lt hp v2⟩ := Fin.ext hy'
      rw [hxF, hyF]
  omega

theorem parabolas_through_point_le {p : Nat} (_hp : 0 < p) (v : Fin (p * p)) :
    ((allParabolas p).filter (fun idx => parabolaSet idx v)).length ≤ (p - 1) * p := by
  unfold allParabolas
  rw [length_filter_flatMap]
  have hinner : ∀ a : Fin (p - 1),
      (((allFin p).flatMap (fun b => (allFin p).map (fun c => (a, b, c)))).filter
        (fun idx => parabolaSet idx v)).length ≤ p := by
    intro a
    rw [length_filter_flatMap]
    have hb : ∀ b : Fin p,
        (((allFin p).map (fun c => (a, b, c))).filter (fun idx => parabolaSet idx v)).length ≤ 1 := by
      intro b
      rw [List.filter_map, List.length_map]
      have hnd : ((allFin p).filter (fun c => parabolaSet (a, b, c) v)).Nodup :=
        (List.nodup_finRange p).filter _
      change ((allFin p).filter (fun c => parabolaSet (a, b, c) v)).length ≤ 1
      cases hF : (allFin p).filter (fun c => parabolaSet (a, b, c) v) with
      | nil => exact Nat.zero_le 1
      | cons c1 cs =>
        cases cs with
        | nil => exact Nat.le_refl 1
        | cons c2 cs' =>
          exfalso
          rw [hF] at hnd
          have hm1 : c1 ∈ (allFin p).filter (fun c => parabolaSet (a, b, c) v) := hF ▸ List.Mem.head _
          have hm2 : c2 ∈ (allFin p).filter (fun c => parabolaSet (a, b, c) v) := hF ▸ List.Mem.tail _ (List.Mem.head _)
          have hc1 : ptY p v = ((a.val + 1) * ptX p v * ptX p v + b.val * ptX p v + c1.val) % p :=
            of_decide_eq_true (List.mem_filter.mp hm1).2
          have hc2 : ptY p v = ((a.val + 1) * ptX p v * ptX p v + b.val * ptX p v + c2.val) % p :=
            of_decide_eq_true (List.mem_filter.mp hm2).2
          have hdiv : (p : Int) ∣ (c1.val : Int) - (c2.val : Int) := by
            let base : Nat := (a.val + 1) * ptX p v * ptX p v + b.val * ptX p v
            have hmod : (base + c1.val) % p = (base + c2.val) % p := by
              change ((a.val + 1) * ptX p v * ptX p v + b.val * ptX p v + c1.val) % p =
                ((a.val + 1) * ptX p v * ptX p v + b.val * ptX p v + c2.val) % p
              omega
            have hcast : ((base : Int) + (c1.val : Int)) % (p : Int) = ((base : Int) + (c2.val : Int)) % (p : Int) := by
              rw [← Int.natCast_add, ← Int.natCast_add, ← Int.natCast_emod, ← Int.natCast_emod, hmod]
            have hd : (p : Int) ∣ ((base : Int) + (c1.val : Int)) - ((base : Int) + (c2.val : Int)) :=
              Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hcast, Int.sub_self, Int.zero_emod])
            have hsimp : ((base : Int) + (c1.val : Int)) - ((base : Int) + (c2.val : Int)) =
                (c1.val : Int) - (c2.val : Int) := by omega
            exact hsimp ▸ hd
          have hnat : p ∣ Int.natAbs ((c1.val : Int) - (c2.val : Int)) := Int.ofNat_dvd_left.mp hdiv
          have hlt : Int.natAbs ((c1.val : Int) - (c2.val : Int)) < p := by
            have := c1.isLt; have := c2.isLt; omega
          have heq : c1 = c2 := by
            by_cases h0 : Int.natAbs ((c1.val : Int) - (c2.val : Int)) = 0
            · exact Fin.ext (by omega)
            · have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hnat; omega
          have hnot : c1 ∉ c2 :: cs' := (List.nodup_cons.mp hnd).1
          rw [heq] at hnot
          exact hnot (List.Mem.head _)
    have hsum := list_sum_map_le _ (fun _ => 1) (allFin p) (fun b _ => hb b)
    have hones : ((allFin p).map (fun _ => 1)).sum = p := by
      have h1 : ∀ (l : List (Fin p)), (l.map (fun _ => 1)).sum = l.length := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
      rw [h1 (allFin p)]; unfold allFin; exact List.length_finRange
    exact Nat.le_trans hsum (Nat.le_of_eq hones)
  have hsum := list_sum_map_le _ (fun _ => p) (allFin (p - 1)) (fun a _ => hinner a)
  have hconst : ((allFin (p - 1)).map (fun _ => p)).sum = (p - 1) * p := by
    have h1 : ∀ (l : List (Fin (p - 1))), (l.map (fun _ => p)).sum = l.length * p := by
      intro l; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih, Nat.add_mul]; omega
    rw [h1 (allFin (p - 1))]; unfold allFin; rw [List.length_finRange]
  exact Nat.le_trans hsum (Nat.le_of_eq hconst)

theorem parabola_line_inter_le_two {p : Nat} (hp : NatPrime p) (idx : ParIdx p) (l : LineIdx p) :
    ((allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v)).length ≤ 2 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hnd : ((allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v)).Nodup :=
    (List.nodup_finRange (p * p)).filter _
  cases hF : (allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v) with
  | nil => exact Nat.zero_le 2
  | cons v1 r1 =>
    cases r1 with
    | nil => exact Nat.le_succ 1
    | cons v2 r2 =>
      cases r2 with
      | nil => exact Nat.le_refl 2
      | cons v3 r3 =>
        exfalso
        rw [hF] at hnd
        have hm1 : v1 ∈ (allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v) := hF ▸ List.Mem.head _
        have hm2 : v2 ∈ (allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v) := hF ▸ List.Mem.tail _ (List.Mem.head _)
        have hm3 : v3 ∈ (allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v) := hF ▸ List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        have hv1 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hm1).2
        have hv2 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hm2).2
        have hv3 := (Bool.and_eq_true _ _).mp (List.mem_filter.mp hm3).2
        have hne12 : v1 ≠ v2 := by
          intro h; subst h; exact (List.nodup_cons.mp hnd).1 (List.Mem.head _)
        have hne13 : v1 ≠ v3 := by
          intro h; subst h; exact (List.nodup_cons.mp hnd).1 (List.Mem.tail _ (List.Mem.head _))
        have hne23 : v2 ≠ v3 := by
          intro h; subst h; exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (List.Mem.head _)
        let a := idx.1.val + 1
        let b := idx.2.1.val
        let c := idx.2.2.val
        have ha0 : 0 < a := Nat.zero_lt_succ _
        have hap : a < p := by have := idx.1.isLt; have := hp.1; omega
        have hp1 : ptY p v1 = (a * ptX p v1 * ptX p v1 + b * ptX p v1 + c) % p := of_decide_eq_true hv1.1
        have hp2 : ptY p v2 = (a * ptX p v2 * ptX p v2 + b * ptX p v2 + c) % p := of_decide_eq_true hv2.1
        have hp3 : ptY p v3 = (a * ptX p v3 * ptX p v3 + b * ptX p v3 + c) % p := of_decide_eq_true hv3.1
        have hxne12 : ptX p v1 ≠ ptX p v2 := by
          intro h; apply hne12
          rw [← mkPt_ptXY hp0 v1, ← mkPt_ptXY hp0 v2]
          have hy : ptY p v1 = ptY p v2 := by rw [hp1, hp2, h]
          congr 1; exact Fin.ext h; exact Fin.ext hy
        have hxne13 : ptX p v1 ≠ ptX p v3 := by
          intro h; apply hne13
          rw [← mkPt_ptXY hp0 v1, ← mkPt_ptXY hp0 v3]
          have hy : ptY p v1 = ptY p v3 := by rw [hp1, hp3, h]
          congr 1; exact Fin.ext h; exact Fin.ext hy
        have hxne23 : ptX p v2 ≠ ptX p v3 := by
          intro h; apply hne23
          rw [← mkPt_ptXY hp0 v2, ← mkPt_ptXY hp0 v3]
          have hy : ptY p v2 = ptY p v3 := by rw [hp2, hp3, h]
          congr 1; exact Fin.ext h; exact Fin.ext hy
        cases l with
        | inr x0 =>
          have hl1 : ptX p v1 = x0.val := of_decide_eq_true hv1.2
          have hl2 : ptX p v2 = x0.val := of_decide_eq_true hv2.2
          exact hxne12 (by omega)
        | inl md =>
          rcases md with ⟨m, d⟩
          have hl1 : ptY p v1 = (m.val * ptX p v1 + d.val) % p := of_decide_eq_true hv1.2
          have hl2 : ptY p v2 = (m.val * ptX p v2 + d.val) % p := of_decide_eq_true hv2.2
          have hl3 : ptY p v3 = (m.val * ptX p v3 + d.val) % p := of_decide_eq_true hv3.2
          -- Let f(x) = a*x^2 + (b - m)*x + (c - d) ≡ 0 (mod p) for x1, x2, x3
          have hroot : ∀ v : Fin (p * p),
              ptY p v = (a * ptX p v * ptX p v + b * ptX p v + c) % p →
              ptY p v = (m.val * ptX p v + d.val) % p →
              (p : Int) ∣ (a : Int) * (ptX p v : Int) * (ptX p v : Int) +
                ((b : Int) - (m.val : Int)) * (ptX p v : Int) + ((c : Int) - (d.val : Int)) := by
            intro v hpar hlin
            have hmod : (a * ptX p v * ptX p v + b * ptX p v + c) % p = (m.val * ptX p v + d.val) % p := by omega
            have hcast := congrArg (fun z : Nat => (z : Int)) hmod
            rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_add, Int.natCast_add, Int.natCast_add,
                Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at hcast
            have hd : (p : Int) ∣ ((a : Int) * (ptX p v : Int) * (ptX p v : Int) + (b : Int) * (ptX p v : Int) + (c : Int)) -
                ((m.val : Int) * (ptX p v : Int) + (d.val : Int)) :=
              Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hcast, Int.sub_self, Int.zero_emod])
            have hsimp : ((a : Int) * (ptX p v : Int) * (ptX p v : Int) + (b : Int) * (ptX p v : Int) + (c : Int)) -
                ((m.val : Int) * (ptX p v : Int) + (d.val : Int)) =
                (a : Int) * (ptX p v : Int) * (ptX p v : Int) +
                ((b : Int) - (m.val : Int)) * (ptX p v : Int) + ((c : Int) - (d.val : Int)) := by
              rw [Int.sub_mul]; omega
            exact hsimp ▸ hd
          have hr1 := hroot v1 hp1 hl1
          have hr2 := hroot v2 hp2 hl2
          have hr3 := hroot v3 hp3 hl3
          -- Cancel (x2 - x1) from f(x2) - f(x1)
          have hlin12 : (p : Int) ∣ (a : Int) * ((ptX p v2 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int)) := by
            have hdiff := Int.dvd_sub hr2 hr1
            have hfac : ((a : Int) * (ptX p v2 : Int) * (ptX p v2 : Int) +
                ((b : Int) - (m.val : Int)) * (ptX p v2 : Int) + ((c : Int) - (d.val : Int))) -
                ((a : Int) * (ptX p v1 : Int) * (ptX p v1 : Int) +
                ((b : Int) - (m.val : Int)) * (ptX p v1 : Int) + ((c : Int) - (d.val : Int))) =
                ((ptX p v2 : Int) - (ptX p v1 : Int)) *
                ((a : Int) * ((ptX p v2 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int))) := by
              simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
              have s1 : (ptX p v2 : Int) * ((a : Int) * (ptX p v2 : Int)) = (a : Int) * (ptX p v2 : Int) * (ptX p v2 : Int) := by ac_rfl
              have s2 : (ptX p v1 : Int) * ((a : Int) * (ptX p v1 : Int)) = (a : Int) * (ptX p v1 : Int) * (ptX p v1 : Int) := by ac_rfl
              have s3 : (ptX p v2 : Int) * ((a : Int) * (ptX p v1 : Int)) = (ptX p v1 : Int) * ((a : Int) * (ptX p v2 : Int)) := by ac_rfl
              have s4 : (ptX p v2 : Int) * (b : Int) = (b : Int) * (ptX p v2 : Int) := by ac_rfl
              have s5 : (ptX p v2 : Int) * (m.val : Int) = (m.val : Int) * (ptX p v2 : Int) := by ac_rfl
              have s6 : (ptX p v1 : Int) * (b : Int) = (b : Int) * (ptX p v1 : Int) := by ac_rfl
              have s7 : (ptX p v1 : Int) * (m.val : Int) = (m.val : Int) * (ptX p v1 : Int) := by ac_rfl
              rw [s1, s2, s3, s4, s5, s6, s7]; omega
            rw [hfac] at hdiff
            have hnat : p ∣ Int.natAbs ((ptX p v2 : Int) - (ptX p v1 : Int)) *
                Int.natAbs ((a : Int) * ((ptX p v2 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int))) := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiff
            cases natPrime_dvd_mul hp hnat with
            | inl hdx =>
              have hlt : Int.natAbs ((ptX p v2 : Int) - (ptX p v1 : Int)) < p := by
                have := ptX_lt hp0 v1; have := ptX_lt hp0 v2; omega
              have hne0 : Int.natAbs ((ptX p v2 : Int) - (ptX p v1 : Int)) ≠ 0 := by omega
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdx; omega
            | inr hrest => exact Int.ofNat_dvd_left.mpr hrest
          have hlin13 : (p : Int) ∣ (a : Int) * ((ptX p v3 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int)) := by
            have hdiff := Int.dvd_sub hr3 hr1
            have hfac : ((a : Int) * (ptX p v3 : Int) * (ptX p v3 : Int) +
                ((b : Int) - (m.val : Int)) * (ptX p v3 : Int) + ((c : Int) - (d.val : Int))) -
                ((a : Int) * (ptX p v1 : Int) * (ptX p v1 : Int) +
                ((b : Int) - (m.val : Int)) * (ptX p v1 : Int) + ((c : Int) - (d.val : Int))) =
                ((ptX p v3 : Int) - (ptX p v1 : Int)) *
                ((a : Int) * ((ptX p v3 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int))) := by
              simp only [Int.mul_add, Int.sub_mul, Int.mul_sub]
              have s1 : (ptX p v3 : Int) * ((a : Int) * (ptX p v3 : Int)) = (a : Int) * (ptX p v3 : Int) * (ptX p v3 : Int) := by ac_rfl
              have s2 : (ptX p v1 : Int) * ((a : Int) * (ptX p v1 : Int)) = (a : Int) * (ptX p v1 : Int) * (ptX p v1 : Int) := by ac_rfl
              have s3 : (ptX p v3 : Int) * ((a : Int) * (ptX p v1 : Int)) = (ptX p v1 : Int) * ((a : Int) * (ptX p v3 : Int)) := by ac_rfl
              have s4 : (ptX p v3 : Int) * (b : Int) = (b : Int) * (ptX p v3 : Int) := by ac_rfl
              have s5 : (ptX p v3 : Int) * (m.val : Int) = (m.val : Int) * (ptX p v3 : Int) := by ac_rfl
              have s6 : (ptX p v1 : Int) * (b : Int) = (b : Int) * (ptX p v1 : Int) := by ac_rfl
              have s7 : (ptX p v1 : Int) * (m.val : Int) = (m.val : Int) * (ptX p v1 : Int) := by ac_rfl
              rw [s1, s2, s3, s4, s5, s6, s7]; omega
            rw [hfac] at hdiff
            have hnat : p ∣ Int.natAbs ((ptX p v3 : Int) - (ptX p v1 : Int)) *
                Int.natAbs ((a : Int) * ((ptX p v3 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int))) := by
              rw [← Int.natAbs_mul]; exact Int.ofNat_dvd_left.mp hdiff
            cases natPrime_dvd_mul hp hnat with
            | inl hdx =>
              have hlt : Int.natAbs ((ptX p v3 : Int) - (ptX p v1 : Int)) < p := by
                have := ptX_lt hp0 v1; have := ptX_lt hp0 v3; omega
              have hne0 : Int.natAbs ((ptX p v3 : Int) - (ptX p v1 : Int)) ≠ 0 := by omega
              have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdx; omega
            | inr hrest => exact Int.ofNat_dvd_left.mpr hrest
          -- Subtract: a * (x3 - x2) ≡ 0 (mod p)
          have hfin := Int.dvd_sub hlin13 hlin12
          have hsimp : ((a : Int) * ((ptX p v3 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int))) -
              ((a : Int) * ((ptX p v2 : Int) + (ptX p v1 : Int)) + ((b : Int) - (m.val : Int))) =
              (a : Int) * ((ptX p v3 : Int) - (ptX p v2 : Int)) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_sub]; omega
          rw [hsimp] at hfin
          have hnat : p ∣ a * Int.natAbs ((ptX p v3 : Int) - (ptX p v2 : Int)) := by
            have : Int.natAbs ((a : Int) * ((ptX p v3 : Int) - (ptX p v2 : Int))) =
                a * Int.natAbs ((ptX p v3 : Int) - (ptX p v2 : Int)) := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
            rw [← this]; exact Int.ofNat_dvd_left.mp hfin
          cases natPrime_dvd_mul hp hnat with
          | inl ha_dvd =>
            have := Nat.le_of_dvd ha0 ha_dvd; omega
          | inr hdx =>
            have hlt : Int.natAbs ((ptX p v3 : Int) - (ptX p v2 : Int)) < p := by
              have := ptX_lt hp0 v2; have := ptX_lt hp0 v3; omega
            have hne0 : Int.natAbs ((ptX p v3 : Int) - (ptX p v2 : Int)) ≠ 0 := by omega
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdx; omega

/-! Cauchy-Schwarz on `List Nat` -/

theorem cauchy_schwarz_nat : ∀ (l : List Nat),
    l.sum * l.sum ≤ l.length * (l.map (fun x => x * x)).sum
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := cauchy_schwarz_nat xs
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    -- (x + S)^2 = x^2 + 2*x*S + S^2 ≤ (1 + k)*(x^2 + Q) = x^2 + k*x^2 + Q + k*Q
    -- Suffices: 2*x*S ≤ k*x^2 + Q, which follows from ∑_{y ∈ xs} (x - y)^2 ≥ 0!
    have hcross : 2 * x * xs.sum ≤ xs.length * (x * x) + (xs.map (fun y => y * y)).sum := by
      clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.sum_cons, List.length_cons, List.map_cons]
        have hxy : 2 * x * y ≤ x * x + y * y := by
          have hsq : (0 : Int) ≤ ((x : Int) - (y : Int)) * ((x : Int) - (y : Int)) := by
            by_cases h : 0 ≤ (x : Int) - (y : Int)
            · exact Int.mul_nonneg h h
            · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at hsq
          have hcomm : (y : Int) * (x : Int) = (x : Int) * (y : Int) := Int.mul_comm _ _
          have h2xy : ((2 : Nat) : Int) * (x : Int) * (y : Int) = (x : Int) * (y : Int) + (x : Int) * (y : Int) := by
            calc ((2 : Nat) : Int) * (x : Int) * (y : Int) = 2 * ((x : Int) * (y : Int)) := by ac_rfl
              _ = (x : Int) * (y : Int) + (x : Int) * (y : Int) := Int.two_mul _
          have hleI : ((2 * x * y : Nat) : Int) ≤ ((x * x + y * y : Nat) : Int) := by
            simp only [Int.natCast_add, Int.natCast_mul]; omega
          exact Int.ofNat_le.mp hleI
        rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
        omega
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have hcomm : xs.sum * x = x * xs.sum := Nat.mul_comm _ _
    have h2 : x * xs.sum + x * xs.sum = 2 * x * xs.sum := by
      calc x * xs.sum + x * xs.sum = 2 * (x * xs.sum) := (Nat.two_mul _).symm
        _ = 2 * x * xs.sum := by ac_rfl
    omega

/-! Incidence sums and universal cut-ratio bound on F_p^2 -/

def lineHitCount {p : Nat} (S : Fin (p * p) → Bool) (l : LineIdx p) : Nat :=
  ((allFin (p * p)).filter (fun v => S v && lineSet l v)).length

theorem sum_lineHitCount {p : Nat} (hp : 0 < p) (S : Fin (p * p) → Bool) :
    ((allLines p).map (lineHitCount S)).sum = subsetCard S * (p + 1) := by
  unfold lineHitCount subsetCard
  rw [sum_map_filter_swap (fun l v => S v && lineSet l v) (allLines p) (allFin (p * p))]
  have hterm : ∀ v : Fin (p * p),
      ((allLines p).filter (fun l => S v && lineSet l v)).length =
      if S v then p + 1 else 0 := by
    intro v
    cases hSv : S v
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro _ _; simp
    · simp only [Bool.true_and, ↓reduceIte]
      exact lines_through_point hp v
  have hmap : (allFin (p * p)).map (fun v => ((allLines p).filter (fun l => S v && lineSet l v)).length) =
      (allFin (p * p)).map (fun v => if S v then p + 1 else 0) :=
    List.map_congr_left (fun v _ => hterm v)
  rw [hmap]
  have hsum_ite : ∀ (l : List (Fin (p * p))),
      (l.map (fun v => if S v then p + 1 else 0)).sum = (l.filter S).length * (p + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases S x <;> simp [ih, Nat.add_mul]; omega
  exact hsum_ite (allFin (p * p))

theorem sum_lineHitCount_pairs {p : Nat} (hp : NatPrime p) (S : Fin (p * p) → Bool) :
    ((allLines p).map (fun l => lineHitCount S l * (lineHitCount S l - 1))).sum =
    subsetCard S * (subsetCard S - 1) := by
  -- Double count ordered pairs (u, v) in S x S with u ≠ v against lines l containing both u and v
  let Spairs := ((allFin (p * p)).filter S).flatMap (fun u =>
    (((allFin (p * p)).filter S).filter (fun v => decide (u ≠ v))).map (fun v => (u, v)))
  have hSpairs_len : Spairs.length = subsetCard S * (subsetCard S - 1) := by
    unfold Spairs subsetCard
    let pts := (allFin (p * p)).filter S
    change (pts.flatMap (fun u => (pts.filter (fun v => decide (u ≠ v))).map (fun v => (u, v)))).length =
      pts.length * (pts.length - 1)
    have hnd : pts.Nodup := (List.nodup_finRange (p * p)).filter _
    have hflat : ∀ (l : List (Fin (p * p))), (∀ u ∈ l, u ∈ pts) →
        (l.flatMap (fun u => (pts.filter (fun v => decide (u ≠ v))).map (fun v => (u, v)))).length =
        l.length * (pts.length - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons u us ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        have hu : u ∈ pts := hl u (List.Mem.head _)
        have hsplit : (pts.filter (fun v => decide (u ≠ v))).length +
            (pts.filter (fun v => !decide (u ≠ v))).length = pts.length := by
          have h1 : ∀ (ls : List (Fin (p * p))) (q : Fin (p * p) → Bool),
              (ls.filter q).length + (ls.filter (fun x => !q x)).length = ls.length := by
            intro ls q; induction ls with | nil => rfl | cons x xs ihx => simp only [List.filter_cons, List.length_cons]; cases q x <;> simp <;> omega
          exact h1 pts _
        have heq1 : (pts.filter (fun v => !decide (u ≠ v))).length = 1 := by
          have hmem : u ∈ pts.filter (fun v => !decide (u ≠ v)) :=
            List.mem_filter.mpr ⟨hu, by simp⟩
          have hndF : (pts.filter (fun v => !decide (u ≠ v))).Nodup := hnd.filter _
          cases hF : pts.filter (fun v => !decide (u ≠ v)) with
          | nil => rw [hF] at hmem; nomatch hmem
          | cons x xs =>
            cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso; rw [hF] at hndF
              have hx := (List.mem_filter.mp (hF ▸ List.Mem.head _)).2
              have hy := (List.mem_filter.mp (hF ▸ List.Mem.tail _ (List.Mem.head _))).2
              have hxu : x = u := by by_cases h : u = x; exact h.symm; simp [h] at hx
              have hyu : y = u := by by_cases h : u = y; exact h.symm; simp [h] at hy
              have hnot : x ∉ y :: ys := (List.nodup_cons.mp hndF).1
              rw [hxu, ← hyu] at hnot
              exact hnot (List.Mem.head _)
        have hpos : 0 < pts.length := List.length_pos_of_mem hu
        rw [ih (fun x hx => hl x (List.Mem.tail _ hx)), Nat.add_mul, Nat.one_mul]
        omega
    exact hflat pts (fun _ h => h)
  -- Swap sum: ∑_{l} |{pair ∈ Spairs : l contains pair}| = ∑_{pair ∈ Spairs} |{l : l contains pair}| = Spairs.length
  have hRHS : (Spairs.map (fun pr => ((allLines p).filter (fun l => lineSet l pr.1 && lineSet l pr.2)).length)).sum =
      Spairs.length := by
    have hall1 : ∀ pr ∈ Spairs, ((allLines p).filter (fun l => lineSet l pr.1 && lineSet l pr.2)).length = 1 := by
      intro pr hpr
      unfold Spairs at hpr
      obtain ⟨u, _, hpr'⟩ := List.mem_flatMap.mp hpr
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hpr'
      have hne : u ≠ v := of_decide_eq_true (List.mem_filter.mp hv).2
      exact unique_line_through_pair hp hne
    have hmap : Spairs.map (fun pr => ((allLines p).filter (fun l => lineSet l pr.1 && lineSet l pr.2)).length) =
        Spairs.map (fun _ => 1) := List.map_congr_left hall1
    rw [hmap]
    have h1 : ∀ (l : List (Fin (p * p) × Fin (p * p))), (l.map (fun _ => 1)).sum = l.length := by
      intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]; omega
    exact h1 Spairs
  have hLHS : ∀ l : LineIdx p,
      (Spairs.filter (fun pr => lineSet l pr.1 && lineSet l pr.2)).length =
      lineHitCount S l * (lineHitCount S l - 1) := by
    intro l
    unfold Spairs lineHitCount
    rw [length_filter_flatMap]
    let Lpts := (allFin (p * p)).filter (fun v => S v && lineSet l v)
    have hndL : Lpts.Nodup := (List.nodup_finRange (p * p)).filter _
    have hinner : ∀ u ∈ (allFin (p * p)).filter S,
        ((((allFin (p * p)).filter S).filter (fun v => decide (u ≠ v))).map (fun v => (u, v))
          |>.filter (fun pr => lineSet l pr.1 && lineSet l pr.2)).length =
        if lineSet l u then Lpts.length - 1 else 0 := by
      intro u hu
      rw [List.filter_map, List.length_map, List.filter_filter]
      cases hlu : lineSet l u
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.length_eq_zero_iff.mpr
        apply List.filter_eq_nil_iff.mpr
        intro v _; simp [hlu]
      · simp only [↓reduceIte]
        have huS : S u = true := (List.mem_filter.mp hu).2
        have huL : u ∈ Lpts := List.mem_filter.mpr ⟨mem_allFin u, by simp [huS, hlu]⟩
        have hfilt : ((allFin (p * p)).filter S).filter (fun x =>
            ((fun pr => lineSet l pr.1 && lineSet l pr.2) ∘ fun v => (u, v)) x && decide (u ≠ x)) =
            Lpts.filter (fun v => decide (u ≠ v)) := by
          unfold Lpts
          rw [List.filter_filter, List.filter_filter]
          apply List.filter_congr
          intro v _
          dsimp only [Function.comp_apply]
          rw [hlu, Bool.true_and]
          cases S v <;> cases lineSet l v <;> cases decide (u ≠ v) <;> rfl
        rw [hfilt]
        have hsplit : (Lpts.filter (fun v => decide (u ≠ v))).length +
            (Lpts.filter (fun v => !decide (u ≠ v))).length = Lpts.length := by
          have h1 : ∀ (ls : List (Fin (p * p))) (q : Fin (p * p) → Bool),
              (ls.filter q).length + (ls.filter (fun x => !q x)).length = ls.length := by
            intro ls q; induction ls with | nil => rfl | cons x xs ihx => simp only [List.filter_cons, List.length_cons]; cases q x <;> simp <;> omega
          exact h1 Lpts _
        have heq1 : (Lpts.filter (fun v => !decide (u ≠ v))).length = 1 := by
          have hmem : u ∈ Lpts.filter (fun v => !decide (u ≠ v)) := List.mem_filter.mpr ⟨huL, by simp⟩
          have hndF : (Lpts.filter (fun v => !decide (u ≠ v))).Nodup := hndL.filter _
          cases hF : Lpts.filter (fun v => !decide (u ≠ v)) with
          | nil => rw [hF] at hmem; nomatch hmem
          | cons x xs =>
            cases xs with
            | nil => rfl
            | cons y ys =>
              exfalso; rw [hF] at hndF
              have hx := (List.mem_filter.mp (hF ▸ List.Mem.head _)).2
              have hy := (List.mem_filter.mp (hF ▸ List.Mem.tail _ (List.Mem.head _))).2
              have hxu : x = u := by by_cases h : u = x; exact h.symm; simp [h] at hx
              have hyu : y = u := by by_cases h : u = y; exact h.symm; simp [h] at hy
              have hnot : x ∉ y :: ys := (List.nodup_cons.mp hndF).1
              rw [hxu, ← hyu] at hnot
              exact hnot (List.Mem.head _)
        have hpos : 0 < Lpts.length := List.length_pos_of_mem huL
        omega
    rw [List.map_congr_left hinner]
    have hsum_ite : ∀ (ls : List (Fin (p * p))),
        (ls.map (fun u => if lineSet l u then Lpts.length - 1 else 0)).sum =
        (ls.filter (lineSet l)).length * (Lpts.length - 1) := by
      intro ls
      induction ls with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases lineSet l x <;> simp [ih, Nat.add_mul]; omega
    rw [hsum_ite]
    have hfilt_eq : (((allFin (p * p)).filter S).filter (lineSet l)).length = Lpts.length := by
      unfold Lpts
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro v _; exact Bool.and_comm _ _
    rw [hfilt_eq]
  have hswap := sum_map_filter_swap (fun l pr => lineSet l pr.1 && lineSet l pr.2) (allLines p) Spairs
  rw [hRHS, hSpairs_len] at hswap
  rw [← hswap]
  congr 1
  exact List.map_congr_left (fun l _ => (hLHS l).symm)

theorem isCut_not_eq {n : Nat} (S A : Fin n → Bool) :
    isCut (fun x => !S x) A = isCut S A := by
  unfold isCut
  have h1 : (allFin n).any (fun x => A x && !(!S x)) = (allFin n).any (fun x => A x && S x) := by
    congr 1; funext x; cases S x <;> rfl
  rw [h1, Bool.and_comm]

theorem length_filter_le_of_imp {α : Type} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = true → q a = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [List.filter_cons]
    have ih := length_filter_le_of_imp p q as (fun x hx => h x (List.Mem.tail _ hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases q a <;> simp <;> omega
    · have hq : q a = true := h a (List.Mem.head _) hp
      simp only [hq, ↓reduceIte, List.length_cons]
      omega

theorem length_filter_le_sum_map {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ (l : List α), (∀ a ∈ l, p a = true → 1 ≤ f a) →
      (l.filter p).length ≤ (l.map f).sum
  | [], _ => Nat.le_refl 0
  | a :: as, h => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have ih := length_filter_le_sum_map p f as (fun x hx => h x (List.Mem.tail _ hx))
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have h1 := h a (List.Mem.head _) hp
      simp only [↓reduceIte, List.length_cons]; omega

theorem lineHitCount_le_p {p : Nat} (hp : 0 < p) (S : Fin (p * p) → Bool) (l : LineIdx p) :
    lineHitCount S l ≤ p := by
  unfold lineHitCount
  have hle : ((allFin (p * p)).filter (fun v => S v && lineSet l v)).length ≤
      ((allFin (p * p)).filter (lineSet l)).length :=
    length_filter_le_of_imp _ _ _ (fun _ _ h => ((Bool.and_eq_true _ _).mp h).2)
  have hcard : ((allFin (p * p)).filter (lineSet l)).length = p := lineSet_card hp l
  omega

theorem isCut_lineSet_iff {p : Nat} (hp : 0 < p) (S : Fin (p * p) → Bool) (l : LineIdx p) :
    isCut S (lineSet l) = (decide (0 < lineHitCount S l) && decide (lineHitCount S l < p)) := by
  have hcard : ((allFin (p * p)).filter (lineSet l)).length = p := lineSet_card hp l
  have hsplit : ((allFin (p * p)).filter (fun v => lineSet l v && S v)).length +
      ((allFin (p * p)).filter (fun v => lineSet l v && !S v)).length = p := by
    have h1 : ∀ (ls : List (Fin (p * p))),
        (ls.filter (fun v => lineSet l v && S v)).length +
        (ls.filter (fun v => lineSet l v && !S v)).length =
        (ls.filter (lineSet l)).length := by
      intro ls
      induction ls with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases lineSet l x <;> cases S x <;> simp <;> omega
    rw [h1 (allFin (p * p)), hcard]
  have hhit_eq : lineHitCount S l = ((allFin (p * p)).filter (fun v => lineSet l v && S v)).length := by
    unfold lineHitCount
    congr 1; apply List.filter_congr; intro v _; exact Bool.and_comm _ _
  have hpos_iff : (allFin (p * p)).any (fun v => lineSet l v && S v) = decide (0 < lineHitCount S l) := by
    rw [hhit_eq]
    by_cases h : 0 < ((allFin (p * p)).filter (fun v => lineSet l v && S v)).length
    · rw [decide_eq_true h]
      cases hf : (allFin (p * p)).filter (fun v => lineSet l v && S v) with
      | nil => rw [hf] at h; simp at h
      | cons x _ =>
        have hx := List.mem_filter.mp (hf ▸ List.Mem.head _)
        exact List.any_eq_true.mpr ⟨x, hx.1, hx.2⟩
    · rw [decide_eq_false h]
      apply List.any_eq_false.mpr
      intro x hx
      by_cases hxt : (lineSet l x && S x) = true
      · have hmem : x ∈ (allFin (p * p)).filter (fun v => lineSet l v && S v) :=
          List.mem_filter.mpr ⟨hx, hxt⟩
        have hpos := List.length_pos_of_mem hmem
        omega
      · cases h2 : (lineSet l x && S x) <;> simp_all
  have hlt_iff : (allFin (p * p)).any (fun v => lineSet l v && !S v) = decide (lineHitCount S l < p) := by
    by_cases h : lineHitCount S l < p
    · rw [decide_eq_true h]
      have hpos : 0 < ((allFin (p * p)).filter (fun v => lineSet l v && !S v)).length := by omega
      cases hf : (allFin (p * p)).filter (fun v => lineSet l v && !S v) with
      | nil => rw [hf] at hpos; simp at hpos
      | cons x _ =>
        have hx := List.mem_filter.mp (hf ▸ List.Mem.head _)
        exact List.any_eq_true.mpr ⟨x, hx.1, hx.2⟩
    · rw [decide_eq_false h]
      have hzero : ((allFin (p * p)).filter (fun v => lineSet l v && !S v)).length = 0 := by omega
      apply List.any_eq_false.mpr
      intro x hx
      by_cases hxt : (lineSet l x && !S x) = true
      · have hmem : x ∈ (allFin (p * p)).filter (fun v => lineSet l v && !S v) :=
          List.mem_filter.mpr ⟨hx, hxt⟩
        have hpos := List.length_pos_of_mem hmem
        omega
      · cases h2 : (lineSet l x && !S x) <;> simp_all
  unfold isCut
  rw [hpos_iff, hlt_iff]

theorem affine_cut_ratio_half {p : Nat} (hp : NatPrime p) (hp3 : 3 ≤ p)
    (S : Fin (p * p) → Bool) (hs_half : 2 * subsetCard S ≤ p * p) :
    ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length * (p * (p + 1)) ≤
    2 * ((allLines p).filter (fun l => isCut S (lineSet l))).length * ((p - 1) * (p * p)) := by
  have hp0 : 0 < p := by omega
  generalize hs : subsetCard S = s at hs_half
  have hPar_le_total : ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length ≤
      (p - 1) * (p * p) := by
    have := List.length_filter_le (fun idx => isCut S (parabolaSet idx)) (allParabolas p)
    rw [allParabolas_length] at this
    exact this
  have hPar_le_s : ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length ≤
      s * ((p - 1) * p) := by
    have h1 : ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length ≤
        ((allParabolas p).map (fun idx => ((allFin (p * p)).filter (fun v => S v && parabolaSet idx v)).length)).sum := by
      apply length_filter_le_sum_map
      intro idx _ hcut
      unfold isCut at hcut
      have hany := ((Bool.and_eq_true _ _).mp hcut).1
      obtain ⟨v, hv, hvP⟩ := List.any_eq_true.mp hany
      have hmem : v ∈ (allFin (p * p)).filter (fun v => S v && parabolaSet idx v) :=
        List.mem_filter.mpr ⟨hv, by rw [Bool.and_comm]; exact hvP⟩
      exact List.length_pos_of_mem hmem
    rw [sum_map_filter_swap (fun idx v => S v && parabolaSet idx v) (allParabolas p) (allFin (p * p))] at h1
    have h2 : ((allFin (p * p)).map (fun v => ((allParabolas p).filter (fun idx => S v && parabolaSet idx v)).length)).sum ≤
        ((allFin (p * p)).map (fun v => if S v then (p - 1) * p else 0)).sum := by
      apply list_sum_map_le
      intro v _
      cases hSv : S v
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have : ((allParabolas p).filter (fun _ => false)).length = 0 := by
          apply List.length_eq_zero_iff.mpr; apply List.filter_eq_nil_iff.mpr; intro _ _; simp
        omega
      · simp only [Bool.true_and, ↓reduceIte]
        exact parabolas_through_point_le hp0 v
    have h3 : ((allFin (p * p)).map (fun v => if S v then (p - 1) * p else 0)).sum = s * ((p - 1) * p) := by
      rw [← hs]; unfold subsetCard
      have hite : ∀ (ls : List (Fin (p * p))),
          (ls.map (fun v => if S v then (p - 1) * p else 0)).sum = (ls.filter S).length * ((p - 1) * p) := by
        intro ls; induction ls with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.filter_cons]; cases S x <;> simp [ih, Nat.add_mul]; omega
      exact hite (allFin (p * p))
    omega
  -- Now lower bound cut lines Ncut
  let Clist := (allLines p).filter (fun l => decide (0 < lineHitCount S l))
  let Flist := (allLines p).filter (fun l => decide (lineHitCount S l = p))
  let Ncut := ((allLines p).filter (fun l => isCut S (lineSet l))).length
  have hC_eq : Ncut + Flist.length = Clist.length := by
    have h1 : ∀ (ls : List (LineIdx p)),
        (ls.filter (fun l => isCut S (lineSet l))).length +
        (ls.filter (fun l => decide (lineHitCount S l = p))).length =
        (ls.filter (fun l => decide (0 < lineHitCount S l))).length := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l ls' ih =>
        simp only [List.filter_cons]
        rw [isCut_lineSet_iff hp0 S l]
        have hle := lineHitCount_le_p hp0 S l
        by_cases h0 : 0 < lineHitCount S l
        · by_cases hp' : lineHitCount S l = p
          · have hnotlt : ¬(lineHitCount S l < p) := by omega
            simp only [decide_eq_true h0, decide_eq_true hp', decide_eq_false hnotlt,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
          · have hlt : lineHitCount S l < p := by omega
            simp only [decide_eq_true h0, decide_eq_false hp', decide_eq_true hlt,
              Bool.and_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
            omega
        · have hne : lineHitCount S l ≠ p := by omega
          simp only [decide_eq_false h0, decide_eq_false hne, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          omega
    exact h1 (allLines p)
  -- Sum over Clist equals sum over allLines (since dropped elements have lineHitCount = 0)
  have hsum_C : (Clist.map (lineHitCount S)).sum = s * (p + 1) := by
    have hdrop : ∀ (ls : List (LineIdx p)),
        ((ls.filter (fun l => decide (0 < lineHitCount S l))).map (lineHitCount S)).sum =
        (ls.map (lineHitCount S)).sum := by
      intro ls; induction ls with
      | nil => rfl
      | cons l ls' ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h0 : 0 < lineHitCount S l
        · simp [h0, ih]
        · have hz : lineHitCount S l = 0 := by omega
          simp [hz, ih]
    rw [hdrop (allLines p), sum_lineHitCount hp0 S, hs]
  have hsum_sq_C : (Clist.map (fun l => lineHitCount S l * lineHitCount S l)).sum = s * (p + s) := by
    have hdrop : ∀ (ls : List (LineIdx p)),
        ((ls.filter (fun l => decide (0 < lineHitCount S l))).map (fun l => lineHitCount S l * lineHitCount S l)).sum =
        (ls.map (fun l => lineHitCount S l * lineHitCount S l)).sum := by
      intro ls; induction ls with
      | nil => rfl
      | cons l ls' ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases h0 : 0 < lineHitCount S l
        · simp [h0, ih]
        · have hz : lineHitCount S l = 0 := by omega
          simp [hz, ih]
    rw [hdrop (allLines p)]
    have hsplit : ∀ (ls : List (LineIdx p)),
        (ls.map (fun l => lineHitCount S l * lineHitCount S l)).sum =
        (ls.map (fun l => lineHitCount S l * (lineHitCount S l - 1))).sum +
        (ls.map (lineHitCount S)).sum := by
      intro ls; induction ls with
      | nil => rfl
      | cons l ls' ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hsq : lineHitCount S l * lineHitCount S l =
            lineHitCount S l * (lineHitCount S l - 1) + lineHitCount S l := by
          cases lineHitCount S l with
          | zero => simp
          | succ k => simp [Nat.mul_succ]
        omega
    rw [hsplit (allLines p), sum_lineHitCount_pairs hp S, sum_lineHitCount hp0 S, hs]
    cases s with
    | zero => simp
    | succ s' =>
      simp only [Nat.add_sub_cancel]
      rw [← Nat.mul_add]
      congr 1; omega
  have hCS : (s * (p + 1)) * (s * (p + 1)) ≤ Clist.length * (s * (p + s)) := by
    have h := cauchy_schwarz_nat (Clist.map (lineHitCount S))
    rw [hsum_C, List.length_map, List.map_map] at h
    exact hsum_sq_C ▸ h
  have hF_bound : Flist.length * (p * (p - 1)) ≤ s * (s - 1) := by
    have h1 : ∀ (ls : List (LineIdx p)),
        (ls.filter (fun l => decide (lineHitCount S l = p))).length * (p * (p - 1)) ≤
        (ls.map (fun l => lineHitCount S l * (lineHitCount S l - 1))).sum := by
      intro ls; induction ls with
      | nil => simp
      | cons l ls' ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases heq : lineHitCount S l = p
        · simp only [heq, decide_true, ↓reduceIte, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        · simp only [decide_eq_false heq, Bool.false_eq_true, ↓reduceIte]; omega
    have h := h1 (allLines p)
    rw [sum_lineHitCount_pairs hp S, hs] at h
    exact h
  -- Split into s = 0, 1 ≤ s < p, p ≤ s
  by_cases hs0 : s = 0
  · subst hs0
    have hPar0 : ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length = 0 := by
      rw [Nat.zero_mul] at hPar_le_s; omega
    rw [hPar0]; simp
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs0
    have hCS_cancel : s * ((p + 1) * (p + 1)) ≤ Clist.length * (p + s) := by
      have h1 : s * (s * ((p + 1) * (p + 1))) ≤ s * (Clist.length * (p + s)) := by
        have hL : s * (s * ((p + 1) * (p + 1))) = (s * (p + 1)) * (s * (p + 1)) := by ac_rfl
        have hR : s * (Clist.length * (p + s)) = Clist.length * (s * (p + s)) := by ac_rfl
        rw [hL, hR]; exact hCS
      exact Nat.le_of_mul_le_mul_left h1 hs_pos
    by_cases hsp : s < p
    · -- Case 1: 1 ≤ s < p => Flist.length = 0, so Clist.length = Ncut
      have hF0 : Flist.length = 0 := by
        have hlt : s * (s - 1) < p * (p - 1) := by
          have h1 : s * (s - 1) ≤ (p - 1) * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
          have h2 : (p - 1) * (p - 1) < p * (p - 1) := by
            have hp1 : 0 < p - 1 := by omega
            have := Nat.mul_lt_mul_of_pos_right (by omega : p - 1 < p) hp1
            exact this
          omega
        by_cases hf : Flist.length = 0
        · exact hf
        · have hge : p * (p - 1) ≤ Flist.length * (p * (p - 1)) :=
            Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hf)
          omega
      have hCN : Clist.length = Ncut := by omega
      rw [hCN] at hCS_cancel
      have hle2p : Ncut * (p + s) ≤ Ncut * (2 * p) := Nat.mul_le_mul_left Ncut (by omega)
      have hstep : s * (p + 1) ≤ 2 * Ncut := by
        have h1 : p * (s * (p + 1)) ≤ p * (2 * Ncut) := by
          have hA : p * (s * (p + 1)) ≤ s * ((p + 1) * (p + 1)) := by
            have : p * (s * (p + 1)) = s * (p * (p + 1)) := by ac_rfl
            rw [this]
            exact Nat.mul_le_mul_left s (Nat.mul_le_mul_right (p + 1) (by omega))
          have hB : p * (2 * Ncut) = Ncut * (2 * p) := by ac_rfl
          rw [hB]; exact Nat.le_trans hA (Nat.le_trans hCS_cancel hle2p)
        exact Nat.le_of_mul_le_mul_left h1 hp0
      calc ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length * (p * (p + 1))
          ≤ (s * ((p - 1) * p)) * (p * (p + 1)) := Nat.mul_le_mul_right _ hPar_le_s
        _ = (s * (p + 1)) * ((p - 1) * (p * p)) := by ac_rfl
        _ ≤ (2 * Ncut) * ((p - 1) * (p * p)) := Nat.mul_le_mul_right _ hstep
    · -- Case 2: p ≤ s and 2 * s ≤ p * p => p * (p + 1) ≤ 2 * Ncut!
      have hps : p ≤ s := by omega
      have hNcut_lb : p * (p + 1) ≤ 2 * Ncut := by
        -- From hCS_cancel: s*(p+1)^2 ≤ (Ncut + F)*(p+s), and F*p*(p-1) ≤ s*(s-1)
        -- Multiply first by 2*p*(p-1) and second by 2*(p+s):
        have hcomb : 2 * s * (p + 1) * (p + 1) * p * (p - 1) ≤
            2 * Ncut * p * (p - 1) * (p + s) + 2 * s * (s - 1) * (p + s) := by
          have h1 := Nat.mul_le_mul_left (2 * p * (p - 1)) hCS_cancel
          have h2 := Nat.mul_le_mul_right (2 * (p + s)) hF_bound
          have h1L : 2 * p * (p - 1) * (s * ((p + 1) * (p + 1))) = 2 * s * (p + 1) * (p + 1) * p * (p - 1) := by ac_rfl
          have h1R : 2 * p * (p - 1) * (Clist.length * (p + s)) =
              2 * Ncut * p * (p - 1) * (p + s) + Flist.length * (p * (p - 1)) * (2 * (p + s)) := by
            rw [← hC_eq, Nat.add_mul, Nat.mul_add]
            congr 1 <;> ac_rfl
          have h2R : s * (s - 1) * (2 * (p + s)) = 2 * s * (s - 1) * (p + s) := by ac_rfl
          rw [h1L, h1R] at h1
          rw [h2R] at h2
          omega
        -- Using 2*s ≤ p*p: 2*s*(s-1)*(p+s) ≤ p*p*(s-1)*(p+s)
        have hF_relax : 2 * s * (s - 1) * (p + s) ≤ p * p * (s - 1) * (p + s) :=
          Nat.mul_le_mul_right (p + s) (Nat.mul_le_mul_right (s - 1) hs_half)
        -- Now prove in Int: p*(p+1) * p*(p-1)*(p+s) ≤ 2*Ncut * p*(p-1)*(p+s)
        -- Equivalently: p*(p+1)*p*(p-1)*(p+s) + p*p*(s-1)*(p+s) ≤ 2*s*(p+1)*(p+1)*p*(p-1)
        have hpoly : p * (p + 1) * p * (p - 1) * (p + s) + p * p * (s - 1) * (p + s) ≤
            2 * s * (p + 1) * (p + 1) * p * (p - 1) := by
          -- Factor out p > 0: need (p+1)*p*(p-1)*(p+s) + p*(s-1)*(p+s) ≤ 2*s*(p+1)*(p+1)*(p-1)
          -- Let Q(s) = 2*s*(p+1)^2*(p-1) - p*(p+s)*(p^2 + s - 2) in Int!
          have hQ_nonneg : (0 : Int) ≤
              2 * (s : Int) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) - 1) -
              ((p : Int) * ((p : Int) + 1) * ((p : Int) - 1) * ((p : Int) + (s : Int)) +
               (p : Int) * ((s : Int) - 1) * ((p : Int) + (s : Int))) := by
            let pi : Int := (p : Int)
            let si : Int := (s : Int)
            let Qs : Int := 2 * si * (pi + 1) * (pi + 1) * (pi - 1) -
                (pi * (pi + 1) * (pi - 1) * (pi + si) + pi * (si - 1) * (pi + si))
            have hfac_pos : (0 : Int) < 2 * (pi * pi - 2 * pi) := by
              have h1 : 3 * pi ≤ pi * pi := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            have hident : 2 * (pi * pi - 2 * pi) * Qs =
                4 * pi * (pi - 1) * (pi * pi - 2 * si) +
                pi * pi * (pi * pi * (pi - 2) + 4) * (si - pi) +
                pi * (pi * pi - 2 * pi) * (si - pi) * (pi * pi - 2 * si) := by
              have hQ_expand : Qs = -pi * (si * si) + (pi * pi * pi + pi * pi - 2) * si - pi * pi * (pi * pi - 2) := by
                dsimp only [Qs]
                simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_one, Int.neg_mul]
                have a1 : 2 * si * pi * pi * pi = 2 * (pi * pi * pi * si) := by ac_rfl
                have a2 : 2 * si * pi * pi = 2 * (pi * pi * si) := by ac_rfl
                have a3 : 2 * si * pi = 2 * (pi * si) := by ac_rfl
                have b1 : pi * pi * pi * pi = pi * pi * (pi * pi) := by ac_rfl
                have b2 : pi * si * pi = pi * pi * si := by ac_rfl
                have b3 : pi * si * si = pi * (si * si) := by ac_rfl
                have b4 : pi * pi * 2 = 2 * (pi * pi) := by ac_rfl
                have b5 : pi * pi * pi = pi * pi * pi := rfl
                rw [a1, a2, a3, b1, b2, b3, b4]
                have c1 : 2 * (pi * pi * pi * si) = pi * pi * pi * si + pi * pi * pi * si := Int.two_mul _
                have c2 : 2 * (pi * pi * si) = pi * pi * si + pi * pi * si := Int.two_mul _
                have c3 : 2 * (pi * si) = pi * si + pi * si := Int.two_mul _
                have c4 : 2 * (pi * pi) = pi * pi + pi * pi := Int.two_mul _
                rw [c1, c2, c3, c4]; omega
              rw [hQ_expand]
              simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_neg, Int.neg_mul,
                Int.mul_one]
              -- Now normalize every monomial into canonical form
              have p1 : 2 * (pi * pi) * (pi * (si * si)) = 2 * (pi * pi * pi * (si * si)) := by ac_rfl
              have p2 : 2 * (2 * pi) * (pi * (si * si)) = 4 * (pi * pi * (si * si)) := by
                calc 2 * (2 * pi) * (pi * (si * si)) = (2 * 2) * (pi * pi * (si * si)) := by ac_rfl
                  _ = 4 * (pi * pi * (si * si)) := rfl
              have p3 : pi * (pi * pi) * si * (2 * si) = 2 * (pi * pi * pi * (si * si)) := by ac_rfl
              have p4 : pi * (2 * pi) * si * (2 * si) = 4 * (pi * pi * (si * si)) := by
                calc pi * (2 * pi) * si * (2 * si) = (2 * 2) * (pi * pi * (si * si)) := by ac_rfl
                  _ = 4 * (pi * pi * (si * si)) := rfl
              have p5 : 2 * (pi * pi) * (pi * pi * pi * si) = 2 * (pi * pi * pi * pi * pi * si) := by ac_rfl
              have p6 : 2 * (pi * pi) * (pi * pi * si) = 2 * (pi * pi * pi * pi * si) := by ac_rfl
              have p7 : 2 * (pi * pi) * (2 * si) = 4 * (pi * pi * si) := by
                calc 2 * (pi * pi) * (2 * si) = (2 * 2) * (pi * pi * si) := by ac_rfl
                  _ = 4 * (pi * pi * si) := rfl
              have p8 : 2 * (2 * pi) * (pi * pi * pi * si) = 4 * (pi * pi * pi * pi * si) := by
                calc 2 * (2 * pi) * (pi * pi * pi * si) = (2 * 2) * (pi * pi * pi * pi * si) := by ac_rfl
                  _ = 4 * (pi * pi * pi * pi * si) := rfl
              have p9 : 2 * (2 * pi) * (pi * pi * si) = 4 * (pi * pi * pi * si) := by
                calc 2 * (2 * pi) * (pi * pi * si) = (2 * 2) * (pi * pi * pi * si) := by ac_rfl
                  _ = 4 * (pi * pi * pi * si) := rfl
              have p10 : 2 * (2 * pi) * (2 * si) = 8 * (pi * si) := by
                calc 2 * (2 * pi) * (2 * si) = (2 * 2 * 2) * (pi * si) := by ac_rfl
                  _ = 8 * (pi * si) := rfl
              have p11 : 2 * (pi * pi) * (pi * pi * (pi * pi)) = 2 * (pi * pi * pi * pi * pi * pi) := by ac_rfl
              have p12 : 2 * (pi * pi) * (pi * pi * 2) = 4 * (pi * pi * pi * pi) := by
                calc 2 * (pi * pi) * (pi * pi * 2) = (2 * 2) * (pi * pi * pi * pi) := by ac_rfl
                  _ = 4 * (pi * pi * pi * pi) := rfl
              have p13 : 2 * (2 * pi) * (pi * pi * (pi * pi)) = 4 * (pi * pi * pi * pi * pi) := by
                calc 2 * (2 * pi) * (pi * pi * (pi * pi)) = (2 * 2) * (pi * pi * pi * pi * pi) := by ac_rfl
                  _ = 4 * (pi * pi * pi * pi * pi) := rfl
              have p14 : 2 * (2 * pi) * (pi * pi * 2) = 8 * (pi * pi * pi) := by
                calc 2 * (2 * pi) * (pi * pi * 2) = (2 * 2 * 2) * (pi * pi * pi) := by ac_rfl
                  _ = 8 * (pi * pi * pi) := rfl
              have r1 : 4 * pi * pi * (pi * pi) = 4 * (pi * pi * pi * pi) := by ac_rfl
              have r2 : 4 * pi * (pi * pi) = 4 * (pi * pi * pi) := by ac_rfl
              have r3 : 4 * pi * pi * (2 * si) = 8 * (pi * pi * si) := by
                calc 4 * pi * pi * (2 * si) = (4 * 2) * (pi * pi * si) := by ac_rfl
                  _ = 8 * (pi * pi * si) := rfl
              have r4 : 4 * pi * (2 * si) = 8 * (pi * si) := by
                calc 4 * pi * (2 * si) = (4 * 2) * (pi * si) := by ac_rfl
                  _ = 8 * (pi * si) := rfl
              have r5 : pi * pi * (pi * pi * pi) * si = pi * pi * pi * pi * pi * si := by ac_rfl
              have r6 : pi * pi * (pi * pi * 2) * si = 2 * (pi * pi * pi * pi * si) := by ac_rfl
              have r7 : pi * pi * 4 * si = 4 * (pi * pi * si) := by ac_rfl
              have r8 : pi * pi * (pi * pi * pi) * pi = pi * pi * pi * pi * pi * pi := by ac_rfl
              have r9 : pi * pi * (pi * pi * 2) * pi = 2 * (pi * pi * pi * pi * pi) := by ac_rfl
              have r10 : pi * pi * 4 * pi = 4 * (pi * pi * pi) := by ac_rfl
              have r11 : pi * (pi * pi) * si * (pi * pi) = pi * pi * pi * pi * pi * si := by ac_rfl
              have r12 : pi * (2 * pi) * si * (pi * pi) = 2 * (pi * pi * pi * pi * si) := by ac_rfl
              have r13 : pi * (pi * pi) * pi * (pi * pi) = pi * pi * pi * pi * pi * pi := by ac_rfl
              have r14 : pi * (2 * pi) * pi * (pi * pi) = 2 * (pi * pi * pi * pi * pi) := by ac_rfl
              have r15 : pi * (pi * pi) * pi * (2 * si) = 2 * (pi * pi * pi * pi * si) := by ac_rfl
              have r16 : pi * (2 * pi) * pi * (2 * si) = 4 * (pi * pi * pi * si) := by
                calc pi * (2 * pi) * pi * (2 * si) = (2 * 2) * (pi * pi * pi * si) := by ac_rfl
                  _ = 4 * (pi * pi * pi * si) := rfl
              rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14,
                  r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16]
              omega
            have hRHS_nonneg : (0 : Int) ≤
                4 * pi * (pi - 1) * (pi * pi - 2 * si) +
                pi * pi * (pi * pi * (pi - 2) + 4) * (si - pi) +
                pi * (pi * pi - 2 * pi) * (si - pi) * (pi * pi - 2 * si) := by
              have h1 : 0 ≤ pi * pi - 2 * si := by
                have hle : ((2 * s : Nat) : Int) ≤ ((p * p : Nat) : Int) := Int.ofNat_le.mpr hs_half
                simp only [Int.natCast_mul] at hle
                change ((2 : Nat) : Int) * si ≤ pi * pi at hle
                omega
              have h2 : 0 ≤ si - pi := by omega
              have h3 : 0 ≤ pi - 2 := by omega
              have h4 : 0 ≤ pi * pi := Int.mul_nonneg (by omega) (by omega)
              have h5 : 0 ≤ pi * pi - 2 * pi := by omega
              have t1 : 0 ≤ 4 * pi * (pi - 1) * (pi * pi - 2 * si) :=
                Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) h1
              have t2 : 0 ≤ pi * pi * (pi * pi * (pi - 2) + 4) * (si - pi) :=
                Int.mul_nonneg (Int.mul_nonneg h4 (by have := Int.mul_nonneg h4 h3; omega)) h2
              have t3 : 0 ≤ pi * (pi * pi - 2 * pi) * (si - pi) * (pi * pi - 2 * si) :=
                Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) h5) h2) h1
              omega
            have hmul_nn : (0 : Int) ≤ 2 * (pi * pi - 2 * pi) * Qs := hident ▸ hRHS_nonneg
            by_cases hq : 0 ≤ Qs
            · exact hq
            · have hqneg : Qs < 0 := by omega
              have := Int.mul_neg_of_pos_of_neg hfac_pos hqneg
              omega
          have hcast : ((p * (p + 1) * p * (p - 1) * (p + s) + p * p * (s - 1) * (p + s) : Nat) : Int) ≤
              ((2 * s * (p + 1) * (p + 1) * p * (p - 1) : Nat) : Int) := by
            have hmul := Int.mul_le_mul_of_nonneg_left (by omega : (0 : Int) +
              ((p : Int) * ((p : Int) + 1) * ((p : Int) - 1) * ((p : Int) + (s : Int)) +
               (p : Int) * ((s : Int) - 1) * ((p : Int) + (s : Int))) ≤
              2 * (s : Int) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) - 1))
              (by omega : (0 : Int) ≤ (p : Int))
            simp only [Int.zero_add, Int.natCast_add, Int.natCast_mul, Int.natCast_one] at hmul ⊢
            have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
            have hs1 : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
            have h2c : ((2 : Nat) : Int) = (2 : Int) := rfl
            rw [hp1, hs1, h2c]
            rw [Int.mul_add] at hmul
            have s1 : (p : Int) * ((p : Int) * ((p : Int) + 1) * ((p : Int) - 1) * ((p : Int) + (s : Int))) =
                (p : Int) * ((p : Int) + 1) * (p : Int) * ((p : Int) - 1) * ((p : Int) + (s : Int)) := by ac_rfl
            have s2 : (p : Int) * ((p : Int) * ((s : Int) - 1) * ((p : Int) + (s : Int))) =
                (p : Int) * (p : Int) * ((s : Int) - 1) * ((p : Int) + (s : Int)) := by ac_rfl
            have s3 : (p : Int) * (2 * (s : Int) * ((p : Int) + 1) * ((p : Int) + 1) * ((p : Int) - 1)) =
                2 * (s : Int) * ((p : Int) + 1) * ((p : Int) + 1) * (p : Int) * ((p : Int) - 1) := by ac_rfl
            rw [s1, s2, s3] at hmul
            exact hmul
          exact Int.ofNat_le.mp hcast
        have hstep : p * (p + 1) * (p * (p - 1) * (p + s)) ≤ 2 * Ncut * (p * (p - 1) * (p + s)) := by
          have hL : p * (p + 1) * (p * (p - 1) * (p + s)) = p * (p + 1) * p * (p - 1) * (p + s) := by ac_rfl
          have hR : 2 * Ncut * (p * (p - 1) * (p + s)) = 2 * Ncut * p * (p - 1) * (p + s) := by ac_rfl
          rw [hL, hR]; omega
        have hpos : 0 < p * (p - 1) * (p + s) := Nat.mul_pos (Nat.mul_pos hp0 (by omega)) (by omega)
        exact Nat.le_of_mul_le_mul_right hstep hpos
      calc ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length * (p * (p + 1))
          ≤ ((p - 1) * (p * p)) * (p * (p + 1)) := Nat.mul_le_mul_right _ hPar_le_total
        _ ≤ ((p - 1) * (p * p)) * (2 * Ncut) := Nat.mul_le_mul_left _ hNcut_lb
        _ = 2 * Ncut * ((p - 1) * (p * p)) := Nat.mul_comm _ _

theorem affine_cut_ratio {p : Nat} (hp : NatPrime p) (hp3 : 3 ≤ p)
    (S : Fin (p * p) → Bool) :
    ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length * (p * (p + 1)) ≤
    2 * ((allLines p).filter (fun l => isCut S (lineSet l))).length * ((p - 1) * (p * p)) := by
  by_cases hhalf : 2 * subsetCard S ≤ p * p
  · exact affine_cut_ratio_half hp hp3 S hhalf
  · have hcompl : subsetCard (fun x => !S x) = p * p - subsetCard S := by
      unfold subsetCard
      have h1 : ∀ (ls : List (Fin (p * p))),
          (ls.filter S).length + (ls.filter (fun x => !S x)).length = ls.length := by
        intro ls; induction ls with
        | nil => rfl
        | cons x xs ih => simp only [List.filter_cons, List.length_cons]; cases S x <;> simp <;> omega
      have h := h1 (allFin (p * p))
      have hlen : (allFin (p * p)).length = p * p := List.length_finRange
      omega
    have hhalf' : 2 * subsetCard (fun x => !S x) ≤ p * p := by omega
    have h := affine_cut_ratio_half hp hp3 (fun x => !S x) hhalf'
    have hP : (allParabolas p).filter (fun idx => isCut (fun x => !S x) (parabolaSet idx)) =
        (allParabolas p).filter (fun idx => isCut S (parabolaSet idx)) :=
      List.filter_congr (fun idx _ => isCut_not_eq S (parabolaSet idx))
    have hL : (allLines p).filter (fun l => isCut (fun x => !S x) (lineSet l)) =
        (allLines p).filter (fun l => isCut S (lineSet l)) :=
      List.filter_congr (fun l _ => isCut_not_eq S (lineSet l))
    rw [hP, hL] at h
    exact h

end Form20633

/-! ### 6.4 First-Principles Hypergraph Steiner Diversity and Main Theorems A1 & A2 -/

namespace Form20633

inductive EdgeReachable {n : Nat} (ls : List (Fin n → Bool)) :
    (Fin n → Bool) → (Fin n → Bool) → Prop where
  | refl {e : Fin n → Bool} : e ∈ ls → EdgeReachable ls e e
  | step {e1 e2 e3 : Fin n → Bool} :
      e1 ∈ ls → e2 ∈ ls → (∃ v : Fin n, e1 v = true ∧ e2 v = true) →
      EdgeReachable ls e2 e3 → EdgeReachable ls e1 e3

theorem edgeReachable_trans {n : Nat} {ls : List (Fin n → Bool)} {e1 e2 e3 : Fin n → Bool}
    (h1 : EdgeReachable ls e1 e2) (h2 : EdgeReachable ls e2 e3) :
    EdgeReachable ls e1 e3 := by
  induction h1 with
  | refl _ => exact h2
  | step ha hb hshare _ ih => exact EdgeReachable.step ha hb hshare (ih h2)

theorem edgeReachable_mono {n : Nat} {ls1 ls2 : List (Fin n → Bool)}
    (hsub : ∀ e ∈ ls1, e ∈ ls2) {e1 e2 : Fin n → Bool}
    (h : EdgeReachable ls1 e1 e2) : EdgeReachable ls2 e1 e2 := by
  induction h with
  | refl ha => exact EdgeReachable.refl (hsub _ ha)
  | step ha hb hshare _ ih => exact EdgeReachable.step (hsub _ ha) (hsub _ hb) hshare ih

def IsConnectedCover {n : Nat} (edges ls : List (Fin n → Bool)) (A : Fin n → Bool) : Prop :=
  ls ≠ [] ∧
  (∀ e ∈ ls, e ∈ edges) ∧
  (∀ v : Fin n, A v = true → ∃ e ∈ ls, e v = true) ∧
  (∀ e1 ∈ ls, ∀ e2 ∈ ls, EdgeReachable ls e1 e2)

def HasGlobalCover {n : Nat} (edges : List (Fin n → Bool)) : Prop :=
  ∃ ls : List (Fin n → Bool), IsConnectedCover edges ls (fun _ => true)

theorem exists_connected_cover {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) (A : Fin n → Bool) :
    ∃ k : Nat, ∃ ls : List (Fin n → Bool), ls.length = k ∧ IsConnectedCover edges ls A := by
  obtain ⟨ls, hne, hsub, hAll, hreach⟩ := hcov
  exact ⟨ls.length, ls, rfl, hne, hsub, fun v _ => hAll v rfl, hreach⟩

theorem exists_min_nat (P : Nat → Prop) : (∃ k, P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  rintro ⟨k, hk⟩
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j, hjlt, hj⟩ := h
      exact ih j hjlt hj
    · refine ⟨k, hk, fun m hm => ?_⟩
      by_cases hlt : m < k
      · exact False.elim (h ⟨m, hlt, hm⟩)
      · omega

noncomputable def hypergraphSteinerNat {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) (A : Fin n → Bool) : Nat :=
  if subsetCard A ≤ 1 then 0
  else Classical.choose (exists_min_nat
    (fun k => ∃ ls, ls.length = k ∧ IsConnectedCover edges ls A)
    (exists_connected_cover edges hcov A))

noncomputable def hypergraphSteinerDiv {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) (A : Fin n → Bool) : Q :=
  Q.ofNat (hypergraphSteinerNat edges hcov A)

theorem hypergraphSteinerNat_le_of_cover {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) {A : Fin n → Bool} {ls : List (Fin n → Bool)}
    (hc : IsConnectedCover edges ls A) :
    hypergraphSteinerNat edges hcov A ≤ ls.length := by
  unfold hypergraphSteinerNat
  by_cases h1 : subsetCard A ≤ 1
  · simp only [h1, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h1, ↓reduceIte]
    exact (Classical.choose_spec (exists_min_nat
      (fun k => ∃ ls, ls.length = k ∧ IsConnectedCover edges ls A)
      (exists_connected_cover edges hcov A))).2 ls.length ⟨ls, rfl, hc⟩

theorem hypergraphSteinerNat_exists_min {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) {A : Fin n → Bool} (hcard : ¬subsetCard A ≤ 1) :
    ∃ ls : List (Fin n → Bool), ls.length = hypergraphSteinerNat edges hcov A ∧
      IsConnectedCover edges ls A := by
  unfold hypergraphSteinerNat
  simp only [hcard, ↓reduceIte]
  exact (Classical.choose_spec (exists_min_nat
    (fun k => ∃ ls, ls.length = k ∧ IsConnectedCover edges ls A)
    (exists_connected_cover edges hcov A))).1

theorem subsetCard_le_of_imp {n : Nat} {A B : Fin n → Bool}
    (h : ∀ v : Fin n, A v = true → B v = true) : subsetCard A ≤ subsetCard B :=
  length_filter_le_of_imp A B (allFin n) (fun v _ hv => h v hv)

theorem hypergraphSteinerNat_mono {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) {A B : Fin n → Bool}
    (hsub : ∀ v : Fin n, A v = true → B v = true) :
    hypergraphSteinerNat edges hcov A ≤ hypergraphSteinerNat edges hcov B := by
  by_cases hA : subsetCard A ≤ 1
  · unfold hypergraphSteinerNat; simp only [hA, ↓reduceIte]; exact Nat.zero_le _
  · have hB : ¬subsetCard B ≤ 1 := by
      have := subsetCard_le_of_imp hsub; omega
    obtain ⟨ls, hlen, hne, he, hcovB, hreach⟩ := hypergraphSteinerNat_exists_min edges hcov hB
    have hcA : IsConnectedCover edges ls A :=
      ⟨hne, he, fun v hv => hcovB v (hsub v hv), hreach⟩
    rw [← hlen]
    exact hypergraphSteinerNat_le_of_cover edges hcov hcA

theorem hypergraphSteinerDiv_isDiversity {n : Nat} (edges : List (Fin n → Bool))
    (hcov : HasGlobalCover edges) :
    IsDiversity (hypergraphSteinerDiv edges hcov) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A; exact Q.ofNat_le_ofNat (Nat.zero_le _)
  · intro A
    unfold hypergraphSteinerDiv
    simp only [Q.eqv, Q.ofNat, Int.natCast_one, Int.mul_one, Int.natCast_zero]
    constructor
    · intro h0
      have hnat0 : hypergraphSteinerNat edges hcov A = 0 := by omega
      by_cases hcard : subsetCard A ≤ 1
      · exact hcard
      · obtain ⟨ls, hlen, hne, _, _, _⟩ := hypergraphSteinerNat_exists_min edges hcov hcard
        rw [hnat0] at hlen
        cases ls with
        | nil => exact absurd rfl hne
        | cons _ _ => simp at hlen
    · intro hcard
      unfold hypergraphSteinerNat
      simp only [hcard, ↓reduceIte]; rfl
  · intro A B C ⟨c0, hc0⟩
    unfold hypergraphSteinerDiv
    have hadd := Q.ofNat_add_eqv (hypergraphSteinerNat edges hcov (subsetUnion A C))
      (hypergraphSteinerNat edges hcov (subsetUnion B C))
    refine Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm hadd))
    apply Q.ofNat_le_ofNat
    by_cases hAB : subsetCard (subsetUnion A B) ≤ 1
    · unfold hypergraphSteinerNat; simp only [hAB, ↓reduceIte]; exact Nat.zero_le _
    · by_cases hAC : subsetCard (subsetUnion A C) ≤ 1
      · -- Since c0 ∈ C ⊆ A ∪ C and |A ∪ C| ≤ 1, every x ∈ A equals c0 ∈ B ∪ C, so A ∪ B ⊆ B ∪ C!
        have hsub : ∀ v : Fin n, subsetUnion A B v = true → subsetUnion B C v = true := by
          intro v hv
          unfold subsetUnion at hv ⊢
          cases hBv : B v
          · rw [hBv, Bool.or_false] at hv
            have hvAC : subsetUnion A C v = true := by unfold subsetUnion; rw [hv]; rfl
            have hc0AC : subsetUnion A C c0 = true := by unfold subsetUnion; rw [hc0, Bool.or_true]
            have hvc : v = c0 := by
              by_cases heq : v = c0
              · exact heq
              · exfalso
                have h2 : 2 ≤ subsetCard (subsetUnion A C) := by
                  unfold subsetCard
                  have hm1 : v ∈ (allFin n).filter (subsetUnion A C) := List.mem_filter.mpr ⟨mem_allFin v, hvAC⟩
                  have hm2 : c0 ∈ (allFin n).filter (subsetUnion A C) := List.mem_filter.mpr ⟨mem_allFin c0, hc0AC⟩
                  cases hL : (allFin n).filter (subsetUnion A C) with
                  | nil => rw [hL] at hm1; nomatch hm1
                  | cons x xs =>
                    cases xs with
                    | nil =>
                      rw [hL] at hm1 hm2
                      cases hm1 with
                      | head => cases hm2 with | head => exact False.elim (heq rfl) | tail _ h => nomatch h
                      | tail _ h => nomatch h
                    | cons _ _ => simp
                omega
            rw [hvc, hc0, Bool.or_true]
          · simp
        have hle := hypergraphSteinerNat_mono edges hcov hsub
        omega
      · by_cases hBC : subsetCard (subsetUnion B C) ≤ 1
        · have hsub : ∀ v : Fin n, subsetUnion A B v = true → subsetUnion A C v = true := by
            intro v hv
            unfold subsetUnion at hv ⊢
            cases hAv : A v
            · rw [hAv, Bool.false_or] at hv
              have hvBC : subsetUnion B C v = true := by unfold subsetUnion; rw [hv]; rfl
              have hc0BC : subsetUnion B C c0 = true := by unfold subsetUnion; rw [hc0, Bool.or_true]
              have hvc : v = c0 := by
                by_cases heq : v = c0
                · exact heq
                · exfalso
                  have h2 : 2 ≤ subsetCard (subsetUnion B C) := by
                    unfold subsetCard
                    have hm1 : v ∈ (allFin n).filter (subsetUnion B C) := List.mem_filter.mpr ⟨mem_allFin v, hvBC⟩
                    have hm2 : c0 ∈ (allFin n).filter (subsetUnion B C) := List.mem_filter.mpr ⟨mem_allFin c0, hc0BC⟩
                    cases hL : (allFin n).filter (subsetUnion B C) with
                    | nil => rw [hL] at hm1; nomatch hm1
                    | cons x xs =>
                      cases xs with
                      | nil =>
                        rw [hL] at hm1 hm2
                        cases hm1 with
                        | head => cases hm2 with | head => exact False.elim (heq rfl) | tail _ h => nomatch h
                        | tail _ h => nomatch h
                      | cons _ _ => simp
                  omega
              rw [hvc, hc0, Bool.or_true]
            · simp
          have hle := hypergraphSteinerNat_mono edges hcov hsub
          omega
        · -- Both A ∪ C and B ∪ C have size ≥ 2: glue their minimal connected covers at c0!
          obtain ⟨ls1, hlen1, hne1, he1, hcov1, hreach1⟩ := hypergraphSteinerNat_exists_min edges hcov hAC
          obtain ⟨ls2, hlen2, hne2, he2, hcov2, hreach2⟩ := hypergraphSteinerNat_exists_min edges hcov hBC
          have hc1 : subsetUnion A C c0 = true := by unfold subsetUnion; rw [hc0, Bool.or_true]
          have hc2 : subsetUnion B C c0 = true := by unfold subsetUnion; rw [hc0, Bool.or_true]
          obtain ⟨eA, heA_mem, heA_c0⟩ := hcov1 c0 hc1
          obtain ⟨eB, heB_mem, heB_c0⟩ := hcov2 c0 hc2
          have hconn : IsConnectedCover edges (ls1 ++ ls2) (subsetUnion A B) := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro hnil; exact hne1 (List.append_eq_nil_iff.mp hnil).1
            · intro e he
              cases List.mem_append.mp he with
              | inl h => exact he1 e h
              | inr h => exact he2 e h
            · intro v hv
              unfold subsetUnion at hv
              cases hAv : A v
              · rw [hAv, Bool.false_or] at hv
                obtain ⟨e, he, hv'⟩ := hcov2 v (by unfold subsetUnion; rw [hv]; rfl)
                exact ⟨e, List.mem_append_right _ he, hv'⟩
              · obtain ⟨e, he, hv'⟩ := hcov1 v (by unfold subsetUnion; rw [hAv]; rfl)
                exact ⟨e, List.mem_append_left _ he, hv'⟩
            · intro x hx y hy
              have hA_in : eA ∈ ls1 ++ ls2 := List.mem_append_left _ heA_mem
              have hB_in : eB ∈ ls1 ++ ls2 := List.mem_append_right _ heB_mem
              have hAB_step : EdgeReachable (ls1 ++ ls2) eA eB :=
                EdgeReachable.step hA_in hB_in ⟨c0, heA_c0, heB_c0⟩ (EdgeReachable.refl hB_in)
              have hBA_step : EdgeReachable (ls1 ++ ls2) eB eA :=
                EdgeReachable.step hB_in hA_in ⟨c0, heB_c0, heA_c0⟩ (EdgeReachable.refl hA_in)
              cases List.mem_append.mp hx with
              | inl hx1 =>
                cases List.mem_append.mp hy with
                | inl hy1 => exact edgeReachable_mono (fun _ h => List.mem_append_left ls2 h) (hreach1 x hx1 y hy1)
                | inr hy2 =>
                  have r1 := edgeReachable_mono (fun _ h => List.mem_append_left ls2 h) (hreach1 x hx1 eA heA_mem)
                  have r2 := edgeReachable_mono (fun _ h => List.mem_append_right ls1 h) (hreach2 eB heB_mem y hy2)
                  exact edgeReachable_trans r1 (edgeReachable_trans hAB_step r2)
              | inr hx2 =>
                cases List.mem_append.mp hy with
                | inl hy1 =>
                  have r1 := edgeReachable_mono (fun _ h => List.mem_append_right ls1 h) (hreach2 x hx2 eB heB_mem)
                  have r2 := edgeReachable_mono (fun _ h => List.mem_append_left ls2 h) (hreach1 eA heA_mem y hy1)
                  exact edgeReachable_trans r1 (edgeReachable_trans hBA_step r2)
                | inr hy2 => exact edgeReachable_mono (fun _ h => List.mem_append_right ls1 h) (hreach2 x hx2 y hy2)
          have hle := hypergraphSteinerNat_le_of_cover edges hcov hconn
          rw [List.length_append, hlen1, hlen2] at hle
          exact hle

/-! Instantiation on the p-uniform affine plane hypergraph F_p^2 -/

def affineEdges (p : Nat) : List (Fin (p * p) → Bool) :=
  (allLines p).map lineSet

theorem affineEdges_uniform {p : Nat} (hp : 0 < p) :
    ∀ e ∈ affineEdges p, subsetCard e = p := by
  intro e he
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp he
  exact lineSet_card hp l

theorem affineEdges_hasGlobalCover {p : Nat} (hp : 0 < p) :
    HasGlobalCover (affineEdges p) := by
  let z : Fin p := ⟨0, hp⟩
  let horiz : Fin (p * p) → Bool := lineSet (Sum.inl (z, z))
  let verts : List (Fin (p * p) → Bool) := (allFin p).map (fun c => lineSet (Sum.inr c))
  let ls := horiz :: verts
  refine ⟨ls, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · intro e he
    cases List.mem_cons.mp he with
    | inl hEq => rw [hEq]; exact List.mem_map.mpr ⟨Sum.inl (z, z), mem_allLines _, rfl⟩
    | inr hv =>
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
      exact List.mem_map.mpr ⟨Sum.inr c, mem_allLines _, rfl⟩
  · intro v _
    refine ⟨lineSet (Sum.inr ⟨ptX p v, ptX_lt hp v⟩), ?_, ?_⟩
    · exact List.Mem.tail _ (List.mem_map.mpr ⟨⟨ptX p v, ptX_lt hp v⟩, mem_allFin _, rfl⟩)
    · unfold lineSet; simp
  · intro e1 he1 e2 he2
    have h_to_horiz : ∀ e ∈ ls, EdgeReachable ls e horiz := by
      intro e he
      cases List.mem_cons.mp he with
      | inl hEq => rw [hEq]; exact EdgeReachable.refl (List.Mem.head _)
      | inr hv =>
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        refine EdgeReachable.step (List.Mem.tail _ hv) (List.Mem.head _) ⟨mkPt c z, ?_, ?_⟩
          (EdgeReachable.refl (List.Mem.head _))
        · unfold lineSet; rw [ptX_mkPt]; simp
        · unfold horiz lineSet; rw [ptX_mkPt, ptY_mkPt]; simp [z]
    have h_from_horiz : ∀ e ∈ ls, EdgeReachable ls horiz e := by
      intro e he
      cases List.mem_cons.mp he with
      | inl hEq => rw [hEq]; exact EdgeReachable.refl (List.Mem.head _)
      | inr hv =>
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        refine EdgeReachable.step (List.Mem.head _) (List.Mem.tail _ hv) ⟨mkPt c z, ?_, ?_⟩
          (EdgeReachable.refl (List.Mem.tail _ hv))
        · unfold horiz lineSet; rw [ptX_mkPt, ptY_mkPt]; simp [z]
        · unfold lineSet; rw [ptX_mkPt]; simp
    exact edgeReachable_trans (h_to_horiz e1 he1) (h_from_horiz e2 he2)

noncomputable def affineSteinerDiv (p : Nat) (hp : 0 < p) : (Fin (p * p) → Bool) → Q :=
  hypergraphSteinerDiv (affineEdges p) (affineEdges_hasGlobalCover hp)

theorem affineSteinerDiv_line {p : Nat} (hp : 3 ≤ p) (l : LineIdx p) :
    affineSteinerDiv p (by omega) (lineSet l) = Q.ofNat 1 := by
  have hp0 : 0 < p := by omega
  unfold affineSteinerDiv hypergraphSteinerDiv
  congr 1
  have hcard : subsetCard (lineSet l) = p := lineSet_card hp0 l
  have hnot1 : ¬subsetCard (lineSet l) ≤ 1 := by omega
  have hle1 : hypergraphSteinerNat (affineEdges p) (affineEdges_hasGlobalCover hp0) (lineSet l) ≤ 1 := by
    apply hypergraphSteinerNat_le_of_cover (ls := [lineSet l])
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro e he
      cases he with
      | head => exact List.mem_map.mpr ⟨l, mem_allLines l, rfl⟩
      | tail _ h => nomatch h
    · intro v hv; exact ⟨lineSet l, List.Mem.head _, hv⟩
    · intro e1 h1 e2 h2
      cases h1 with
      | head =>
        cases h2 with
        | head => exact EdgeReachable.refl (List.Mem.head _)
        | tail _ h => nomatch h
      | tail _ h => nomatch h
  have hge1 : 1 ≤ hypergraphSteinerNat (affineEdges p) (affineEdges_hasGlobalCover hp0) (lineSet l) := by
    obtain ⟨ls, hlen, hne, _, _, _⟩ := hypergraphSteinerNat_exists_min (affineEdges p) (affineEdges_hasGlobalCover hp0) hnot1
    cases ls with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen; omega
  omega

theorem cover_card_le_sum_inter {n : Nat} (A : Fin n → Bool) :
    ∀ (ls : List (Fin n → Bool)),
      (∀ v : Fin n, A v = true → ∃ e ∈ ls, e v = true) →
      subsetCard A ≤ (ls.map (fun e => ((allFin n).filter (fun v => A v && e v)).length)).sum
  | [], hcov => by
    unfold subsetCard
    have hnil : (allFin n).filter A = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v _
      by_cases hv : A v = true
      · obtain ⟨_, hm, _⟩ := hcov v hv; nomatch hm
      · cases h : A v <;> simp_all
    rw [hnil]; simp
  | e :: es, hcov => by
    simp only [List.map_cons, List.sum_cons]
    let A' : Fin n → Bool := fun v => A v && !e v
    have hsplit : subsetCard A = ((allFin n).filter (fun v => A v && e v)).length + subsetCard A' := by
      unfold subsetCard A'
      have h1 : ∀ (pts : List (Fin n)),
          (pts.filter A).length = (pts.filter (fun v => A v && e v)).length +
          (pts.filter (fun v => A v && !e v)).length := by
        intro pts; induction pts with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.filter_cons]
          cases A x <;> cases e x <;> simp <;> omega
      exact h1 (allFin n)
    have hcov' : ∀ v : Fin n, A' v = true → ∃ e' ∈ es, e' v = true := by
      intro v hv
      have hAv := ((Bool.and_eq_true _ _).mp hv).1
      have hne : e v = false := by
        have := ((Bool.and_eq_true _ _).mp hv).2
        cases h : e v <;> simp_all
      obtain ⟨e', he', he'v⟩ := hcov v hAv
      cases he' with
      | head => rw [hne] at he'v; cases he'v
      | tail _ hmem => exact ⟨e', hmem, he'v⟩
    have ih := cover_card_le_sum_inter A' es hcov'
    have hmono : (es.map (fun e' => ((allFin n).filter (fun v => A' v && e' v)).length)).sum ≤
        (es.map (fun e' => ((allFin n).filter (fun v => A v && e' v)).length)).sum := by
      apply list_sum_map_le
      intro e' _
      exact length_filter_le_of_imp _ _ _ (fun v _ hv => by
        have h1 := ((Bool.and_eq_true _ _).mp hv).1
        have h2 := ((Bool.and_eq_true _ _).mp hv).2
        have hAv := ((Bool.and_eq_true _ _).mp h1).1
        simp [hAv, h2])
    omega

theorem affineSteinerDiv_parabola_lb {p : Nat} (hp : NatPrime p) (hp3 : 3 ≤ p) (idx : ParIdx p) :
    p + 1 ≤ 2 * hypergraphSteinerNat (affineEdges p) (affineEdges_hasGlobalCover (by omega)) (parabolaSet idx) := by
  have hp0 : 0 < p := by omega
  have hcard : subsetCard (parabolaSet idx) = p := parabolaSet_card hp0 idx
  have hnot1 : ¬subsetCard (parabolaSet idx) ≤ 1 := by omega
  obtain ⟨ls, hlen, _, hedg, hcov, _⟩ :=
    hypergraphSteinerNat_exists_min (affineEdges p) (affineEdges_hasGlobalCover hp0) hnot1
  have hcov_le := cover_card_le_sum_inter (parabolaSet idx) ls hcov
  have hsum_le : (ls.map (fun e => ((allFin (p * p)).filter (fun v => parabolaSet idx v && e v)).length)).sum ≤
      2 * ls.length := by
    have h1 := list_sum_map_le
      (fun e => ((allFin (p * p)).filter (fun v => parabolaSet idx v && e v)).length)
      (fun _ => 2) ls (fun e he => by
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp (hedg e he)
        exact parabola_line_inter_le_two hp idx l)
    have h2 : (ls.map (fun _ => 2)).sum = 2 * ls.length := by
      have hgen : ∀ (l : List (Fin (p * p) → Bool)), (l.map (fun _ => 2)).sum = 2 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
      exact hgen ls
    omega
  have hp_odd : p % 2 = 1 := by
    by_cases heven : p % 2 = 0
    · exfalso
      have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero heven
      cases hp.2 2 h2dvd with
      | inl h => omega
      | inr h => omega
    · omega
  omega

/-- Main Theorem A1: For every odd prime p >= 3, the p-uniform affine-plane hypergraph
    Steiner diversity on p^2 points satisfies all diversity axioms (IsDiversity) and
    requires l_1 embedding distortion c1 * c2 >= (p + 1) / 4. -/
theorem affine_plane_steiner_diversity_distortion_lb {p d : Nat}
    (hp : NatPrime p) (hp3 : 3 ≤ p)
    (phi : Fin (p * p) → Fin d → Q) (c1 c2 : Q)
    (hdist : HasDistortion (affineSteinerDiv p (by omega)) phi c1 c2) :
    Q.le (Q.mkFrac ((p + 1 : Nat) : Int) 4 (by omega)) (Q.mul c1 c2) := by
  have hp0 : 0 < p := by omega
  let δ := affineSteinerDiv p hp0
  let Ylist := (allParabolas p).map parabolaSet
  let Zlist := (allLines p).map lineSet
  let a := p * (p + 1)
  let b := 2 * ((p - 1) * (p * p))
  have hcut : ∀ S : Fin (p * p) → Bool,
      (Ylist.filter (fun A => isCut S A)).length * a ≤
      (Zlist.filter (fun A => isCut S A)).length * b := by
    intro S
    have hY : (Ylist.filter (fun A => isCut S A)).length =
        ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length := by
      simp only [Ylist, List.filter_map, List.length_map]; rfl
    have hZ : (Zlist.filter (fun A => isCut S A)).length =
        ((allLines p).filter (fun l => isCut S (lineSet l))).length := by
      simp only [Zlist, List.filter_map, List.length_map]; rfl
    rw [hY, hZ]
    have h := affine_cut_ratio hp hp3 S
    have hR : ((allLines p).filter (fun l => isCut S (lineSet l))).length * b =
        2 * ((allLines p).filter (fun l => isCut S (lineSet l))).length * ((p - 1) * (p * p)) := by
      dsimp only [b]; ac_rfl
    rw [hR]; exact h
  have hmain := distortion_lb_of_cut_ratio δ phi c1 c2 hdist Ylist Zlist a b hcut
  -- Lower bound 2 * ∑_{P ∈ Ylist} δ(P) ≥ (p + 1) * ((p - 1) * (p * p))
  have hY_lb : Q.le (Q.ofNat (((p - 1) * (p * p)) * (p + 1)))
      (Q.mul (Q.ofNat 2) (listSumQ (Ylist.map δ))) := by
    have hmul2 := mul_listSumQ_eqv (Q.ofNat 2) (Ylist.map δ)
    refine Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm hmul2))
    have hterm : ∀ P ∈ Ylist, Q.le (Q.ofNat (p + 1)) (Q.mul (Q.ofNat 2) (δ P)) := by
      intro P hP
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hP
      have hlb := affineSteinerDiv_parabola_lb hp hp3 idx
      have hmul : Q.eqv (Q.mul (Q.ofNat 2) (δ (parabolaSet idx)))
          (Q.ofNat (2 * hypergraphSteinerNat (affineEdges p) (affineEdges_hasGlobalCover hp0) (parabolaSet idx))) :=
        Q.ofNat_mul_eqv 2 _
      exact Q.le_trans (Q.ofNat_le_ofNat hlb) (Q.le_of_eqv (Q.eqv_symm hmul))
    have hsum_const : ∀ (l : List (Fin (p * p) → Bool)),
        (∀ P ∈ l, Q.le (Q.ofNat (p + 1)) (Q.mul (Q.ofNat 2) (δ P))) →
        Q.le (Q.ofNat (l.length * (p + 1))) (listSumQ ((l.map δ).map (Q.mul (Q.ofNat 2)))) := by
      intro l hl
      induction l with
      | nil => simp only [List.length_nil, Nat.zero_mul, List.map_nil, listSumQ]; exact Q.le_refl _
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, listSumQ]
        have hx := hl x (List.Mem.head _)
        have hxs := ih (fun y hy => hl y (List.Mem.tail _ hy))
        have hadd := Q.add_le_add hx hxs
        have hnat : (xs.length + 1) * (p + 1) = (p + 1) + xs.length * (p + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hnat]
        exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.ofNat_add_eqv (p + 1) (xs.length * (p + 1))))) hadd
    have h := hsum_const Ylist hterm
    have hlen : Ylist.length = (p - 1) * (p * p) := by
      simp only [Ylist, List.length_map, allParabolas_length]
    rw [hlen] at h
    exact h
  -- Exact sum on Zlist: ∑_{L ∈ Zlist} δ(L) = p * (p + 1) = a
  have hZ_eq : Q.eqv (listSumQ (Zlist.map δ)) (Q.ofNat a) := by
    have hall1 : ∀ q ∈ Zlist.map δ, q = Q.ofNat 1 := by
      intro q hq
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL
      exact affineSteinerDiv_line hp3 l
    have h := listSumQ_all_one (Zlist.map δ) hall1
    have hlen : (Zlist.map δ).length = a := by
      simp only [Zlist, List.length_map, allLines_length, a]
    rw [hlen] at h
    exact h
  -- Multiply hmain by 2 on the left:
  -- a * ((p - 1) * p^2 * (p + 1)) ≤ 2 * a * ∑_Y δ ≤ 2 * (c1 * c2) * (b * a) = (c1 * c2) * (4 * (p-1) * p^2 * a)
  have h2_main := Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le 2)) hmain
  have hLHS_le : Q.le (Q.ofNat (a * (((p - 1) * (p * p)) * (p + 1))))
      (Q.mul (Q.ofNat 2) (Q.mul (Q.ofNat a) (listSumQ (Ylist.map δ)))) := by
    have s1 := Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le a)) hY_lb
    have s2 := Q.ofNat_mul_eqv a (((p - 1) * (p * p)) * (p + 1))
    have s3 := Q.mul_left_comm_eqv (Q.ofNat a) (Q.ofNat 2) (listSumQ (Ylist.map δ))
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm s2)) (Q.le_trans s1 (Q.le_of_eqv s3))
  have hRHS_eq : Q.eqv (Q.mul (Q.ofNat 2) (Q.mul (Q.mul c1 c2) (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δ)))))
      (Q.mul (Q.mul c1 c2) (Q.ofNat (2 * (b * a)))) := by
    have t1 : Q.eqv (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δ))) (Q.ofNat (b * a)) :=
      Q.eqv_trans (Q.mul_eqv_mul_left hZ_eq) (Q.ofNat_mul_eqv b a)
    have t2 := Q.mul_eqv_mul_left (c := Q.mul c1 c2) t1
    have t3 := Q.mul_eqv_mul_left (c := Q.ofNat 2) t2
    have t4 := Q.mul_left_comm_eqv (Q.ofNat 2) (Q.mul c1 c2) (Q.ofNat (b * a))
    have t5 := Q.mul_eqv_mul_left (c := Q.mul c1 c2) (Q.ofNat_mul_eqv 2 (b * a))
    exact Q.eqv_trans t3 (Q.eqv_trans t4 t5)
  have hfinal := Q.le_trans hLHS_le (Q.le_trans h2_main (Q.le_of_eqv hRHS_eq))
  simp only [Q.le, Q.mkFrac, Q.mul, Q.ofNat, Nat.mul_one, Int.natCast_one, Int.mul_one,
    Int.natCast_mul] at hfinal ⊢
  -- Cancel K = a * ((p - 1) * (p * p)) > 0!
  let K : Nat := a * ((p - 1) * (p * p))
  have hKpos : (0 : Int) < (K : Int) := by
    have : 0 < K := Nat.mul_pos (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos (by omega) (Nat.mul_pos hp0 hp0))
    omega
  have h1 : (((p + 1 : Nat) : Int) * ((c1.den : Int) * (c2.den : Int))) * (K : Int) =
      ((a : Int) * (((p - 1 : Nat) : Int) * ((p : Int) * (p : Int)) * ((p + 1 : Nat) : Int))) *
        ((c1.den : Int) * (c2.den : Int)) := by
    simp only [K, Int.natCast_mul]; ac_rfl
  have h2 : (c1.num * c2.num * ((4 : Nat) : Int)) * (K : Int) =
      c1.num * c2.num * (((2 : Nat) : Int) * ((b : Int) * (a : Int))) := by
    simp only [K, b, Int.natCast_mul]
    have h4 : ((4 : Nat) : Int) = ((2 : Nat) : Int) * ((2 : Nat) : Int) := rfl
    rw [h4]; ac_rfl
  exact Int.le_of_mul_le_mul_right (h1.symm ▸ h2.symm ▸ hfinal) hKpos

/-! General n >= p^2 extension: Main Theorem A2 (k-uniform hypergraph Steiner diversity on n points) -/

def liftLine {p n : Nat} (l : LineIdx p) (v : Fin n) : Bool :=
  if h : v.val < p * p then lineSet l ⟨v.val, h⟩ else false

def extraEdge {p n : Nat} (u : Fin n) (v : Fin n) : Bool :=
  decide (v = u) || (decide (v.val < p - 1))

def extEdges (p n : Nat) : List (Fin n → Bool) :=
  ((allLines p).map (liftLine (n := n))) ++
  (((allFin n).filter (fun u => decide (p * p ≤ u.val))).map (extraEdge (p := p)))

theorem extEdges_uniform {p n : Nat} (hp3 : 3 ≤ p) (hn : p * p ≤ n) :
    ∀ e ∈ extEdges p n, subsetCard e = p := by
  have hp0 : 0 < p := by omega
  intro e he
  cases List.mem_append.mp he with
  | inl hL =>
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL
    -- Bijection between {v : Fin n | liftLine l v} and {v : Fin (p*p) | lineSet l v}
    unfold subsetCard
    have hnd1 : ((allFin n).filter (liftLine l)).Nodup := (List.nodup_finRange n).filter _
    have hnd2 : ((allFin (p * p)).filter (lineSet l)).Nodup := (List.nodup_finRange (p * p)).filter _
    have hle1 : ((allFin (p * p)).filter (lineSet l)).length ≤ ((allFin n).filter (liftLine l)).length := by
      apply length_filter_le_of_inj (fun v : Fin (p * p) => (⟨v.val, Nat.lt_of_lt_of_le v.isLt hn⟩ : Fin n))
      · exact hnd2
      · intro v hv
        apply List.mem_filter.mpr
        refine ⟨mem_allFin _, ?_⟩
        unfold liftLine
        simp only [v.isLt, ↓reduceDIte]
        exact (List.mem_filter.mp hv).2
      · intro v1 _ v2 _ h; exact Fin.ext (Fin.mk.inj h)
    have hle2 : ((allFin n).filter (liftLine l)).length ≤ ((allFin (p * p)).filter (lineSet l)).length := by
      apply length_filter_le_of_inj (fun v : Fin n => if h : v.val < p * p then ⟨v.val, h⟩ else ⟨0, Nat.mul_pos hp0 hp0⟩)
      · exact hnd1
      · intro v hv
        have hlt : v.val < p * p := by
          have hv' := (List.mem_filter.mp hv).2
          unfold liftLine at hv'
          split at hv'
          · assumption
          · cases hv'
        simp only [hlt, ↓reduceDIte]
        apply List.mem_filter.mpr
        refine ⟨mem_allFin _, ?_⟩
        have hv' := (List.mem_filter.mp hv).2
        unfold liftLine at hv'
        simp only [hlt, ↓reduceDIte] at hv'
        exact hv'
      · intro v1 hv1 v2 hv2 heq
        have hlt1 : v1.val < p * p := by
          have hv' := (List.mem_filter.mp hv1).2; unfold liftLine at hv'; split at hv' <;> simp_all
        have hlt2 : v2.val < p * p := by
          have hv' := (List.mem_filter.mp hv2).2; unfold liftLine at hv'; split at hv' <;> simp_all
        simp only [hlt1, hlt2, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj heq)
    have hcard : ((allFin (p * p)).filter (lineSet l)).length = p := lineSet_card hp0 l
    omega
  | inr hE =>
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hE
    have hu_ge : p * p ≤ u.val := of_decide_eq_true (List.mem_filter.mp hu).2
    have hp1_lt : p - 1 < p * p := by
      have : p ≤ p * p := Nat.le_mul_self p
      omega
    unfold subsetCard
    have hnd : ((allFin n).filter (extraEdge (p := p) u)).Nodup := (List.nodup_finRange n).filter _
    let dom : List (Fin n) := u :: (allFin (p - 1)).map (fun i => ⟨i.val, by omega⟩)
    have hdom_len : dom.length = p := by
      simp only [dom, List.length_cons, List.length_map]
      unfold allFin; rw [List.length_finRange]; omega
    have hdom_nd : dom.Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨?_, (List.nodup_finRange (p - 1)).map (f := fun i : Fin (p - 1) => (⟨i.val, by omega⟩ : Fin n))
        (fun _ _ hne heq => hne (Fin.ext (Fin.mk.inj heq)))⟩
      intro hmem
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
      have : i.val = u.val := congrArg Fin.val hi
      omega
    have hle1 : dom.length ≤ ((allFin n).filter (extraEdge (p := p) u)).length := by
      apply length_filter_le_of_inj id dom _ hdom_nd
      · intro v hv
        apply List.mem_filter.mpr
        refine ⟨mem_allFin v, ?_⟩
        unfold extraEdge
        cases List.mem_cons.mp hv with
        | inl hEq => rw [hEq]; simp
        | inr h =>
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
          simp [i.isLt]
      · intro _ _ _ _ h; exact h
    have hle2 : ((allFin n).filter (extraEdge (p := p) u)).length ≤ dom.length := by
      apply length_filter_le_of_inj id _ dom hnd
      · intro v hv
        have hv' := (List.mem_filter.mp hv).2
        unfold extraEdge at hv'
        cases (Bool.or_eq_true _ _).mp hv' with
        | inl heq =>
          have hvu : v = u := of_decide_eq_true heq
          rw [hvu]; exact List.Mem.head _
        | inr hlt =>
          have hvlt : v.val < p - 1 := of_decide_eq_true hlt
          exact List.Mem.tail _ (List.mem_map.mpr ⟨⟨v.val, hvlt⟩, mem_allFin _, Fin.ext rfl⟩)
      · intro _ _ _ _ h; exact h
    omega

theorem extEdges_hasGlobalCover {p n : Nat} (hp3 : 3 ≤ p) (hn : p * p ≤ n) :
    HasGlobalCover (extEdges p n) := by
  have hp0 : 0 < p := by omega
  let z : Fin p := ⟨0, hp0⟩
  let horiz : Fin n → Bool := liftLine (Sum.inl (z, z))
  let verts : List (Fin n → Bool) := (allFin p).map (fun c => liftLine (Sum.inr c))
  let extras : List (Fin n → Bool) :=
    ((allFin n).filter (fun u => decide (p * p ≤ u.val))).map (extraEdge (p := p))
  let ls := horiz :: (verts ++ extras)
  let v0 : Fin n := ⟨0, by have : 0 < p * p := Nat.mul_pos hp0 hp0; omega⟩
  have hv0_horiz : horiz v0 = true := by
    unfold horiz liftLine lineSet v0
    have h0 : 0 < p * p := Nat.mul_pos hp0 hp0
    simp only [h0, ↓reduceDIte]
    unfold ptX ptY; simp [z]
  refine ⟨ls, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · intro e he
    cases List.mem_cons.mp he with
    | inl hEq => rw [hEq]; exact List.mem_append_left _ (List.mem_map.mpr ⟨Sum.inl (z, z), mem_allLines _, rfl⟩)
    | inr htail =>
      cases List.mem_append.mp htail with
      | inl hv =>
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
        exact List.mem_append_left _ (List.mem_map.mpr ⟨Sum.inr c, mem_allLines _, rfl⟩)
      | inr hx => exact List.mem_append_right _ hx
  · intro v _
    by_cases hlt : v.val < p * p
    · let c : Fin p := ⟨ptX p ⟨v.val, hlt⟩, ptX_lt hp0 ⟨v.val, hlt⟩⟩
      refine ⟨liftLine (Sum.inr c), List.Mem.tail _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, mem_allFin c, rfl⟩)), ?_⟩
      unfold liftLine lineSet; simp [hlt, c]
    · have hge : p * p ≤ v.val := by omega
      refine ⟨extraEdge (p := p) v, List.Mem.tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨mem_allFin v, decide_eq_true hge⟩, rfl⟩)), ?_⟩
      unfold extraEdge; simp
  · intro e1 he1 e2 he2
    have h_to : ∀ e ∈ ls, EdgeReachable ls e horiz := by
      intro e he
      cases List.mem_cons.mp he with
      | inl hEq => rw [hEq]; exact EdgeReachable.refl (List.Mem.head _)
      | inr htail =>
        cases List.mem_append.mp htail with
        | inl hv =>
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
          let pt : Fin n := ⟨(mkPt c z).val, Nat.lt_of_lt_of_le (mkPt c z).isLt hn⟩
          refine EdgeReachable.step (List.Mem.tail _ htail) (List.Mem.head _) ⟨pt, ?_, ?_⟩
            (EdgeReachable.refl (List.Mem.head _))
          · unfold liftLine lineSet pt
            simp only [(mkPt c z).isLt, ↓reduceDIte]
            have h1 : (⟨(mkPt c z).val, (mkPt c z).isLt⟩ : Fin (p * p)) = mkPt c z := Fin.ext rfl
            rw [h1, ptX_mkPt]; simp
          · unfold horiz liftLine lineSet pt
            simp only [(mkPt c z).isLt, ↓reduceDIte]
            have h1 : (⟨(mkPt c z).val, (mkPt c z).isLt⟩ : Fin (p * p)) = mkPt c z := Fin.ext rfl
            rw [h1, ptX_mkPt, ptY_mkPt]; simp [z]
        | inr hx =>
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
          refine EdgeReachable.step (List.Mem.tail _ htail) (List.Mem.head _) ⟨v0, ?_, hv0_horiz⟩
            (EdgeReachable.refl (List.Mem.head _))
          unfold extraEdge v0; simp [show 0 < p - 1 by omega]
    have h_from : ∀ e ∈ ls, EdgeReachable ls horiz e := by
      intro e he
      cases List.mem_cons.mp he with
      | inl hEq => rw [hEq]; exact EdgeReachable.refl (List.Mem.head _)
      | inr htail =>
        cases List.mem_append.mp htail with
        | inl hv =>
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hv
          let pt : Fin n := ⟨(mkPt c z).val, Nat.lt_of_lt_of_le (mkPt c z).isLt hn⟩
          refine EdgeReachable.step (List.Mem.head _) (List.Mem.tail _ htail) ⟨pt, ?_, ?_⟩
            (EdgeReachable.refl (List.Mem.tail _ htail))
          · unfold horiz liftLine lineSet pt
            simp only [(mkPt c z).isLt, ↓reduceDIte]
            have h1 : (⟨(mkPt c z).val, (mkPt c z).isLt⟩ : Fin (p * p)) = mkPt c z := Fin.ext rfl
            rw [h1, ptX_mkPt, ptY_mkPt]; simp [z]
          · unfold liftLine lineSet pt
            simp only [(mkPt c z).isLt, ↓reduceDIte]
            have h1 : (⟨(mkPt c z).val, (mkPt c z).isLt⟩ : Fin (p * p)) = mkPt c z := Fin.ext rfl
            rw [h1, ptX_mkPt]; simp
        | inr hx =>
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
          refine EdgeReachable.step (List.Mem.head _) (List.Mem.tail _ htail) ⟨v0, hv0_horiz, ?_⟩
            (EdgeReachable.refl (List.Mem.tail _ htail))
          unfold extraEdge v0; simp [show 0 < p - 1 by omega]
    exact edgeReachable_trans (h_to e1 he1) (h_from e2 he2)

def liftParabola {p n : Nat} (idx : ParIdx p) (v : Fin n) : Bool :=
  if h : v.val < p * p then parabolaSet idx ⟨v.val, h⟩ else false

theorem liftParabola_extEdge_inter_le_two {p n : Nat} (hp : NatPrime p) (hp3 : 3 ≤ p)
    (idx : ParIdx p) {e : Fin n → Bool} (he : e ∈ extEdges p n) :
    ((allFin n).filter (fun v => liftParabola idx v && e v)).length ≤ 2 := by
  have hp0 : 0 < p := by omega
  have hnd : ((allFin n).filter (fun v => liftParabola idx v && e v)).Nodup :=
    (List.nodup_finRange n).filter _
  cases List.mem_append.mp he with
  | inl hL =>
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL
    have hle : ((allFin n).filter (fun v => liftParabola idx v && liftLine l v)).length ≤
        ((allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet l v)).length := by
      apply length_filter_le_of_inj
        (fun v : Fin n => if h : v.val < p * p then ⟨v.val, h⟩ else ⟨0, Nat.mul_pos hp0 hp0⟩)
      · exact hnd
      · intro v hv
        have hv' := (List.mem_filter.mp hv).2
        have hv1 := ((Bool.and_eq_true _ _).mp hv').1
        have hv2 := ((Bool.and_eq_true _ _).mp hv').2
        have hlt : v.val < p * p := by unfold liftParabola at hv1; split at hv1 <;> simp_all
        simp only [hlt, ↓reduceDIte]
        apply List.mem_filter.mpr
        refine ⟨mem_allFin _, ?_⟩
        unfold liftParabola at hv1; unfold liftLine at hv2
        simp only [hlt, ↓reduceDIte] at hv1 hv2
        simp [hv1, hv2]
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hv1).2).1
        have h2 := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hv2).2).1
        have hlt1 : v1.val < p * p := by unfold liftParabola at h1; split at h1 <;> simp_all
        have hlt2 : v2.val < p * p := by unfold liftParabola at h2; split at h2 <;> simp_all
        simp only [hlt1, hlt2, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj heq)
    exact Nat.le_trans hle (parabola_line_inter_le_two hp idx l)
  | inr hE =>
    -- extraEdge u = {u} ∪ {0, ..., p-2} ⊆ {u} ∪ vertical line V_0 (since v < p-1 => ptX p v = 0)!
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hE
    have hu_ge : p * p ≤ u.val := of_decide_eq_true (List.mem_filter.mp hu).2
    let v0Line : LineIdx p := Sum.inr ⟨0, hp0⟩
    have hle : ((allFin n).filter (fun v => liftParabola idx v && extraEdge (p := p) u v)).length ≤
        ((allFin (p * p)).filter (fun v => parabolaSet idx v && lineSet v0Line v)).length := by
      apply length_filter_le_of_inj
        (fun v : Fin n => if h : v.val < p * p then ⟨v.val, h⟩ else ⟨0, Nat.mul_pos hp0 hp0⟩)
      · exact hnd
      · intro v hv
        have hv' := (List.mem_filter.mp hv).2
        have hv1 := ((Bool.and_eq_true _ _).mp hv').1
        have hv2 := ((Bool.and_eq_true _ _).mp hv').2
        have hlt : v.val < p * p := by unfold liftParabola at hv1; split at hv1 <;> simp_all
        simp only [hlt, ↓reduceDIte]
        apply List.mem_filter.mpr
        refine ⟨mem_allFin _, ?_⟩
        unfold liftParabola at hv1; simp only [hlt, ↓reduceDIte] at hv1
        unfold extraEdge at hv2
        have hvltp : v.val < p - 1 := by
          cases (Bool.or_eq_true _ _).mp hv2 with
          | inl hvu => have : v = u := of_decide_eq_true hvu; rw [this] at hlt; omega
          | inr h => exact of_decide_eq_true h
        have hline : lineSet v0Line ⟨v.val, hlt⟩ = true := by
          unfold v0Line lineSet ptX; dsimp only
          have : v.val / p = 0 := Nat.div_eq_of_lt (by omega)
          simp [this]
        simp [hv1, hline]
      · intro v1 hv1 v2 hv2 heq
        have h1 := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hv1).2).1
        have h2 := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hv2).2).1
        have hlt1 : v1.val < p * p := by unfold liftParabola at h1; split at h1 <;> simp_all
        have hlt2 : v2.val < p * p := by unfold liftParabola at h2; split at h2 <;> simp_all
        simp only [hlt1, hlt2, ↓reduceDIte] at heq
        exact Fin.ext (Fin.mk.inj heq)
    exact Nat.le_trans hle (parabola_line_inter_le_two hp idx v0Line)

theorem l1Diversity_restrict {m n d : Nat} (hmn : m ≤ n)
    (phi : Fin n → Fin d → Q) (A : Fin m → Bool) :
    let liftA : Fin n → Bool := fun v => if h : v.val < m then A ⟨v.val, h⟩ else false
    let phiRes : Fin m → Fin d → Q := fun v i => phi ⟨v.val, Nat.lt_of_lt_of_le v.isLt hmn⟩ i
    Q.eqv (l1Diversity phi liftA) (l1Diversity phiRes A) := by
  dsimp only
  unfold l1Diversity
  apply listSumQ_eqv_of_forall2
  apply forall2_map
  intro i _
  -- Show coordSpread matches because the two filtered point sets have the exact same values
  unfold coordSpread
  dsimp only
  have hle_max : ∀ (l : List Q) (q : Q), q ∈ l → Q.le q (listMaxQ l) := by
    intro l q hq; induction l with
    | nil => nomatch hq
    | cons x xs ih =>
      cases hq with
      | head => exact Q.le_max_left q (listMaxQ xs)
      | tail _ h' => exact Q.le_trans (ih h') (Q.le_max_right x (listMaxQ xs))
  have hmax_le : ∀ (l : List Q) (b : Q), Q.le (Q.ofNat 0) b → (∀ q ∈ l, Q.le q b) → Q.le (listMaxQ l) b := by
    intro l b hb h; induction l with
    | nil => exact hb
    | cons x xs ih => exact Q.max_le (h x (List.Mem.head _)) (ih (fun y hy => h y (List.Mem.tail _ hy)))
  have hmax_nonneg : ∀ (l : List Q), Q.le (Q.ofNat 0) (listMaxQ l) := by
    intro l; induction l with
    | nil => exact Q.le_refl _
    | cons x xs ih => exact Q.le_trans ih (Q.le_max_right x (listMaxQ xs))
  apply Int.le_antisymm
  · apply hmax_le _ _ (hmax_nonneg _)
    intro q hq
    obtain ⟨a, ha, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq'
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    have hal : a.val < m := by split at ha' <;> simp_all
    have hbl : b.val < m := by split at hb' <;> simp_all
    simp only [hal, ↓reduceDIte] at ha'
    simp only [hbl, ↓reduceDIte] at hb'
    apply hle_max
    apply List.mem_flatMap.mpr
    refine ⟨⟨a.val, hal⟩, List.mem_filter.mpr ⟨mem_allFin _, ha'⟩, List.mem_map.mpr ⟨⟨b.val, hbl⟩, List.mem_filter.mpr ⟨mem_allFin _, hb'⟩, ?_⟩⟩
    rfl
  · apply hmax_le _ _ (hmax_nonneg _)
    intro q hq
    obtain ⟨a, ha, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq'
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    let a' : Fin n := ⟨a.val, Nat.lt_of_lt_of_le a.isLt hmn⟩
    let b' : Fin n := ⟨b.val, Nat.lt_of_lt_of_le b.isLt hmn⟩
    apply hle_max
    apply List.mem_flatMap.mpr
    refine ⟨a', List.mem_filter.mpr ⟨mem_allFin a', by simp [a', a.isLt, ha']⟩,
      List.mem_map.mpr ⟨b', List.mem_filter.mpr ⟨mem_allFin b', by simp [b', b.isLt, hb']⟩, rfl⟩⟩

/-- Main Theorem A2: For every odd prime p >= 3 and every n >= p^2, there exists a
    p-uniform hypergraph on Fin n whose hypergraph Steiner diversity satisfies all
    diversity axioms (IsDiversity) and requires l_1 embedding distortion >= (p + 1) / 4.
    This proves that the linear-in-k dependence of Theorem 3 (O(k log n)) in Bryant & Tupper
    (arXiv:1712.01960, Section 2.3) is sharp up to the log n factor for all k = p <= sqrt(n). -/
theorem hypergraph_steiner_k_uniform_lb {p n : Nat} (hp : NatPrime p) (hp3 : 3 ≤ p) (hn : p * p ≤ n) :
    ∃ (edges : List (Fin n → Bool)) (hcov : HasGlobalCover edges),
      (∀ e ∈ edges, subsetCard e = p) ∧
      IsDiversity (hypergraphSteinerDiv edges hcov) ∧
      (∀ (d : Nat) (phi : Fin n → Fin d → Q) (c1 c2 : Q),
        HasDistortion (hypergraphSteinerDiv edges hcov) phi c1 c2 →
        Q.le (Q.mkFrac ((p + 1 : Nat) : Int) 4 (by omega)) (Q.mul c1 c2)) := by
  have hp0 : 0 < p := by omega
  let edges := extEdges p n
  let hcov := extEdges_hasGlobalCover hp3 hn
  refine ⟨edges, hcov, extEdges_uniform hp3 hn, hypergraphSteinerDiv_isDiversity edges hcov, ?_⟩
  intro d phi c1 c2 hdist
  obtain ⟨hc1pos, hc2pos, hbound⟩ := hdist
  -- Restrict phi to Fin (p * p) and apply our Master Cut-Ratio Lemma on F_p^2!
  let phiRes : Fin (p * p) → Fin d → Q := fun v i => phi ⟨v.val, Nat.lt_of_lt_of_le v.isLt hn⟩ i
  let δExt := hypergraphSteinerDiv edges hcov
  let δRes : (Fin (p * p) → Bool) → Q := fun A =>
    δExt (fun v => if h : v.val < p * p then A ⟨v.val, h⟩ else false)
  have hdistRes : HasDistortion δRes phiRes c1 c2 := by
    refine ⟨hc1pos, hc2pos, fun A => ?_⟩
    have hEq := l1Diversity_restrict hn phi A
    have ⟨hb1, hb2⟩ := hbound (fun v => if h : v.val < p * p then A ⟨v.val, h⟩ else false)
    exact ⟨Q.le_trans hb1 (Q.le_of_eqv (Q.mul_eqv_mul_left hEq)),
           Q.le_trans (Q.le_of_eqv (Q.eqv_symm hEq)) hb2⟩
  let Ylist := (allParabolas p).map parabolaSet
  let Zlist := (allLines p).map lineSet
  let a := p * (p + 1)
  let b := 2 * ((p - 1) * (p * p))
  have hcut : ∀ S : Fin (p * p) → Bool,
      (Ylist.filter (fun A => isCut S A)).length * a ≤
      (Zlist.filter (fun A => isCut S A)).length * b := by
    intro S
    have hY : (Ylist.filter (fun A => isCut S A)).length =
        ((allParabolas p).filter (fun idx => isCut S (parabolaSet idx))).length := by
      simp only [Ylist, List.filter_map, List.length_map]; rfl
    have hZ : (Zlist.filter (fun A => isCut S A)).length =
        ((allLines p).filter (fun l => isCut S (lineSet l))).length := by
      simp only [Zlist, List.filter_map, List.length_map]; rfl
    rw [hY, hZ]
    have h := affine_cut_ratio hp hp3 S
    have hR : ((allLines p).filter (fun l => isCut S (lineSet l))).length * b =
        2 * ((allLines p).filter (fun l => isCut S (lineSet l))).length * ((p - 1) * (p * p)) := by
      dsimp only [b]; ac_rfl
    rw [hR]; exact h
  have hmain := distortion_lb_of_cut_ratio δRes phiRes c1 c2 hdistRes Ylist Zlist a b hcut
  -- On every lifted line, δRes (lineSet l) = 1
  have hline_eq : ∀ l : LineIdx p, δRes (lineSet l) = Q.ofNat 1 := by
    intro l
    change hypergraphSteinerDiv edges hcov (liftLine l) = Q.ofNat 1
    unfold hypergraphSteinerDiv
    congr 1
    have hmem : liftLine (n := n) l ∈ edges := List.mem_append_left _ (List.mem_map.mpr ⟨l, mem_allLines l, rfl⟩)
    have hcard : subsetCard (liftLine (n := n) l) = p := extEdges_uniform hp3 hn (liftLine (n := n) l) hmem
    have hnot1 : ¬subsetCard (liftLine (n := n) l) ≤ 1 := by omega
    have hle1 : hypergraphSteinerNat edges hcov (liftLine (n := n) l) ≤ 1 := by
      apply hypergraphSteinerNat_le_of_cover (ls := [liftLine (n := n) l])
      refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · intro e he; cases he with | head => exact hmem | tail _ h => nomatch h
      · intro v hv; exact ⟨liftLine (n := n) l, List.Mem.head _, hv⟩
      · intro e1 h1 e2 h2
        cases h1 with
        | head => cases h2 with | head => exact EdgeReachable.refl (List.Mem.head _) | tail _ h => nomatch h
        | tail _ h => nomatch h
    have hge1 : 1 ≤ hypergraphSteinerNat edges hcov (liftLine (n := n) l) := by
      obtain ⟨ls, hlen, hne, _, _, _⟩ := hypergraphSteinerNat_exists_min edges hcov hnot1
      cases ls with | nil => exact absurd rfl hne | cons _ _ => simp at hlen; omega
    omega
  -- On every lifted parabola, 2 * δRes (parabolaSet idx) ≥ p + 1
  have hpar_lb : ∀ idx : ParIdx p,
      p + 1 ≤ 2 * hypergraphSteinerNat edges hcov (liftParabola idx) := by
    intro idx
    -- Card of liftParabola idx = p
    have hcard : subsetCard (liftParabola (n := n) idx) = p := by
      unfold subsetCard
      have hnd1 : ((allFin n).filter (liftParabola idx)).Nodup := (List.nodup_finRange n).filter _
      have hnd2 : ((allFin (p * p)).filter (parabolaSet idx)).Nodup := (List.nodup_finRange (p * p)).filter _
      have hle1 : ((allFin (p * p)).filter (parabolaSet idx)).length ≤ ((allFin n).filter (liftParabola idx)).length := by
        apply length_filter_le_of_inj (fun v : Fin (p * p) => (⟨v.val, Nat.lt_of_lt_of_le v.isLt hn⟩ : Fin n))
        · exact hnd2
        · intro v hv
          apply List.mem_filter.mpr
          refine ⟨mem_allFin _, ?_⟩
          unfold liftParabola; simp only [v.isLt, ↓reduceDIte]; exact (List.mem_filter.mp hv).2
        · intro v1 _ v2 _ h; exact Fin.ext (Fin.mk.inj h)
      have hle2 : ((allFin n).filter (liftParabola idx)).length ≤ ((allFin (p * p)).filter (parabolaSet idx)).length := by
        apply length_filter_le_of_inj (fun v : Fin n => if h : v.val < p * p then ⟨v.val, h⟩ else ⟨0, Nat.mul_pos hp0 hp0⟩)
        · exact hnd1
        · intro v hv
          have hv' := (List.mem_filter.mp hv).2
          have hlt : v.val < p * p := by unfold liftParabola at hv'; split at hv' <;> simp_all
          simp only [hlt, ↓reduceDIte]
          apply List.mem_filter.mpr
          refine ⟨mem_allFin _, ?_⟩
          unfold liftParabola at hv'; simp only [hlt, ↓reduceDIte] at hv'; exact hv'
        · intro v1 hv1 v2 hv2 heq
          have h1 := (List.mem_filter.mp hv1).2
          have h2 := (List.mem_filter.mp hv2).2
          have hlt1 : v1.val < p * p := by unfold liftParabola at h1; split at h1 <;> simp_all
          have hlt2 : v2.val < p * p := by unfold liftParabola at h2; split at h2 <;> simp_all
          simp only [hlt1, hlt2, ↓reduceDIte] at heq
          exact Fin.ext (Fin.mk.inj heq)
      have hpc : ((allFin (p * p)).filter (parabolaSet idx)).length = p := parabolaSet_card hp0 idx
      omega
    have hnot1 : ¬subsetCard (liftParabola (n := n) idx) ≤ 1 := by omega
    obtain ⟨ls, hlen, _, hedg, hcovL, _⟩ := hypergraphSteinerNat_exists_min edges hcov hnot1
    have hcov_le := cover_card_le_sum_inter (liftParabola (n := n) idx) ls hcovL
    have hsum_le : (ls.map (fun e => ((allFin n).filter (fun v => liftParabola idx v && e v)).length)).sum ≤
        2 * ls.length := by
      have h1 := list_sum_map_le
        (fun e => ((allFin n).filter (fun v => liftParabola idx v && e v)).length)
        (fun _ => 2) ls (fun e he => liftParabola_extEdge_inter_le_two (n := n) (e := e) hp hp3 idx (hedg e he))
      have h2 : (ls.map (fun _ => 2)).sum = 2 * ls.length := by
        have hgen : ∀ (l : List (Fin n → Bool)), (l.map (fun _ => 2)).sum = 2 * l.length := by
          intro l; induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
        exact hgen ls
      omega
    have hp_odd : p % 2 = 1 := by
      by_cases heven : p % 2 = 0
      · exfalso; cases hp.2 2 (Nat.dvd_of_mod_eq_zero heven) with | inl h => omega | inr h => omega
      · omega
    omega
  -- Combine just as in Theorem A1!
  have hY_lb : Q.le (Q.ofNat (((p - 1) * (p * p)) * (p + 1)))
      (Q.mul (Q.ofNat 2) (listSumQ (Ylist.map δRes))) := by
    have hmul2 := mul_listSumQ_eqv (Q.ofNat 2) (Ylist.map δRes)
    refine Q.le_trans ?_ (Q.le_of_eqv (Q.eqv_symm hmul2))
    have hterm : ∀ P ∈ Ylist, Q.le (Q.ofNat (p + 1)) (Q.mul (Q.ofNat 2) (δRes P)) := by
      intro P hP
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hP
      have hlb := hpar_lb idx
      have hmul : Q.eqv (Q.mul (Q.ofNat 2) (δRes (parabolaSet idx)))
          (Q.ofNat (2 * hypergraphSteinerNat edges hcov (liftParabola idx))) :=
        Q.ofNat_mul_eqv 2 _
      exact Q.le_trans (Q.ofNat_le_ofNat hlb) (Q.le_of_eqv (Q.eqv_symm hmul))
    have hsum_const : ∀ (l : List (Fin (p * p) → Bool)),
        (∀ P ∈ l, Q.le (Q.ofNat (p + 1)) (Q.mul (Q.ofNat 2) (δRes P))) →
        Q.le (Q.ofNat (l.length * (p + 1))) (listSumQ ((l.map δRes).map (Q.mul (Q.ofNat 2)))) := by
      intro l hl
      induction l with
      | nil => simp only [List.length_nil, Nat.zero_mul, List.map_nil, listSumQ]; exact Q.le_refl _
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, listSumQ]
        have hx := hl x (List.Mem.head _)
        have hxs := ih (fun y hy => hl y (List.Mem.tail _ hy))
        have hadd := Q.add_le_add hx hxs
        have hnat : (xs.length + 1) * (p + 1) = (p + 1) + xs.length * (p + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        rw [hnat]
        exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.ofNat_add_eqv (p + 1) (xs.length * (p + 1))))) hadd
    have h := hsum_const Ylist hterm
    have hlen : Ylist.length = (p - 1) * (p * p) := by simp only [Ylist, List.length_map, allParabolas_length]
    rw [hlen] at h; exact h
  have hZ_eq : Q.eqv (listSumQ (Zlist.map δRes)) (Q.ofNat a) := by
    have hall1 : ∀ q ∈ Zlist.map δRes, q = Q.ofNat 1 := by
      intro q hq
      obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hq
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hL
      exact hline_eq l
    have h := listSumQ_all_one (Zlist.map δRes) hall1
    have hlen : (Zlist.map δRes).length = a := by simp only [Zlist, List.length_map, allLines_length, a]
    rw [hlen] at h; exact h
  have h2_main := Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le 2)) hmain
  have hLHS_le : Q.le (Q.ofNat (a * (((p - 1) * (p * p)) * (p + 1))))
      (Q.mul (Q.ofNat 2) (Q.mul (Q.ofNat a) (listSumQ (Ylist.map δRes)))) := by
    have s1 := Q.mul_le_mul_of_nonneg_left (Q.ofNat_le_ofNat (Nat.zero_le a)) hY_lb
    have s2 := Q.ofNat_mul_eqv a (((p - 1) * (p * p)) * (p + 1))
    have s3 := Q.mul_left_comm_eqv (Q.ofNat a) (Q.ofNat 2) (listSumQ (Ylist.map δRes))
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm s2)) (Q.le_trans s1 (Q.le_of_eqv s3))
  have hRHS_eq : Q.eqv (Q.mul (Q.ofNat 2) (Q.mul (Q.mul c1 c2) (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δRes)))))
      (Q.mul (Q.mul c1 c2) (Q.ofNat (2 * (b * a)))) := by
    have t1 : Q.eqv (Q.mul (Q.ofNat b) (listSumQ (Zlist.map δRes))) (Q.ofNat (b * a)) :=
      Q.eqv_trans (Q.mul_eqv_mul_left hZ_eq) (Q.ofNat_mul_eqv b a)
    have t2 := Q.mul_eqv_mul_left (c := Q.mul c1 c2) t1
    have t3 := Q.mul_eqv_mul_left (c := Q.ofNat 2) t2
    have t4 := Q.mul_left_comm_eqv (Q.ofNat 2) (Q.mul c1 c2) (Q.ofNat (b * a))
    have t5 := Q.mul_eqv_mul_left (c := Q.mul c1 c2) (Q.ofNat_mul_eqv 2 (b * a))
    exact Q.eqv_trans t3 (Q.eqv_trans t4 t5)
  have hfinal := Q.le_trans hLHS_le (Q.le_trans h2_main (Q.le_of_eqv hRHS_eq))
  simp only [Q.le, Q.mkFrac, Q.mul, Q.ofNat, Nat.mul_one, Int.natCast_one, Int.mul_one,
    Int.natCast_mul] at hfinal ⊢
  let K : Nat := a * ((p - 1) * (p * p))
  have hKpos : (0 : Int) < (K : Int) := by
    have : 0 < K := Nat.mul_pos (Nat.mul_pos hp0 (by omega)) (Nat.mul_pos (by omega) (Nat.mul_pos hp0 hp0))
    omega
  have h1 : (((p + 1 : Nat) : Int) * ((c1.den : Int) * (c2.den : Int))) * (K : Int) =
      ((a : Int) * (((p - 1 : Nat) : Int) * ((p : Int) * (p : Int)) * ((p + 1 : Nat) : Int))) *
        ((c1.den : Int) * (c2.den : Int)) := by
    simp only [K, Int.natCast_mul]; ac_rfl
  have h2 : (c1.num * c2.num * ((4 : Nat) : Int)) * (K : Int) =
      c1.num * c2.num * (((2 : Nat) : Int) * ((b : Int) * (a : Int))) := by
    simp only [K, b, Int.natCast_mul]
    have h4 : ((4 : Nat) : Int) = ((2 : Nat) : Int) * ((2 : Nat) : Int) := rfl
    rw [h4]; ac_rfl
  exact Int.le_of_mul_le_mul_right (h1.symm ▸ h2.symm ▸ hfinal) hKpos

end Form20633

/-! ## Section 7: Axiom Verification -/

#print axioms Form20633.l1Diversity_as_cut_sum
#print axioms Form20633.hypergraphSteinerDiv_isDiversity
#print axioms Form20633.affine_plane_steiner_diversity_distortion_lb
#print axioms Form20633.hypergraph_steiner_k_uniform_lb
#print axioms Form20633.partition_combo_l1_distortion_le_two
#print axioms Form20633.discrete_diversity_distortion_lb
