/-!
# Higher-Dimensional Dedekind Sums over Multiplicative Subgroups:
# Exact Denominator Cancellation and Parity

Resolving the open problem posed by Stéphane R. Louboutin in
"On the denominator of Dedekind sums" (Bull. Korean Math. Soc. 56 (2019), No. 4, pp. 815–827,
Section 1, p. 816; HAL hal-02111805):
  "It would be worth to obtain similar results for the higher dimensional Dedekind sums
   introduced in [11] [D. Zagier, Higher dimensional Dedekind sums, Math. Ann. 202 (1973), 149–172]."

Pure standalone Lean 4 (`Init` only, zero external imports, zero incomplete proofs, zero custom axioms).
-/

namespace HigherDimDedekind

/-! ## Section 0: Elementary Modular Arithmetic Helpers -/

theorem mul_mod_left_eq (a b d : Nat) : ((a % d) * b) % d = (a * b) % d := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mul_mod_right_eq (a b d : Nat) : (a * (b % d)) % d = (a * b) % d := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem add_mod_left_eq (a b d : Nat) : ((a % d) + b) % d = (a + b) % d := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem nodup_map_of_inj_on {L : List Nat} (hnd : L.Nodup) (σ : Nat → Nat)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, σ a = σ b → a = b) : (L.map σ).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons]
    have ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hσ⟩
      have hxy : y = x := hinj y (List.Mem.tail _ hy) x (List.Mem.head _) hσ
      exact hx_not (hxy ▸ hy)
    · exact ih hnd_xs (fun a ha b hb => hinj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb))

/-! ## Section 1: Finite Sums over Ranges and Lists -/

/-- Sum of `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Sum of `f x` over `x ∈ L`. -/
def sumList : List Nat → (Nat → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_neg (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => -f i) = -sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.add_mul]

theorem sumRange_dvd {n : Nat} {c : Int} {f : Nat → Int} (h : ∀ i, i < n → c ∣ f i) :
    c ∣ sumRange n f := by
  induction n with
  | zero => exact Int.dvd_zero c
  | succ k ih =>
    simp only [sumRange]
    exact Int.dvd_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

theorem sumRange_split (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [sumRange]
    rw [ih]
    omega

theorem sumRange_reverse (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => f (n - 1 - i)) = sumRange n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : sumRange (k + 1) (fun i => f (k + 1 - 1 - i)) =
        sumRange (1 + k) (fun i => f (k - i)) := by
      rw [Nat.add_comm]
      exact sumRange_congr (fun i _ => by simp)
    rw [h1, sumRange_split 1 k]
    simp only [sumRange]
    have h2 : sumRange k (fun i => f (k - (1 + i))) = sumRange k (fun i => f (k - 1 - i)) := by
      exact sumRange_congr (fun i _ => by congr 1; omega)
    rw [h2, ih]
    have h3 : (0 : Int) + f (k - 0) = f k := by simp
    rw [h3]
    omega

theorem sumRange_mod2_add {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i % 2 = g i % 2) :
    sumRange n f % 2 = sumRange n g % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_single {n : Nat} (j : Nat) (hj : j < n) (f : Nat → Int)
    (h0 : ∀ i, i < n → i ≠ j → f i = 0) :
    sumRange n f = f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hjk : j = k
    · subst hjk
      have : sumRange j f = 0 := by
        rw [sumRange_congr (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))]
        exact sumRange_zero j
      omega
    · have hjlt : j < k := by omega
      have hfk : f k = 0 := h0 k (Nat.lt_succ_self k) (Ne.symm hjk)
      rw [ih hjlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne), hfk]
      omega

theorem sumList_zero (L : List Nat) : sumList L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [sumList, ih]

theorem sumList_congr {L : List Nat} {f g : Nat → Int} (h : ∀ x ∈ L, f x = g x) :
    sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem sumList_add (L : List Nat) (f g : Nat → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, ih]
    omega

theorem sumList_sub (L : List Nat) (f g : Nat → Int) :
    sumList L (fun x => f x - g x) = sumList L f - sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, ih]
    omega

theorem sumList_neg (L : List Nat) (f : Nat → Int) :
    sumList L (fun x => -f x) = -sumList L f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, ih]
    omega

theorem sumList_mul_left (L : List Nat) (c : Int) (f : Nat → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, Int.mul_add]

theorem sumList_const (L : List Nat) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, List.length_cons, ih]
    have : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]
    omega

theorem sumList_swap_sumRange (n : Nat) (L : List Nat) (f : Nat → Nat → Int) :
    sumRange n (fun i => sumList L (fun x => f i x)) =
    sumList L (fun x => sumRange n (fun i => f i x)) := by
  induction L with
  | nil => simp [sumList, sumRange_zero]
  | cons x xs ih =>
    simp only [sumList]
    rw [sumRange_add, ih]

theorem sumList_erase_add {L : List Nat} {x : Nat} (hx : x ∈ L) (f : Nat → Int) :
    sumList L f = f x + sumList (L.erase x) f := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy
      simp [sumList, List.erase]
    · have hne : (y == x) = false := beq_false_of_ne hxy
      simp only [List.erase, hne, sumList]
      have hxys : x ∈ ys := by
        cases hx with
        | head => exact absurd rfl hxy
        | tail _ h => exact h
      rw [ih hxys]
      omega

theorem sumList_eq_of_nodup_equiv {L1 L2 : List Nat} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (heq : ∀ x, x ∈ L1 ↔ x ∈ L2) (f : Nat → Int) :
    sumList L1 f = sumList L2 f := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons y ys =>
      have : y ∈ ([] : List Nat) := (heq y).mpr (List.Mem.head _)
      cases this
  | cons x xs ih =>
    have hx2 : x ∈ L2 := (heq x).mp (List.Mem.head _)
    rw [sumList, sumList_erase_add hx2]
    have hnodup_xs : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx_not_xs : x ∉ xs := (List.nodup_cons.mp h1).1
    have hnodup_er : (L2.erase x).Nodup := h2.erase x
    have heq' : ∀ y, y ∈ xs ↔ y ∈ L2.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
        have hy2 : y ∈ L2 := (heq y).mp (List.Mem.tail _ hy)
        exact (List.mem_erase_of_ne hne).mpr hy2
      · intro hy
        have hne : y ≠ x := by
          intro h
          subst h
          exact List.Nodup.not_mem_erase h2 hy
        have hy2 : y ∈ L2 := List.mem_of_mem_erase hy
        have hy1 : y ∈ x :: xs := (heq y).mpr hy2
        cases hy1 with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    rw [ih hnodup_xs hnodup_er heq']

theorem sumList_bijection {L : List Nat} (hnd : L.Nodup)
    (σ τ : Nat → Nat)
    (hσ_mem : ∀ x ∈ L, σ x ∈ L)
    (hτ_mem : ∀ x ∈ L, τ x ∈ L)
    (hστ : ∀ x ∈ L, σ (τ x) = x)
    (hτσ : ∀ x ∈ L, τ (σ x) = x)
    (f : Nat → Int) :
    sumList L (fun x => f (σ x)) = sumList L f := by
  have hmap_sum : ∀ M : List Nat, sumList M (fun x => f (σ x)) = sumList (M.map σ) f := by
    intro M
    induction M with
    | nil => rfl
    | cons a as ih => simp [sumList, ih]
  rw [hmap_sum]
  have hnd_map : (L.map σ).Nodup := by
    apply nodup_map_of_inj_on hnd σ
    intro a ha b hb hab
    have := congrArg τ hab
    rw [hτσ a ha, hτσ b hb] at this
    exact this
  apply sumList_eq_of_nodup_equiv hnd_map hnd
  intro y
  constructor
  · intro hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hσ_mem x hx
  · intro hy
    exact List.mem_map.mpr ⟨τ y, hτ_mem y hy, hστ y hy⟩

theorem sumRange_eq_sumList_range (n : Nat) (f : Nat → Int) :
    sumRange n f = sumList (List.range n) f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumRange, ih, List.range_succ]
    have happ : ∀ (A B : List Nat), sumList (A ++ B) f = sumList A f + sumList B f := by
      intro A B
      induction A with
      | nil => simp [sumList]
      | cons a as iha => simp only [List.cons_append, sumList, iha]; omega
    rw [happ]
    simp [sumList]

theorem sumRange_bijection {d : Nat} (σ τ : Nat → Nat)
    (hσ_lt : ∀ x, x < d → σ x < d)
    (hτ_lt : ∀ x, x < d → τ x < d)
    (hστ : ∀ x, x < d → σ (τ x) = x)
    (hτσ : ∀ x, x < d → τ (σ x) = x)
    (f : Nat → Int) :
    sumRange d (fun x => f (σ x)) = sumRange d f := by
  rw [sumRange_eq_sumList_range, sumRange_eq_sumList_range]
  exact sumList_bijection List.nodup_range σ τ
    (fun x hx => List.mem_range.mpr (hσ_lt x (List.mem_range.mp hx)))
    (fun x hx => List.mem_range.mpr (hτ_lt x (List.mem_range.mp hx)))
    (fun x hx => hστ x (List.mem_range.mp hx))
    (fun x hx => hτσ x (List.mem_range.mp hx))
    f

/-! ## Section 2: Multiplicative Subgroups Modulo `d` -/

/-- A finite subgroup `H` of the multiplicative group `(ℤ/dℤ)*`. -/
structure SubgroupMod (d : Nat) where
  elems : List Nat
  nodup : elems.Nodup
  in_range : ∀ h ∈ elems, 1 ≤ h ∧ h < d
  coprime : ∀ h ∈ elems, Nat.gcd h d = 1
  one_mem : 1 ∈ elems
  mul_mem : ∀ a ∈ elems, ∀ b ∈ elems, (a * b) % d ∈ elems
  inv_fn : Nat → Nat
  inv_mem : ∀ h ∈ elems, inv_fn h ∈ elems
  inv_mul : ∀ h ∈ elems, (h * inv_fn h) % d = 1

/-- Subgroup trace `T(H, d) = ∑_{h ∈ H} h` (as a natural number). -/
def traceNat {d : Nat} (H : SubgroupMod d) : Nat :=
  H.elems.foldr (· + ·) 0

theorem traceNat_eq_sumList {d : Nat} (H : SubgroupMod d) :
    (traceNat H : Int) = sumList H.elems (fun h => (h : Int)) := by
  unfold traceNat
  induction H.elems with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr, sumList]
    omega

theorem subgroup_inv_mul_left {d : Nat} (H : SubgroupMod d) {h : Nat} (hh : h ∈ H.elems) :
    (H.inv_fn h * h) % d = 1 := by
  rw [Nat.mul_comm]
  exact H.inv_mul h hh

theorem subgroup_inv_inv {d : Nat} (H : SubgroupMod d) {h : Nat} (hh : h ∈ H.elems) :
    H.inv_fn (H.inv_fn h) = h := by
  have h1 := H.inv_mul (H.inv_fn h) (H.inv_mem h hh)
  have hr1 := H.in_range h hh
  have hr2 := H.in_range (H.inv_fn (H.inv_fn h)) (H.inv_mem _ (H.inv_mem h hh))
  have hmod : h % d = H.inv_fn (H.inv_fn h) % d := by
    calc h % d = (h * 1) % d := by rw [Nat.mul_one]
      _ = (h * ((H.inv_fn h * H.inv_fn (H.inv_fn h)) % d)) % d := by rw [h1]
      _ = (h * (H.inv_fn h * H.inv_fn (H.inv_fn h))) % d := mul_mod_right_eq _ _ _
      _ = ((h * H.inv_fn h) * H.inv_fn (H.inv_fn h)) % d := by rw [Nat.mul_assoc]
      _ = (((h * H.inv_fn h) % d) * H.inv_fn (H.inv_fn h)) % d := (mul_mod_left_eq _ _ _).symm
      _ = (1 * H.inv_fn (H.inv_fn h)) % d := by rw [H.inv_mul h hh]
      _ = H.inv_fn (H.inv_fn h) % d := by rw [Nat.one_mul]
  rw [Nat.mod_eq_of_lt hr1.2, Nat.mod_eq_of_lt hr2.2] at hmod
  exact hmod.symm

theorem subgroup_mul_bijection {d : Nat} (H : SubgroupMod d)
    {a : Nat} (ha : a ∈ H.elems) (f : Nat → Int) :
    sumList H.elems (fun h => f ((a * h) % d)) = sumList H.elems f := by
  apply sumList_bijection H.nodup
    (fun h => (a * h) % d) (fun h => (H.inv_fn a * h) % d)
  · intro x hx; exact H.mul_mem a ha x hx
  · intro x hx; exact H.mul_mem (H.inv_fn a) (H.inv_mem a ha) x hx
  · intro x hx
    have hrx := H.in_range x hx
    calc (a * ((H.inv_fn a * x) % d)) % d
        = (a * (H.inv_fn a * x)) % d := mul_mod_right_eq _ _ _
      _ = ((a * H.inv_fn a) * x) % d := by rw [Nat.mul_assoc]
      _ = (((a * H.inv_fn a) % d) * x) % d := (mul_mod_left_eq _ _ _).symm
      _ = (1 * x) % d := by rw [H.inv_mul a ha]
      _ = x % d := by rw [Nat.one_mul]
      _ = x := Nat.mod_eq_of_lt hrx.2
  · intro x hx
    have hrx := H.in_range x hx
    calc (H.inv_fn a * ((a * x) % d)) % d
        = (H.inv_fn a * (a * x)) % d := mul_mod_right_eq _ _ _
      _ = ((H.inv_fn a * a) * x) % d := by rw [Nat.mul_assoc]
      _ = (((H.inv_fn a * a) % d) * x) % d := (mul_mod_left_eq _ _ _).symm
      _ = (1 * x) % d := by rw [subgroup_inv_mul_left H ha]
      _ = x % d := by rw [Nat.one_mul]
      _ = x := Nat.mod_eq_of_lt hrx.2

theorem subgroup_inv_bijection {d : Nat} (H : SubgroupMod d) (f : Nat → Int) :
    sumList H.elems (fun h => f (H.inv_fn h)) = sumList H.elems f := by
  exact sumList_bijection H.nodup H.inv_fn H.inv_fn
    (fun x hx => H.inv_mem x hx)
    (fun x hx => H.inv_mem x hx)
    (fun x hx => subgroup_inv_inv H hx)
    (fun x hx => subgroup_inv_inv H hx)
    f

/-- **Theorem 1 (Louboutin Lemma 5(ii)):** If `|H| > 1`, then `gcd(d, T(H, d)) > 1`. -/
theorem subgroup_trace_gcd_gt_one {d : Nat} (hd : 2 ≤ d) (H : SubgroupMod d)
    (hgt : 1 < H.elems.length) : 1 < Nat.gcd d (traceNat H) := by
  have hex : ∃ a ∈ H.elems, a ≠ 1 := by
    have hnd := H.nodup
    generalize hL : H.elems = L at hgt hnd ⊢
    cases L with
    | nil => simp at hgt
    | cons x xs =>
      cases xs with
      | nil => simp at hgt
      | cons y ys =>
        by_cases hx1 : x = 1
        · refine ⟨y, List.Mem.tail _ (List.Mem.head _), ?_⟩
          intro hy1
          rw [hx1, hy1] at hnd
          exact (List.nodup_cons.mp hnd).1 (List.Mem.head _)
        · exact ⟨x, List.Mem.head _, hx1⟩
  rcases hex with ⟨a, ha, ha1⟩
  have hra := H.in_range a ha
  have hdvd_int : (d : Int) ∣ ((a : Int) - 1) * (traceNat H : Int) := by
    have hmul : sumList H.elems (fun h => (((a * h) % d : Nat) : Int)) = (traceNat H : Int) := by
      rw [traceNat_eq_sumList]
      exact subgroup_mul_bijection H ha (fun h => (h : Int))
    have hdiff : ((a : Int) - 1) * (traceNat H : Int) =
        sumList H.elems (fun h => (a : Int) * (h : Int) - (((a * h) % d : Nat) : Int)) := by
      rw [sumList_sub, sumList_mul_left, hmul, ← traceNat_eq_sumList]
      rw [Int.sub_mul, Int.one_mul]
    rw [hdiff]
    have hsum_dvd : ∀ L : List Nat,
        (∀ x ∈ L, (d : Int) ∣ (a : Int) * (x : Int) - (((a * x) % d : Nat) : Int)) →
        (d : Int) ∣ sumList L (fun x => (a : Int) * (x : Int) - (((a * x) % d : Nat) : Int)) := by
      intro L hL
      induction L with
      | nil => exact Int.dvd_zero _
      | cons x xs ih =>
        simp only [sumList]
        exact Int.dvd_add (hL x (List.Mem.head _)) (ih (fun y hy => hL y (List.Mem.tail _ hy)))
    apply hsum_dvd
    intro x _
    refine ⟨((a * x) / d : Nat), ?_⟩
    have hdiv := Nat.div_add_mod (a * x) d
    have hdiv_int : (d : Int) * (((a * x) / d : Nat) : Int) + (((a * x) % d : Nat) : Int) =
        (a : Int) * (x : Int) := by
      have := congrArg (fun n : Nat => (n : Int)) hdiv
      exact this
    omega
  have hdvd_nat : d ∣ (a - 1) * traceNat H := by
    have h1 : ((a : Int) - 1) * (traceNat H : Int) = (((a - 1) * traceNat H : Nat) : Int) := by
      have : (a : Int) - 1 = ((a - 1 : Nat) : Int) := by omega
      rw [this]; rfl
    rw [h1] at hdvd_int
    exact Int.ofNat_dvd.mp hdvd_int
  have hgcd_pos : 0 < Nat.gcd d (traceNat H) := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hgcd1 : Nat.gcd d (traceNat H) = 1
  · have hcop : Nat.Coprime d (traceNat H) := hgcd1
    have hdvd_a1 : d ∣ (a - 1) := by
      rw [Nat.mul_comm] at hdvd_nat
      exact hcop.dvd_of_dvd_mul_left hdvd_nat
    have hle_a1 : d ≤ a - 1 := Nat.le_of_dvd (by omega) hdvd_a1
    omega
  · omega

/-- For prime `p` and `|H| > 1`, `p ∣ traceNat H`. -/
theorem prime_dvd_trace {p : Nat} (hp : 2 ≤ p)
    (hprime : ∀ k, k ∣ p → k = 1 ∨ k = p)
    (H : SubgroupMod p) (hgt : 1 < H.elems.length) :
    p ∣ traceNat H := by
  have h1 := subgroup_trace_gcd_gt_one hp H hgt
  have h2 := Nat.gcd_dvd_left p (traceNat H)
  cases hprime _ h2 with
  | inl heq => omega
  | inr heq =>
    have h3 : Nat.gcd p (traceNat H) ∣ traceNat H := Nat.gcd_dvd_right p (traceNat H)
    rcases h3 with ⟨q, hq⟩
    rw [heq] at hq
    exact ⟨q, hq⟩

/-! ## Section 3: Higher-Dimensional Dedekind Sums via Circular Convolution -/

/-- Centered residue function `v_1(x) = 2(x mod d) - d` for `x ≢ 0 (mod d)`, and `0` for `x ≡ 0 (mod d)`. -/
def v1 (d : Nat) (x : Nat) : Int :=
  if x % d == 0 then 0 else 2 * ((x % d : Nat) : Int) - (d : Int)

/-- Centered residue function `v_h(x) = v_1(h⁻¹ x mod d)` for `h ∈ H`. -/
def vh {d : Nat} (H : SubgroupMod d) (h : Nat) (x : Nat) : Int :=
  v1 d (H.inv_fn h * x)

/-- Subgroup-averaged centered residue `V_H(x) = ∑_{h ∈ H} v_h(x)`. -/
def VH {d : Nat} (H : SubgroupMod d) (x : Nat) : Int :=
  sumList H.elems (fun h => vh H h x)

/-- Circular convolution `(f * g)(r) = ∑_{x=0}^{d-1} f(x) g((r + d - x % d) % d)`. -/
def conv (d : Nat) (f g : Nat → Int) (r : Nat) : Int :=
  sumRange d (fun x => f x * g ((r + d - x % d) % d))

/-- `k`-fold circular convolution power of `f` modulo `d`. -/
def convPow (d : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0, r => if r % d == 0 then 1 else 0
  | k + 1, r => conv d (convPow d f k) f r

/-- The integer-cleared full subgroup `2m`-dimensional Dedekind sum:
    `I_full d H m = (2d)^(2m) * S_{2m}^full(H, d) = d^(2m-1) * ∑_{h_2,...,h_{2m} ∈ H} d(d; 1, h_2, ..., h_{2m})`.
    For `m = 1`, `I_full d H 1 = -4 d^2 S(H, d)` where `S(H, d) = ∑_{h ∈ H} s(h, d)`. -/
def I_full (d : Nat) (H : SubgroupMod d) (m : Nat) : Int :=
  conv d (v1 d) (convPow d (VH H) (2 * m - 1)) 0

theorem v1_mod (d x : Nat) : v1 d (x % d) = v1 d x := by
  simp [v1]

theorem v1_zero (d : Nat) : v1 d 0 = 0 := by
  simp [v1]

theorem v1_neg {d : Nat} (hd : 0 < d) (x : Nat) :
    v1 d ((d - x % d) % d) = -v1 d x := by
  unfold v1
  by_cases hx : x % d = 0
  · simp [hx]
  · have hlt : x % d < d := Nat.mod_lt x hd
    have hsub_lt : d - x % d < d := by omega
    have hmod1 : (d - x % d) % d = d - x % d := Nat.mod_eq_of_lt hsub_lt
    have hne1 : ((d - x % d) % d == 0) = false := by
      rw [hmod1]; exact beq_false_of_ne (by omega)
    have hne2 : (x % d == 0) = false := beq_false_of_ne hx
    simp only [Nat.mod_mod, hne1, hne2, Bool.false_eq_true, ↓reduceIte]
    rw [hmod1]
    omega

theorem vh_mod {d : Nat} (H : SubgroupMod d) (h x : Nat) :
    vh H h (x % d) = vh H h x := by
  unfold vh v1
  rw [mul_mod_right_eq]

theorem VH_mod {d : Nat} (H : SubgroupMod d) (x : Nat) :
    VH H (x % d) = VH H x := by
  unfold VH
  exact sumList_congr (fun h _ => vh_mod H h x)

theorem VH_zero {d : Nat} (H : SubgroupMod d) : VH H 0 = 0 := by
  unfold VH vh v1
  have : ∀ h ∈ H.elems,
      (if H.inv_fn h * 0 % d == 0 then (0 : Int) else 2 * ↑(H.inv_fn h * 0 % d) - ↑d) = 0 := by
    intro h _; simp
  rw [sumList_congr this]
  exact sumList_zero _

/-- Helper: if `(a + b) % d = 0`, `a < d`, `0 < b`, `b < d`, then `a = d - b`. -/
theorem mod_complement {d a b : Nat} (ha : a < d) (hb1 : 0 < b) (hb2 : b < d)
    (hsum : (a + b) % d = 0) : a = d - b := by
  have hdvd : d ∣ (a + b) := Nat.dvd_of_mod_eq_zero hsum
  rcases hdvd with ⟨k, hk⟩
  have hk1 : k = 1 := by
    by_cases hk0 : k = 0
    · rw [hk0, Nat.mul_zero] at hk; omega
    · by_cases hk2 : k ≥ 2
      · have : d * k ≥ d * 2 := Nat.mul_le_mul_left d hk2
        omega
      · omega
  rw [hk1, Nat.mul_one] at hk
  omega

theorem VH_neg {d : Nat} (hd : 0 < d) (H : SubgroupMod d) (x : Nat) :
    VH H ((d - x % d) % d) = -VH H x := by
  unfold VH
  rw [← sumList_neg]
  apply sumList_congr
  intro h _
  unfold vh
  have hmod : (H.inv_fn h * ((d - x % d) % d)) % d = (d - (H.inv_fn h * x) % d) % d := by
    rw [mul_mod_right_eq]
    have h2 : H.inv_fn h * (d - x % d) + H.inv_fn h * (x % d) = H.inv_fn h * d := by
      rw [← Nat.mul_add]
      have : d - x % d + x % d = d := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt x hd))
      rw [this]
    have hsum0 : (H.inv_fn h * (d - x % d) + H.inv_fn h * (x % d)) % d = 0 := by
      rw [h2]; exact Nat.mul_mod_left _ _
    rw [Nat.add_mod, mul_mod_right_eq] at hsum0
    by_cases h0 : (H.inv_fn h * x) % d = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self]
      rw [h0, Nat.add_zero, Nat.mod_mod] at hsum0
      exact hsum0
    · have hlt : (H.inv_fn h * x) % d < d := Nat.mod_lt _ hd
      have hsub : d - (H.inv_fn h * x) % d < d := by omega
      rw [Nat.mod_eq_of_lt hsub]
      exact mod_complement (Nat.mod_lt _ hd) (Nat.pos_of_ne_zero h0) hlt hsum0
  rw [← v1_mod, hmod, v1_neg hd]

/-- `V_H(a * x) = V_H(x)` for all `a ∈ H`. -/
theorem VH_mul_invariant {d : Nat} (H : SubgroupMod d)
    {a : Nat} (ha : a ∈ H.elems) (x : Nat) :
    VH H (a * x) = VH H x := by
  unfold VH
  have h1 : sumList H.elems (fun h => vh H h (a * x)) =
      sumList H.elems (fun h => v1 d (h * (a * x))) := by
    unfold vh
    exact subgroup_inv_bijection H (fun h => v1 d (h * (a * x)))
  have h2 : sumList H.elems (fun h => vh H h x) =
      sumList H.elems (fun h => v1 d (h * x)) := by
    unfold vh
    exact subgroup_inv_bijection H (fun h => v1 d (h * x))
  rw [h1, h2]
  have h3 : sumList H.elems (fun h => v1 d (h * (a * x))) =
      sumList H.elems (fun h => v1 d (((a * h) % d) * x)) := by
    apply sumList_congr
    intro h _
    rw [← v1_mod, ← v1_mod d (((a * h) % d) * x)]
    congr 1
    rw [mul_mod_left_eq, Nat.mul_comm a h, Nat.mul_assoc]
  rw [h3]
  exact subgroup_mul_bijection H ha (fun h => v1 d (h * x))

/-- **Theorem 2:** If `-1 ∈ H` (i.e. `d - 1 ∈ H.elems`), then `V_H(x) = 0` for all `x`,
    hence `I_full d H m = 0` for all `m ≥ 1`. -/
theorem neg_one_mem_VH_zero {d : Nat} (hd : 2 ≤ d) (H : SubgroupMod d)
    (hneg : d - 1 ∈ H.elems) (x : Nat) : VH H x = 0 := by
  have h1 := VH_mul_invariant H hneg x
  have h2 := VH_neg (by omega) H x
  have hmod : ((d - 1) * x) % d = (d - x % d) % d := by
    rw [← mul_mod_right_eq]
    by_cases hx : x % d = 0
    · rw [hx, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
    · have hlt : x % d < d := Nat.mod_lt x (by omega)
      have hsub : d - x % d < d := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have heq : (d - 1) * (x % d) + (x % d) = d * (x % d) := by
        have : (d - 1) * (x % d) + 1 * (x % d) = (d - 1 + 1) * (x % d) :=
          (Nat.add_mul (d - 1) 1 (x % d)).symm
        rw [Nat.one_mul, Nat.sub_add_cancel (by omega)] at this
        exact this
      have hsum0 : ((d - 1) * (x % d) + x % d) % d = 0 := by
        rw [heq]; exact Nat.mul_mod_right d (x % d)
      rw [Nat.add_mod, Nat.mod_eq_of_lt hlt] at hsum0
      exact mod_complement (Nat.mod_lt _ (by omega)) (Nat.pos_of_ne_zero hx) hlt hsum0
  rw [← VH_mod H ((d - 1) * x), hmod, h2] at h1
  omega

theorem convPow_zero_of_zero {d : Nat} (f : Nat → Int) (hf : ∀ x, f x = 0)
    (k : Nat) (hk : 1 ≤ k) (r : Nat) : convPow d f k r = 0 := by
  cases k with
  | zero => omega
  | succ j =>
    unfold convPow conv
    rw [sumRange_congr (g := fun _ => 0) (fun x _ => by simp [hf])]
    exact sumRange_zero d

theorem neg_one_mem_vanishes {d : Nat} (hd : 2 ≤ d) (H : SubgroupMod d)
    (hneg : d - 1 ∈ H.elems) (m : Nat) (hm : 1 ≤ m) :
    I_full d H m = 0 := by
  unfold I_full conv
  have h0 : ∀ r, convPow d (VH H) (2 * m - 1) r = 0 :=
    convPow_zero_of_zero (VH H) (neg_one_mem_VH_zero hd H hneg) (2 * m - 1) (by omega)
  rw [sumRange_congr (g := fun _ => 0) (fun x _ => by simp [h0])]
  exact sumRange_zero d

/-! ## Section 4: Key Properties of `conv` and `convPow` -/

theorem conv_mod {d : Nat} (f g : Nat → Int) (r : Nat) :
    conv d f g (r % d) = conv d f g r := by
  unfold conv
  apply sumRange_congr
  intro x _
  congr 2
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hlt : x % d < d := Nat.mod_lt x (Nat.pos_of_ne_zero hd0)
    have h1 : r % d + d - x % d = r % d + (d - x % d) := by omega
    have h2 : r + d - x % d = r + (d - x % d) := by omega
    rw [h1, h2, add_mod_left_eq]

theorem convPow_mod {d : Nat} (f : Nat → Int) (k r : Nat) :
    convPow d f k (r % d) = convPow d f k r := by
  cases k with
  | zero => simp [convPow]
  | succ j => exact conv_mod _ _ _

theorem conv_mul_invariant {d : Nat} (hd : 2 ≤ d) (f g : Nat → Int)
    (a ainv : Nat) (hinv1 : (a * ainv) % d = 1) (hinv2 : (ainv * a) % d = 1)
    (hf : ∀ x, f (x % d) = f x) (hg : ∀ x, g (x % d) = g x) (r : Nat) :
    conv d (fun x => f (a * x)) (fun x => g (a * x)) r = conv d f g (a * r) := by
  unfold conv
  have hbij := sumRange_bijection (d := d)
    (fun x => (a * x) % d) (fun y => (ainv * y) % d)
    (fun x _ => Nat.mod_lt _ (by omega))
    (fun y _ => Nat.mod_lt _ (by omega))
    (fun x hx => by
      calc (a * ((ainv * x) % d)) % d
          = (a * (ainv * x)) % d := mul_mod_right_eq _ _ _
        _ = ((a * ainv) * x) % d := by rw [Nat.mul_assoc]
        _ = (((a * ainv) % d) * x) % d := (mul_mod_left_eq _ _ _).symm
        _ = (1 * x) % d := by rw [hinv1]
        _ = x % d := by rw [Nat.one_mul]
        _ = x := Nat.mod_eq_of_lt hx)
    (fun x hx => by
      calc (ainv * ((a * x) % d)) % d
          = (ainv * (a * x)) % d := mul_mod_right_eq _ _ _
        _ = ((ainv * a) * x) % d := by rw [Nat.mul_assoc]
        _ = (((ainv * a) % d) * x) % d := (mul_mod_left_eq _ _ _).symm
        _ = (1 * x) % d := by rw [hinv2]
        _ = x % d := by rw [Nat.one_mul]
        _ = x := Nat.mod_eq_of_lt hx)
    (fun y => f y * g ((a * r + d - y % d) % d))
  rw [← hbij]
  apply sumRange_congr
  intro x _
  dsimp only
  rw [hf (a * x)]
  congr 1
  rw [← hg (a * ((r + d - x % d) % d)), ← hg ((a * r + d - (a * x) % d % d) % d)]
  congr 1
  rw [mul_mod_right_eq, Nat.mod_mod]
  have hxlt : x % d < d := Nat.mod_lt x (by omega)
  have h2 : a * (r + d - x % d) + a * (x % d) = a * r + a * d := by
    rw [← Nat.mul_add]
    have : r + d - x % d + x % d = r + d := by omega
    rw [this, Nat.mul_add]
  have h3 : (a * (r + d - x % d) + a * (x % d)) % d = (a * r) % d := by
    rw [h2, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
  rw [Nat.add_mod, mul_mod_right_eq] at h3
  have hlt1 : (a * (r + d - x % d)) % d < d := Nat.mod_lt _ (by omega)
  have hlt2 : (a * x) % d < d := Nat.mod_lt _ (by omega)
  have hlt3 : (a * r) % d < d := Nat.mod_lt _ (by omega)
  have h5 : (a * r + d - (a * x) % d) % d = ((a * r) % d + (d - (a * x) % d)) % d := by
    have : a * r + d - (a * x) % d = a * r + (d - (a * x) % d) := by omega
    rw [this, add_mod_left_eq]
  rw [Nat.mod_mod, h5]
  -- Both sides are < d and adding (a*x)%d gives (a*r)%d mod d
  by_cases hcmp : (a * x) % d ≤ (a * r) % d
  · have hrhs : ((a * r) % d + (d - (a * x) % d)) % d = (a * r) % d - (a * x) % d := by
      have : (a * r) % d + (d - (a * x) % d) = d + ((a * r) % d - (a * x) % d) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hrhs]
    have hsum_lt : (a * (r + d - x % d)) % d + (a * x) % d < 2 * d := by omega
    by_cases hsum_ge : (a * (r + d - x % d)) % d + (a * x) % d ≥ d
    · have hmod_sub : ((a * (r + d - x % d)) % d + (a * x) % d) % d =
          (a * (r + d - x % d)) % d + (a * x) % d - d := by
        calc ((a * (r + d - x % d)) % d + (a * x) % d) % d
            = (d + ((a * (r + d - x % d)) % d + (a * x) % d - d)) % d := by congr 1; omega
          _ = ((a * (r + d - x % d)) % d + (a * x) % d - d) % d := Nat.add_mod_left _ _
          _ = (a * (r + d - x % d)) % d + (a * x) % d - d := Nat.mod_eq_of_lt (by omega)
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega
  · have hrhs : ((a * r) % d + (d - (a * x) % d)) % d = (a * r) % d + d - (a * x) % d := by
      have : (a * r) % d + (d - (a * x) % d) = (a * r) % d + d - (a * x) % d := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [hrhs]
    by_cases hsum_ge : (a * (r + d - x % d)) % d + (a * x) % d ≥ d
    · have hmod_sub : ((a * (r + d - x % d)) % d + (a * x) % d) % d =
          (a * (r + d - x % d)) % d + (a * x) % d - d := by
        calc ((a * (r + d - x % d)) % d + (a * x) % d) % d
            = (d + ((a * (r + d - x % d)) % d + (a * x) % d - d)) % d := by congr 1; omega
          _ = ((a * (r + d - x % d)) % d + (a * x) % d - d) % d := Nat.add_mod_left _ _
          _ = (a * (r + d - x % d)) % d + (a * x) % d - d := Nat.mod_eq_of_lt (by omega)
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h3
      omega

theorem convPow_VH_mul_invariant {d : Nat} (hd : 2 ≤ d) (H : SubgroupMod d)
    {a : Nat} (ha : a ∈ H.elems) (k r : Nat) :
    convPow d (VH H) k (a * r) = convPow d (VH H) k r := by
  induction k generalizing r with
  | zero =>
    unfold convPow
    have hiff : (a * r) % d = 0 ↔ r % d = 0 := by
      constructor
      · intro h0
        have h1 : (H.inv_fn a * ((a * r) % d)) % d = 0 := by rw [h0]; simp
        have h2 : (H.inv_fn a * ((a * r) % d)) % d = r % d := by
          calc (H.inv_fn a * ((a * r) % d)) % d
              = (H.inv_fn a * (a * r)) % d := mul_mod_right_eq _ _ _
            _ = ((H.inv_fn a * a) * r) % d := by rw [Nat.mul_assoc]
            _ = (((H.inv_fn a * a) % d) * r) % d := (mul_mod_left_eq _ _ _).symm
            _ = (1 * r) % d := by rw [subgroup_inv_mul_left H ha]
            _ = r % d := by rw [Nat.one_mul]
        rw [← h2]; exact h1
      · intro h0
        rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    by_cases hr : r % d = 0
    · have har : (a * r) % d = 0 := hiff.mpr hr
      simp [hr, har]
    · have har : (a * r) % d ≠ 0 := fun h => hr (hiff.mp h)
      have b1 : ((a * r) % d == 0) = false := beq_false_of_ne har
      have b2 : (r % d == 0) = false := beq_false_of_ne hr
      simp [b1, b2]
  | succ j ih =>
    unfold convPow
    rw [← conv_mul_invariant hd (convPow d (VH H) j) (VH H) a (H.inv_fn a)
      (H.inv_mul a ha) (subgroup_inv_mul_left H ha)
      (convPow_mod (VH H) j) (VH_mod H) r]
    unfold conv
    apply sumRange_congr
    intro x _
    dsimp only
    rw [ih x, VH_mul_invariant H ha]

/-- **Lemma 2 (Subgroup Multiplier Identity):**
    `n * I_full d H m = convPow d (VH H) (2 * m) 0`. -/
theorem mul_I_full_eq_convPow {d : Nat} (hd : 2 ≤ d) (H : SubgroupMod d)
    (m : Nat) (hm : 1 ≤ m) :
    (H.elems.length : Int) * I_full d H m = convPow d (VH H) (2 * m) 0 := by
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  rw [h2m]
  unfold convPow
  have hcomm : conv d (convPow d (VH H) (2 * m - 1)) (VH H) 0 =
      conv d (VH H) (convPow d (VH H) (2 * m - 1)) 0 := by
    unfold conv
    have hbij := sumRange_bijection (d := d)
      (fun x => (d - x % d) % d) (fun x => (d - x % d) % d)
      (fun x _ => Nat.mod_lt _ (by omega))
      (fun x _ => Nat.mod_lt _ (by omega))
      (fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have h1 : x % d = x := Nat.mod_eq_of_lt hx
          have h2 : d - x < d := by omega
          rw [h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2]
          have h3 : d - (d - x) = x := by omega
          rw [h3, Nat.mod_eq_of_lt hx])
      (fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have h1 : x % d = x := Nat.mod_eq_of_lt hx
          have h2 : d - x < d := by omega
          rw [h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2]
          have h3 : d - (d - x) = x := by omega
          rw [h3, Nat.mod_eq_of_lt hx])
      (fun y => convPow d (VH H) (2 * m - 1) y * VH H ((0 + d - y % d) % d))
    rw [← hbij]
    apply sumRange_congr
    intro x hx
    simp only [Nat.zero_add]
    have hinv : (d - (d - x % d) % d % d) % d = x := by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have h1 : x % d = x := Nat.mod_eq_of_lt hx
        have h2 : d - x < d := by omega
        rw [h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2]
        have h3 : d - (d - x) = x := by omega
        rw [h3, Nat.mod_eq_of_lt hx]
    rw [hinv, Int.mul_comm]
  rw [hcomm]
  have hlin : conv d (VH H) (convPow d (VH H) (2 * m - 1)) 0 =
      sumList H.elems (fun h => conv d (vh H h) (convPow d (VH H) (2 * m - 1)) 0) := by
    let G := convPow d (VH H) (2 * m - 1)
    change conv d (VH H) G 0 = sumList H.elems (fun h => conv d (vh H h) G 0)
    unfold conv
    have h1 : sumRange d (fun x => VH H x * G ((0 + d - x % d) % d)) =
      sumRange d (fun x => sumList H.elems (fun h => vh H h x * G ((0 + d - x % d) % d))) := by
      apply sumRange_congr
      intro x _
      unfold VH
      rw [Int.mul_comm, ← sumList_mul_left]
      exact sumList_congr (fun h _ => Int.mul_comm _ _)
    rw [h1, sumList_swap_sumRange]
  rw [hlin]
  have heach : ∀ h ∈ H.elems,
      conv d (vh H h) (convPow d (VH H) (2 * m - 1)) 0 = I_full d H m := by
    intro h hh
    unfold I_full vh
    have hstep : conv d (fun x => v1 d (H.inv_fn h * x))
        (convPow d (VH H) (2 * m - 1)) 0 =
      conv d (fun x => v1 d (H.inv_fn h * x))
        (fun x => convPow d (VH H) (2 * m - 1) (H.inv_fn h * x)) 0 := by
      unfold conv
      apply sumRange_congr
      intro x _
      dsimp only
      rw [convPow_VH_mul_invariant hd H (H.inv_mem h hh)]
    rw [hstep, conv_mul_invariant hd (v1 d) (convPow d (VH H) (2 * m - 1))
      (H.inv_fn h) h (subgroup_inv_mul_left H hh) (H.inv_mul h hh)
      (v1_mod d) (convPow_mod (VH H) (2 * m - 1)) 0]
    simp
  rw [sumList_congr heach, sumList_const]

theorem convPow_dvd {d : Nat} {c : Int} {f : Nat → Int}
    (hf : ∀ x, x < d → c ∣ f x) (k : Nat) (r : Nat) :
    c ^ k ∣ convPow d f k r := by
  induction k generalizing r with
  | zero =>
    simp only [Int.pow_zero, Int.one_dvd]
  | succ j ih =>
    unfold convPow conv
    have hpow : c ^ (j + 1) = c ^ j * c := by rw [Int.pow_succ]
    rw [hpow]
    apply sumRange_dvd
    intro x _
    have h1 := ih x
    have h2 : c ∣ f ((r + d - x % d) % d) := by
      by_cases hd0 : d = 0
      · subst hd0; omega
      · exact hf _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hd0))
    exact Int.mul_dvd_mul h1 h2

theorem convPow_scale {d : Nat} (c : Int) (w : Nat → Int) (k r : Nat) :
    convPow d (fun x => c * w x) k r = c ^ k * convPow d w k r := by
  induction k generalizing r with
  | zero => simp [convPow]
  | succ j ih =>
    unfold convPow conv
    have h1 : sumRange d (fun x => convPow d (fun y => c * w y) j x *
        (c * w ((r + d - x % d) % d))) =
      sumRange d (fun x => (c ^ j * c) *
        (convPow d w j x * w ((r + d - x % d) % d))) := by
      apply sumRange_congr
      intro x _
      rw [ih x]
      calc c ^ j * convPow d w j x * (c * w ((r + d - x % d) % d))
          = c ^ j * (convPow d w j x * (c * w ((r + d - x % d) % d))) := Int.mul_assoc _ _ _
        _ = c ^ j * (c * (convPow d w j x * w ((r + d - x % d) % d))) := by
            congr 1; rw [← Int.mul_assoc, Int.mul_comm (convPow d w j x) c, Int.mul_assoc]
        _ = c ^ j * c * (convPow d w j x * w ((r + d - x % d) % d)) := (Int.mul_assoc _ _ _).symm
    rw [h1, sumRange_mul_left, Int.pow_succ]

theorem convPow_neg {d : Nat} (hd : 0 < d) (f : Nat → Int)
    (hf_neg : ∀ x, f ((d - x % d) % d) = -f x) (k r : Nat) :
    convPow d f k ((d - r % d) % d) = (-1 : Int) ^ k * convPow d f k r := by
  induction k generalizing r with
  | zero =>
    unfold convPow
    simp only [Int.pow_zero, Int.one_mul, Nat.mod_mod]
    by_cases hr : r % d = 0
    · simp [hr]
    · have hlt : r % d < d := Nat.mod_lt r hd
      have hsub : d - r % d < d := by omega
      have hne : (d - r % d) % d ≠ 0 := by rw [Nat.mod_eq_of_lt hsub]; omega
      have b1 : ((d - r % d) % d == 0) = false := beq_false_of_ne hne
      have b2 : (r % d == 0) = false := beq_false_of_ne hr
      simp [b1, b2]
  | succ j ih =>
    unfold convPow conv
    have hbij := sumRange_bijection (d := d)
      (fun x => (d - x % d) % d) (fun x => (d - x % d) % d)
      (fun x _ => Nat.mod_lt _ hd)
      (fun x _ => Nat.mod_lt _ hd)
      (fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have h1 : x % d = x := Nat.mod_eq_of_lt hx
          have h2 : d - x < d := by omega
          rw [h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2]
          have h3 : d - (d - x) = x := by omega
          rw [h3, Nat.mod_eq_of_lt hx])
      (fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · have h1 : x % d = x := Nat.mod_eq_of_lt hx
          have h2 : d - x < d := by omega
          rw [h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2]
          have h3 : d - (d - x) = x := by omega
          rw [h3, Nat.mod_eq_of_lt hx])
      (fun y => convPow d f j y * f (((d - r % d) % d + d - y % d) % d))
    rw [← hbij]
    have hstep : sumRange d (fun x => convPow d f j ((d - x % d) % d) *
        f (((d - r % d) % d + d - (d - x % d) % d % d) % d)) =
      sumRange d (fun x => ((-1 : Int) ^ j * (-1 : Int)) *
        (convPow d f j x * f ((r + d - x % d) % d))) := by
      apply sumRange_congr
      intro x _
      rw [ih x]
      have harg : ((d - r % d) % d + d - (d - x % d) % d % d) % d =
          (d - ((r + d - x % d) % d) % d) % d := by
        rw [Nat.mod_mod, Nat.mod_mod]
        have hrx : r % d < d := Nat.mod_lt r hd
        have hxx : x % d < d := Nat.mod_lt x hd
        have hA : (r + d - x % d) % d = (r % d + d - x % d) % d := by
          have h1 : r + d - x % d = r + (d - x % d) := by omega
          have h2 : r % d + d - x % d = r % d + (d - x % d) := by omega
          rw [h1, h2, add_mod_left_eq]
        rw [hA]
        by_cases hr0 : r % d = 0 <;> by_cases hx0 : x % d = 0
        · simp [hr0, hx0]
        · have h1 : d - x % d < d := by omega
          simp only [hr0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt h1]
        · have h1 : d - r % d < d := by omega
          simp only [hx0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt h1]
          have h2 : (r % d + d) % d = r % d := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hrx]
          rw [h2, Nat.mod_eq_of_lt h1, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
        · have h1 : d - r % d < d := by omega
          have h2 : d - x % d < d := by omega
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
          by_cases hcmp : r % d ≤ x % d
          · by_cases heq : r % d = x % d
            · rw [heq]
              have s1 : d - x % d + d - (d - x % d) = d := by omega
              have s2 : x % d + d - x % d = d := by omega
              rw [s1, s2, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
            · have s1 : d - r % d + d - (d - x % d) = d + (x % d - r % d) := by omega
              have s2 : r % d + d - x % d < d := by omega
              rw [s1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : x % d - r % d < d),
                Nat.mod_eq_of_lt s2]
              have s3 : d - (r % d + d - x % d) = x % d - r % d := by omega
              rw [s3, Nat.mod_eq_of_lt (by omega : x % d - r % d < d)]
          · have s1 : d - r % d + d - (d - x % d) < d := by omega
            have s2 : r % d + d - x % d = d + (r % d - x % d) := by omega
            rw [Nat.mod_eq_of_lt s1, s2, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega : r % d - x % d < d)]
            have s3 : d - (r % d - x % d) = d - r % d + d - (d - x % d) := by omega
            rw [s3, Nat.mod_eq_of_lt s1]
      rw [harg, hf_neg]
      have hneg_mul : ∀ (u v : Int), u * -v = (-1 : Int) * (u * v) := by
        intro u v
        rw [Int.mul_neg, Int.neg_mul, Int.one_mul]
      calc (-1 : Int) ^ j * convPow d f j x * -f ((r + d - x % d) % d)
          = (-1 : Int) ^ j * (convPow d f j x * -f ((r + d - x % d) % d)) := Int.mul_assoc _ _ _
        _ = (-1 : Int) ^ j * ((-1 : Int) * (convPow d f j x * f ((r + d - x % d) % d))) := by
            rw [hneg_mul]
        _ = (-1 : Int) ^ j * (-1 : Int) * (convPow d f j x * f ((r + d - x % d) % d)) :=
            (Int.mul_assoc _ _ _).symm
    rw [hstep, sumRange_mul_left, Int.pow_succ]

/-! ## Section 5: Divisibility of `V_H(x)` by `gcd(d, 2 * T(H, d))` -/

/-- **Lemma 3:** `gcd(d, 2 * T(H, d))` divides `V_H(x)` for every `x`. -/
theorem gcd_dvd_VH {d : Nat} (H : SubgroupMod d) (x : Nat) :
    (Nat.gcd d (2 * traceNat H) : Int) ∣ VH H x := by
  by_cases hx : x % d = 0
  · rw [← VH_mod, hx, VH_zero]
    exact Int.dvd_zero _
  · have hsum : VH H x = sumList H.elems (fun h => 2 * (((h * x) % d : Nat) : Int) - (d : Int)) := by
      unfold VH vh
      rw [subgroup_inv_bijection H (fun h => v1 d (h * x))]
      apply sumList_congr
      intro h hh
      unfold v1
      have hne : (h * x) % d ≠ 0 := by
        intro h0
        have h1 : (H.inv_fn h * ((h * x) % d)) % d = 0 := by rw [h0]; simp
        have h2 : (H.inv_fn h * ((h * x) % d)) % d = x % d := by
          calc (H.inv_fn h * ((h * x) % d)) % d
              = (H.inv_fn h * (h * x)) % d := mul_mod_right_eq _ _ _
            _ = ((H.inv_fn h * h) * x) % d := by rw [Nat.mul_assoc]
            _ = (((H.inv_fn h * h) % d) * x) % d := (mul_mod_left_eq _ _ _).symm
            _ = (1 * x) % d := by rw [subgroup_inv_mul_left H hh]
            _ = x % d := by rw [Nat.one_mul]
        rw [h2] at h1
        exact hx h1
      have b : ((h * x) % d == 0) = false := beq_false_of_ne hne
      simp [b]
    rw [hsum]
    let g : Int := (Nat.gcd d (2 * traceNat H) : Int)
    have hgd : g ∣ (d : Int) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d (2 * traceNat H))
    have hgT : g ∣ (2 * (traceNat H : Int)) := by
      have : ((2 * traceNat H : Nat) : Int) = 2 * (traceNat H : Int) := by omega
      rw [← this]
      exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d (2 * traceNat H))
    have hdiff : sumList H.elems (fun h => 2 * (((h * x) % d : Nat) : Int) - (d : Int)) =
        (2 * (traceNat H : Int)) * (x : Int) -
        sumList H.elems (fun h => (d : Int) * (2 * (((h * x) / d : Nat) : Int) + 1)) := by
      have htr : (2 * (traceNat H : Int)) * (x : Int) =
          sumList H.elems (fun h => (2 * (x : Int)) * (h : Int)) := by
        rw [sumList_mul_left, ← traceNat_eq_sumList]
        calc 2 * (traceNat H : Int) * (x : Int)
            = 2 * ((traceNat H : Int) * (x : Int)) := Int.mul_assoc _ _ _
          _ = 2 * ((x : Int) * (traceNat H : Int)) := by rw [Int.mul_comm (traceNat H : Int)]
          _ = 2 * (x : Int) * (traceNat H : Int) := (Int.mul_assoc _ _ _).symm
      rw [htr, ← sumList_sub]
      apply sumList_congr
      intro h _
      have hdiv := Nat.div_add_mod (h * x) d
      have hdiv_int : (d : Int) * (((h * x) / d : Nat) : Int) + (((h * x) % d : Nat) : Int) =
          (h : Int) * (x : Int) := by
        have := congrArg (fun n : Nat => (n : Int)) hdiv
        exact this
      have hmul_comm : 2 * (x : Int) * (h : Int) = 2 * ((h : Int) * (x : Int)) := by
        rw [Int.mul_assoc, Int.mul_comm (x : Int) (h : Int)]
      rw [hmul_comm, ← hdiv_int, Int.mul_add, Int.mul_add, Int.mul_one]
      have h2d : 2 * ((d : Int) * (((h * x) / d : Nat) : Int)) =
          (d : Int) * (2 * (((h * x) / d : Nat) : Int)) := by
        rw [← Int.mul_assoc, Int.mul_comm 2 (d : Int), Int.mul_assoc]
      rw [h2d]
      omega
    rw [hdiff]
    have hdvd1 : g ∣ (2 * (traceNat H : Int)) * (x : Int) := Int.dvd_mul_of_dvd_left hgT
    have hdvd2 : g ∣ sumList H.elems (fun h => (d : Int) * (2 * (((h * x) / d : Nat) : Int) + 1)) := by
      rw [sumList_mul_left]
      exact Int.dvd_mul_of_dvd_left hgd
    exact Int.dvd_sub hdvd1 hdvd2

/-- Helper: if `a ∣ d` and `d` is odd, then `a` is odd. -/
theorem odd_of_dvd_odd {a d : Nat} (hd : d % 2 = 1) (hdvd : a ∣ d) : a % 2 = 1 := by
  rcases hdvd with ⟨k, hk⟩
  have h1 : (a * k) % 2 = 1 := hk ▸ hd
  rw [Nat.mul_mod] at h1
  by_cases ha : a % 2 = 0
  · rw [ha, Nat.zero_mul] at h1; omega
  · omega

/-- When `d` is odd, `gcd(d, 2 * T(H, d)) = gcd(d, T(H, d))`. -/
theorem gcd_two_mul_odd {d t : Nat} (hodd : d % 2 = 1) :
    Nat.gcd d (2 * t) = Nat.gcd d t := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left d (2 * t))
    have hodd_g : Nat.gcd d (2 * t) % 2 = 1 :=
      odd_of_dvd_odd hodd (Nat.gcd_dvd_left d (2 * t))
    have hcop : Nat.Coprime (Nat.gcd d (2 * t)) 2 := by
      rw [Nat.Coprime, Nat.gcd_comm]
      let u := Nat.gcd 2 (Nat.gcd d (2 * t))
      have hle : u ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left 2 _)
      have hpos : 0 < u := Nat.gcd_pos_of_pos_left _ (by omega)
      have hodd_u : u % 2 = 1 := odd_of_dvd_odd hodd_g (Nat.gcd_dvd_right 2 _)
      omega
    exact hcop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right d (2 * t))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left d t)
      (Nat.dvd_trans (Nat.gcd_dvd_right d t) (Nat.dvd_mul_left t 2))

/-! ## Section 6: Theorem 3 (General Composite-Modulus Denominator Cancellation) -/

/-- Helper: if `g' ∣ n * K` (in `Int`, `g' > 0`), then `g' ∣ gcd(g', n) * K`. -/
theorem dvd_gcd_mul_of_dvd_mul {g' n : Nat} (hg : 0 < g') (K : Int)
    (hdvd : (g' : Int) ∣ (n : Int) * K) :
    (g' : Int) ∣ (Nat.gcd g' n : Int) * K := by
  let c := Nat.gcd g' n
  have hc_pos : 0 < c := Nat.gcd_pos_of_pos_left n hg
  have hgc : c ∣ g' := Nat.gcd_dvd_left g' n
  have hnc : c ∣ n := Nat.gcd_dvd_right g' n
  let g1 := g' / c
  let n1 := n / c
  have hg_eq : g' = c * g1 := (Nat.mul_div_cancel' hgc).symm
  have hn_eq : n = c * n1 := (Nat.mul_div_cancel' hnc).symm
  have hcop : Nat.Coprime g1 n1 := Nat.coprime_div_gcd_div_gcd hc_pos
  have hdvd1 : (g1 : Int) ∣ (n1 : Int) * K := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hc_ne : (c : Int) ≠ 0 := by omega
    have hq' : (c : Int) * ((n1 : Int) * K) = (c : Int) * ((g1 : Int) * q) := by
      have h1 : (n : Int) = (c : Int) * (n1 : Int) := by
        rw [hn_eq]; rfl
      have h2 : (g' : Int) = (c : Int) * (g1 : Int) := by
        rw [hg_eq]; rfl
      rw [h1, h2] at hq
      calc (c : Int) * ((n1 : Int) * K) = (c : Int) * (n1 : Int) * K := (Int.mul_assoc _ _ _).symm
        _ = (c : Int) * (g1 : Int) * q := hq
        _ = (c : Int) * ((g1 : Int) * q) := Int.mul_assoc _ _ _
    exact Int.eq_of_mul_eq_mul_left hc_ne hq'
  have hdvdK : (g1 : Int) ∣ K := by
    have hnat : g1 ∣ K.natAbs := by
      have h1 : (g1 : Int) ∣ ((n1 * K.natAbs : Nat) : Int) := by
        rcases hdvd1 with ⟨q, hq⟩
        have habs : (n1 * K.natAbs : Nat) = ((n1 : Int) * K).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [habs, hq, Int.natAbs_mul, Int.natAbs_natCast]
        exact ⟨(q.natAbs : Int), rfl⟩
      exact hcop.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp h1)
    exact Int.ofNat_dvd_left.mpr hnat
  rcases hdvdK with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  have h2 : (g' : Int) = (c : Int) * (g1 : Int) := by
    rw [hg_eq]; rfl
  rw [hq, h2, Int.mul_assoc]

/-- **Theorem 3 (General Composite-Modulus Higher-Dimensional Cancellation Theorem):**
    For any `d ≥ 2`, any `m ≥ 1`, and any subgroup `H ≤ (ℤ/dℤ)*` of order `n`,
    let `g' = gcd(d, 2 * T(H, d))`. Then
      `g'^(2m) ∣ gcd(g', n) * I_full(d, H, m)`.
    Equivalently, `2^(2m) * gcd(g', n) * (d / g')^(2m) * S_{2m}^full(H, d) ∈ ℤ`. -/
theorem composite_denominator_bound {d : Nat} (hd : 2 ≤ d) (H : SubgroupMod d)
    (m : Nat) (hm : 1 ≤ m) :
    ((Nat.gcd d (2 * traceNat H) : Int) ^ (2 * m)) ∣
      (Nat.gcd (Nat.gcd d (2 * traceNat H)) H.elems.length : Int) * I_full d H m := by
  let g' := Nat.gcd d (2 * traceNat H)
  have hg'_pos : 0 < g' := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdvd_prev : ((g' : Int) ^ (2 * m - 1)) ∣ I_full d H m := by
    unfold I_full conv
    apply sumRange_dvd
    intro x _
    exact Int.dvd_mul_of_dvd_right (convPow_dvd (fun y _ => gcd_dvd_VH H y) (2 * m - 1) _)
  have hdvd_full : ((g' : Int) ^ (2 * m)) ∣ (H.elems.length : Int) * I_full d H m := by
    rw [mul_I_full_eq_convPow hd H m hm]
    exact convPow_dvd (fun y _ => gcd_dvd_VH H y) (2 * m) 0
  rcases hdvd_prev with ⟨K, hK⟩
  have hpow : (g' : Int) ^ (2 * m) = (g' : Int) ^ (2 * m - 1) * (g' : Int) := by
    calc (g' : Int) ^ (2 * m)
        = (g' : Int) ^ ((2 * m - 1) + 1) := by congr 1; omega
      _ = (g' : Int) ^ (2 * m - 1) * (g' : Int) := Int.pow_succ _ _
  have hdvd_nK : (g' : Int) ∣ (H.elems.length : Int) * K := by
    rcases hdvd_full with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hpow_ne : (g' : Int) ^ (2 * m - 1) ≠ 0 := by
      have : (0 : Int) < (g' : Int) ^ (2 * m - 1) := Int.pow_pos (by omega)
      omega
    rw [hK, hpow] at hq
    have hq' : (g' : Int) ^ (2 * m - 1) * ((H.elems.length : Int) * K) =
        (g' : Int) ^ (2 * m - 1) * ((g' : Int) * q) := by
      calc (g' : Int) ^ (2 * m - 1) * ((H.elems.length : Int) * K)
          = (H.elems.length : Int) * ((g' : Int) ^ (2 * m - 1) * K) := by
            rw [← Int.mul_assoc, Int.mul_comm ((g' : Int) ^ (2 * m - 1)), Int.mul_assoc]
        _ = (g' : Int) ^ (2 * m - 1) * (g' : Int) * q := hq
        _ = (g' : Int) ^ (2 * m - 1) * ((g' : Int) * q) := Int.mul_assoc _ _ _
    exact Int.eq_of_mul_eq_mul_left hpow_ne hq'
  have hdvd_cK := dvd_gcd_mul_of_dvd_mul hg'_pos K hdvd_nK
  rcases hdvd_cK with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hK, hpow]
  calc (Nat.gcd g' H.elems.length : Int) * ((g' : Int) ^ (2 * m - 1) * K)
      = (g' : Int) ^ (2 * m - 1) * ((Nat.gcd g' H.elems.length : Int) * K) := by
        rw [← Int.mul_assoc, Int.mul_comm (Nat.gcd g' H.elems.length : Int), Int.mul_assoc]
    _ = (g' : Int) ^ (2 * m - 1) * ((g' : Int) * q) := by rw [hq]
    _ = (g' : Int) ^ (2 * m - 1) * (g' : Int) * q := (Int.mul_assoc _ _ _).symm

/-! ## Section 7: Exact Parity and Factor-of-2 Improvement for Odd `d`, Odd `n` -/

/-- Scaled residue `W_H(x) = V_H(x) / g` where `g = gcd(d, T(H, d))`. -/
def WH {d : Nat} (H : SubgroupMod d) (x : Nat) : Int :=
  VH H x / (Nat.gcd d (traceNat H) : Int)

theorem VH_eq_g_mul_WH {d : Nat} (hodd : d % 2 = 1) (H : SubgroupMod d) (x : Nat) :
    VH H x = (Nat.gcd d (traceNat H) : Int) * WH H x := by
  unfold WH
  have hdvd : (Nat.gcd d (traceNat H) : Int) ∣ VH H x := by
    rw [← gcd_two_mul_odd hodd]
    exact gcd_dvd_VH H x
  exact (Int.mul_ediv_cancel' hdvd).symm

theorem WH_mod {d : Nat} (H : SubgroupMod d) (x : Nat) : WH H (x % d) = WH H x := by
  unfold WH; rw [VH_mod]

theorem WH_zero {d : Nat} (H : SubgroupMod d) : WH H 0 = 0 := by
  unfold WH; rw [VH_zero, Int.zero_ediv]

theorem WH_neg {d : Nat} (hd : 2 ≤ d) (hodd : d % 2 = 1) (H : SubgroupMod d) (x : Nat) :
    WH H ((d - x % d) % d) = -WH H x := by
  have hg_pos : (0 : Int) < (Nat.gcd d (traceNat H) : Int) := by
    have := Nat.gcd_pos_of_pos_left (traceNat H) (by omega : 0 < d)
    omega
  have h1 := VH_neg (by omega) H x
  rw [VH_eq_g_mul_WH hodd H, VH_eq_g_mul_WH hodd H] at h1
  have h2 : (Nat.gcd d (traceNat H) : Int) * WH H ((d - x % d) % d) =
      (Nat.gcd d (traceNat H) : Int) * (-WH H x) := by
    rw [h1, Int.mul_neg]
  exact Int.eq_of_mul_eq_mul_left (by omega) h2

/-- When `d` is odd and `n = |H|` is odd, `W_H(x)` is odd for every `1 ≤ x < d`. -/
theorem WH_odd {d : Nat} (hodd_d : d % 2 = 1) (H : SubgroupMod d)
    (hodd_n : H.elems.length % 2 = 1) {x : Nat} (hx1 : 1 ≤ x) (hx2 : x < d) :
    WH H x % 2 = 1 := by
  have hVH_odd : VH H x % 2 = 1 := by
    have hxne : x % d ≠ 0 := by rw [Nat.mod_eq_of_lt hx2]; omega
    have hsum : VH H x = sumList H.elems (fun h => 2 * (((h * x) % d : Nat) : Int) - (d : Int)) := by
      unfold VH vh
      rw [subgroup_inv_bijection H (fun h => v1 d (h * x))]
      apply sumList_congr
      intro h hh
      unfold v1
      have hne : (h * x) % d ≠ 0 := by
        intro h0
        have h1 : (H.inv_fn h * ((h * x) % d)) % d = 0 := by rw [h0]; simp
        have h2 : (H.inv_fn h * ((h * x) % d)) % d = x % d := by
          calc (H.inv_fn h * ((h * x) % d)) % d
              = (H.inv_fn h * (h * x)) % d := mul_mod_right_eq _ _ _
            _ = ((H.inv_fn h * h) * x) % d := by rw [Nat.mul_assoc]
            _ = (((H.inv_fn h * h) % d) * x) % d := (mul_mod_left_eq _ _ _).symm
            _ = (1 * x) % d := by rw [subgroup_inv_mul_left H hh]
            _ = x % d := by rw [Nat.one_mul]
        rw [h2] at h1
        exact hxne h1
      have b : ((h * x) % d == 0) = false := beq_false_of_ne hne
      simp [b]
    rw [hsum, sumList_sub, sumList_mul_left, sumList_const]
    have hnd_odd : ((H.elems.length : Int) * (d : Int)) % 2 = 1 := by
      rw [Int.mul_emod]
      have h1 : (H.elems.length : Int) % 2 = 1 := by omega
      have h2 : (d : Int) % 2 = 1 := by omega
      rw [h1, h2]
      rfl
    omega
  have hg_odd_nat : Nat.gcd d (traceNat H) % 2 = 1 :=
    odd_of_dvd_odd hodd_d (Nat.gcd_dvd_left d (traceNat H))
  have hg_odd : (Nat.gcd d (traceNat H) : Int) % 2 = 1 := by omega
  have heq := VH_eq_g_mul_WH hodd_d H x
  rw [heq] at hVH_odd
  rw [Int.mul_emod, hg_odd] at hVH_odd
  omega

/-- Parity of `convPow d W k r` for `k ≥ 1`: even at `r = 0`, odd at `1 ≤ r < d`. -/
theorem convPow_parity {d : Nat} (hd : 3 ≤ d) (hodd : d % 2 = 1) (W : Nat → Int)
    (hW0 : W 0 = 0) (hW_odd : ∀ x, 1 ≤ x → x < d → W x % 2 = 1)
    (k : Nat) (hk : 1 ≤ k) :
    convPow d W k 0 % 2 = 0 ∧ ∀ r, 1 ≤ r → r < d → convPow d W k r % 2 = 1 := by
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      have h1 : ∀ r, r < d → convPow d W 1 r = W r := by
        intro r hr
        unfold convPow conv
        have hsing := sumRange_single (n := d) 0 (by omega)
          (fun x => convPow d W 0 x * W ((r + d - x % d) % d))
          (fun x hx hne => by
            unfold convPow
            have hmod : x % d = x := Nat.mod_eq_of_lt hx
            have b : (x % d == 0) = false := by rw [hmod]; exact beq_false_of_ne hne
            simp [b])
        rw [hsing]
        simp [convPow, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      constructor
      · rw [h1 0 (by omega), hW0]; rfl
      · intro r hr1 hr2
        rw [h1 r hr2]
        exact hW_odd r hr1 hr2
    | succ j' =>
      have ⟨ih0, ih_pos⟩ := ih (by omega)
      constructor
      · unfold convPow conv
        have hmod : sumRange d (fun x => convPow d W (j' + 1) x * W ((0 + d - x % d) % d)) % 2 =
            sumRange d (fun x => if x == 0 then (0 : Int) else 1) % 2 := by
          apply sumRange_mod2_add
          intro x hx
          by_cases hx0 : x = 0
          · subst hx0
            simp only [Nat.zero_mod, Nat.sub_zero, Nat.zero_add, Nat.mod_self, hW0,
              Int.mul_zero, beq_self_eq_true, ↓reduceIte]
          · have h1 : convPow d W (j' + 1) x % 2 = 1 := ih_pos x (by omega) hx
            have hsub_lt : d - x < d := by omega
            have hsub_ge : 1 ≤ d - x := by omega
            have harg : (0 + d - x % d) % d = d - x := by
              rw [Nat.zero_add, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hsub_lt]
            have h2 : W ((0 + d - x % d) % d) % 2 = 1 := by
              rw [harg]; exact hW_odd (d - x) hsub_ge hsub_lt
            have b : (x == 0) = false := beq_false_of_ne hx0
            simp only [b, Bool.false_eq_true, ↓reduceIte]
            rw [Int.mul_emod, h1, h2]
            rfl
        rw [hmod]
        have hsum1 : sumRange d (fun x => if x == 0 then (0 : Int) else 1) = ((d - 1 : Nat) : Int) := by
          have hd1 : d = 1 + (d - 1) := by omega
          rw [hd1, sumRange_split 1 (d - 1)]
          have hfirst : sumRange 1 (fun x => if x == 0 then (0 : Int) else 1) = 0 := by
            simp [sumRange]
          have hrest : sumRange (d - 1) (fun i => if 1 + i == 0 then (0 : Int) else 1) =
              sumRange (d - 1) (fun _ => 1) := by
            apply sumRange_congr
            intro i _
            have b : (1 + i == 0) = false := beq_false_of_ne (by omega)
            simp [b]
          rw [hfirst, hrest, sumRange_const]
          omega
        rw [hsum1]
        omega
      · intro r hr1 hr2
        unfold convPow conv
        have hmod : sumRange d (fun x => convPow d W (j' + 1) x * W ((r + d - x % d) % d)) % 2 =
            sumRange d (fun x => if x == 0 || x == r then (0 : Int) else 1) % 2 := by
          apply sumRange_mod2_add
          intro x hx
          by_cases hx0 : x = 0
          · rw [hx0]
            simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
            rw [Int.mul_emod, ih0, Int.zero_mul]
          · by_cases hxr : x = r
            · rw [hxr]
              have harg : (r + d - r % d) % d = 0 := by
                rw [Nat.mod_eq_of_lt hr2]
                have : r + d - r = d := by omega
                rw [this, Nat.mod_self]
              rw [harg, hW0, Int.mul_zero]
              simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
            · have h1 : convPow d W (j' + 1) x % 2 = 1 := ih_pos x (by omega) hx
              have harg_ne : (r + d - x % d) % d ≠ 0 := by
                rw [Nat.mod_eq_of_lt hx]
                by_cases hcmp : x < r
                · have : r + d - x = d + (r - x) := by omega
                  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : r - x < d)]
                  omega
                · have : r + d - x < d := by omega
                  rw [Nat.mod_eq_of_lt this]
                  omega
              have harg_lt : (r + d - x % d) % d < d := Nat.mod_lt _ (by omega)
              have h2 : W ((r + d - x % d) % d) % 2 = 1 :=
                hW_odd _ (Nat.pos_of_ne_zero harg_ne) harg_lt
              have b1 : (x == 0) = false := beq_false_of_ne hx0
              have b2 : (x == r) = false := beq_false_of_ne hxr
              simp only [b1, b2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [Int.mul_emod, h1, h2]
              rfl
        rw [hmod]
        have hsum2 : sumRange d (fun x => if x == 0 || x == r then (0 : Int) else 1) +
            sumRange d (fun x => if x == 0 || x == r then (1 : Int) else 0) = (d : Int) := by
          rw [← sumRange_add]
          rw [sumRange_congr (g := fun _ => (1 : Int)) (fun x _ => by
            cases (x == 0 || x == r) <;> rfl)]
          rw [sumRange_const]
          omega
        have hcount2 : sumRange d (fun x => if x == 0 || x == r then (1 : Int) else 0) = 2 := by
          have hsplit : sumRange d (fun x => if x == 0 || x == r then (1 : Int) else 0) =
              sumRange d (fun x => (if x == 0 then (1 : Int) else 0) + (if x == r then (1 : Int) else 0)) := by
            apply sumRange_congr
            intro x _
            by_cases hx0 : x = 0
            · rw [hx0]
              have b : (0 == r) = false := beq_false_of_ne (by omega)
              simp [b]
            · by_cases hxr : x = r
              · rw [hxr]
                have b : (r == 0) = false := beq_false_of_ne (by omega)
                simp [b]
              · have b1 : (x == 0) = false := beq_false_of_ne hx0
                have b2 : (x == r) = false := beq_false_of_ne hxr
                simp [b1, b2]
          rw [hsplit, sumRange_add]
          have c0 := sumRange_single (n := d) 0 (by omega)
            (fun x => if x == 0 then (1 : Int) else 0)
            (fun x _ hne => by simp [beq_false_of_ne hne])
          have cr := sumRange_single (n := d) r hr2
            (fun x => if x == r then (1 : Int) else 0)
            (fun x _ hne => by simp [beq_false_of_ne hne])
          rw [c0, cr]
          simp
        omega

/-- Half-sum identity: for odd `d ≥ 3` and odd `W`, `convPow d W (2*m) 0 = 2 * A_half`
    where `A_half % 2 = ((d - 1) / 2) % 2`. -/
theorem convPow_even_half_and_parity {d : Nat} (hd : 3 ≤ d) (hodd : d % 2 = 1)
    (W : Nat → Int)
    (hW0 : W 0 = 0)
    (hW_neg : ∀ x, W ((d - x % d) % d) = -W x)
    (hW_odd : ∀ x, 1 ≤ x → x < d → W x % 2 = 1)
    (m : Nat) (hm : 1 ≤ m) :
    ∃ A_half : Int,
      convPow d W (2 * m) 0 = 2 * A_half ∧
      A_half % 2 = (((d - 1) / 2 : Nat) : Int) % 2 := by
  let h := (d - 1) / 2
  have hd_eq : d = 1 + h + h := by omega
  have h2m : 2 * m = (2 * m - 1) + 1 := by omega
  let F : Nat → Int := fun x => convPow d W (2 * m - 1) x * W ((d - x % d) % d)
  refine ⟨sumRange h (fun i => F (1 + i)), ?_, ?_⟩
  · rw [h2m]
    unfold convPow conv
    have hF : sumRange d (fun x => convPow d W (2 * m - 1) x * W ((0 + d - x % d) % d)) =
        sumRange d F := by
      apply sumRange_congr
      intro x _; simp [F]
    rw [hF, hd_eq, sumRange_split (1 + h) h, sumRange_split 1 h]
    have h0 : sumRange 1 F = 0 := by
      simp [sumRange, F, hW0]
    have hsym : sumRange h (fun i => F (1 + h + i)) = sumRange h (fun i => F (1 + i)) := by
      rw [← sumRange_reverse h (fun i => F (1 + i))]
      apply sumRange_congr
      intro i hi
      let x := 1 + (h - 1 - i)
      have hx2 : x < d := by omega
      have hdx : d - x = 1 + h + i := by omega
      have harg1 : (d - x % d) % d = 1 + h + i := by
        rw [Nat.mod_eq_of_lt hx2, hdx, Nat.mod_eq_of_lt (by omega : 1 + h + i < d)]
      have harg2 : (d - (1 + h + i) % d) % d = x := by
        rw [Nat.mod_eq_of_lt (by omega : 1 + h + i < d)]
        have : d - (1 + h + i) = x := by omega
        rw [this, Nat.mod_eq_of_lt hx2]
      dsimp only [F]
      rw [← harg1, convPow_neg (by omega) W hW_neg (2 * m - 1) x]
      have hneg1 : (-1 : Int) ^ (2 * m - 1) = -1 := by
        have hodd_exp : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
        rw [hodd_exp, Int.pow_succ]
        have heven : ∀ t : Nat, (-1 : Int) ^ (2 * t) = 1 := by
          intro t
          induction t with
          | zero => rfl
          | succ s ihs =>
            have : 2 * (s + 1) = 2 * s + 1 + 1 := by omega
            rw [this, Int.pow_succ, Int.pow_succ, ihs]
            rfl
        rw [heven (m - 1)]; rfl
      rw [hneg1, harg1, harg2]
      have hWx : W x = -W ((d - x % d) % d) := by
        have := hW_neg x
        omega
      rw [hWx, harg1, Int.neg_mul, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [h0, hsym]
    omega
  · have ⟨_, hpar⟩ := convPow_parity hd hodd W hW0 hW_odd (2 * m - 1) (by omega)
    have hmod : sumRange h (fun i => F (1 + i)) % 2 = sumRange h (fun _ => 1) % 2 := by
      apply sumRange_mod2_add
      intro i hi
      dsimp only [F]
      have h1 : convPow d W (2 * m - 1) (1 + i) % 2 = 1 := hpar (1 + i) (by omega) (by omega)
      have harg : (d - (1 + i) % d) % d = d - (1 + i) := by
        rw [Nat.mod_eq_of_lt (by omega : 1 + i < d), Nat.mod_eq_of_lt (by omega : d - (1 + i) < d)]
      have h2 : W ((d - (1 + i) % d) % d) % 2 = 1 := by
        rw [harg]; exact hW_odd (d - (1 + i)) (by omega) (by omega)
      rw [Int.mul_emod, h1, h2]
      rfl
    rw [hmod, sumRange_const]
    omega

/-! ## Section 8: Main Theorems (Odd Composite, Prime, and Sharpness) -/

/-- **Theorem 4 (Unified Odd-Modulus Denominator & Exact Parity Theorem):**
    For EVERY odd `d ≥ 3`, EVERY `m ≥ 1`, and EVERY subgroup `H ≤ (ℤ/dℤ)*` of odd order `n`,
    let `g = gcd(d, T(H, d))`. Then:
    1. `(2 * g^(2m)) ∣ gcd(g, n) * I_full(d, H, m)`, i.e.,
       `M := 2^(2m-1) * gcd(g, n) * (d/g)^(2m) * S_{2m}^full(H, d) ∈ ℤ`; and
    2. `M ≡ (d - 1) / 2 (mod 2)`. -/
theorem odd_denominator_and_parity {d : Nat} (hd : 3 ≤ d) (hodd_d : d % 2 = 1)
    (H : SubgroupMod d) (hodd_n : H.elems.length % 2 = 1)
    (m : Nat) (hm : 1 ≤ m) :
    let g := Nat.gcd d (traceNat H)
    let c := Nat.gcd g H.elems.length
    (2 * (g : Int) ^ (2 * m)) ∣ (c : Int) * I_full d H m ∧
    (((c : Int) * I_full d H m) / (2 * (g : Int) ^ (2 * m))) % 2 =
      (((d - 1) / 2 : Nat) : Int) % 2 := by
  let g := Nat.gcd d (traceNat H)
  let n := H.elems.length
  let c := Nat.gcd g n
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_eq : Nat.gcd d (2 * traceNat H) = g := gcd_two_mul_odd hodd_d
  have hdvd_g2m : ((g : Int) ^ (2 * m)) ∣ (c : Int) * I_full d H m := by
    have h3 := composite_denominator_bound (by omega) H m hm
    rw [hg_eq] at h3
    exact h3
  rcases hdvd_g2m with ⟨Q, hQ⟩
  have hscale : convPow d (VH H) (2 * m) 0 = (g : Int) ^ (2 * m) * convPow d (WH H) (2 * m) 0 := by
    have hfn : VH H = fun x => (g : Int) * WH H x := funext (VH_eq_g_mul_WH hodd_d H)
    rw [hfn, convPow_scale]
  have hnc : c ∣ n := Nat.gcd_dvd_right g n
  let n1 := n / c
  have hn_eq : n = c * n1 := (Nat.mul_div_cancel' hnc).symm
  have hodd_n1 : n1 % 2 = 1 :=
    odd_of_dvd_odd hodd_n ⟨c, by rw [Nat.mul_comm]; exact hn_eq⟩
  have hn1Q : (n1 : Int) * Q = convPow d (WH H) (2 * m) 0 := by
    have hmul := mul_I_full_eq_convPow (by omega) H m hm
    rw [hscale] at hmul
    have hpow_ne : (g : Int) ^ (2 * m) ≠ 0 := by
      have : (0 : Int) < (g : Int) ^ (2 * m) := Int.pow_pos (by omega)
      omega
    have h1 : (g : Int) ^ (2 * m) * ((n1 : Int) * Q) =
        (g : Int) ^ (2 * m) * convPow d (WH H) (2 * m) 0 := by
      rw [← hmul]
      have hn_cast : (n : Int) = (n1 : Int) * (c : Int) := by
        rw [hn_eq, Nat.mul_comm]; rfl
      rw [hn_cast, Int.mul_assoc, hQ]
      rw [← Int.mul_assoc, Int.mul_comm ((g : Int) ^ (2 * m)), Int.mul_assoc]
    exact Int.eq_of_mul_eq_mul_left hpow_ne h1
  have ⟨A_half, hA_eq, hA_par⟩ := convPow_even_half_and_parity hd hodd_d (WH H)
    (WH_zero H) (WH_neg (by omega) hodd_d H)
    (fun x hx1 hx2 => WH_odd hodd_d H hodd_n hx1 hx2) m hm
  rw [hA_eq] at hn1Q
  have hQ_even : Q % 2 = 0 := by
    have : ((n1 : Int) * Q) % 2 = 0 := by rw [hn1Q]; omega
    rw [Int.mul_emod] at this
    have hn1_mod : (n1 : Int) % 2 = 1 := by omega
    rw [hn1_mod] at this
    omega
  let M := Q / 2
  have hQ_eq : Q = 2 * M := by omega
  have hdiv_eq : (c : Int) * I_full d H m = (2 * (g : Int) ^ (2 * m)) * M := by
    rw [hQ, hQ_eq]
    calc (g : Int) ^ (2 * m) * (2 * M)
        = (g : Int) ^ (2 * m) * 2 * M := (Int.mul_assoc _ _ _).symm
      _ = 2 * (g : Int) ^ (2 * m) * M := by rw [Int.mul_comm ((g : Int) ^ (2 * m)) 2]
  constructor
  · exact ⟨M, hdiv_eq⟩
  · have hden_pos : (0 : Int) < 2 * (g : Int) ^ (2 * m) := by
      have : (0 : Int) < (g : Int) ^ (2 * m) := Int.pow_pos (by omega)
      omega
    rw [hdiv_eq, Int.mul_ediv_cancel_left M (by omega)]
    have hn1M : (n1 : Int) * M = A_half := by
      have : 2 * ((n1 : Int) * M) = 2 * A_half := by
        rw [← hn1Q, hQ_eq]
        rw [← Int.mul_assoc, Int.mul_comm 2 (n1 : Int), Int.mul_assoc]
      exact Int.eq_of_mul_eq_mul_left (by omega) this
    have hpar_M : ((n1 : Int) * M) % 2 = (((d - 1) / 2 : Nat) : Int) % 2 := by
      rw [hn1M]; exact hA_par
    rw [Int.mul_emod] at hpar_M
    have hn1_mod : (n1 : Int) % 2 = 1 := by omega
    rw [hn1_mod] at hpar_M
    omega

/-- Helper: a `Nodup` list of elements in `1 .. p-1` (for `p > 0`) has length `< p`. -/
theorem nodup_length_lt {p : Nat} (hp : 0 < p) {L : List Nat} (hnd : L.Nodup)
    (hr : ∀ x ∈ L, 1 ≤ x ∧ x < p) : L.length < p := by
  have hsub : ∀ (M N : List Nat), M.Nodup → (∀ x ∈ M, x ∈ N) → M.length ≤ N.length := by
    intro M
    induction M with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro N hM hmem
      have haN : a ∈ N := hmem a (List.Mem.head _)
      have hlen_er : (N.erase a).length + 1 = N.length := by
        have := List.length_erase_of_mem haN
        have hpos : 0 < N.length := List.length_pos_of_mem haN
        omega
      have hsub_as : ∀ x ∈ as, x ∈ N.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => (List.nodup_cons.mp hM).1 (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hmem x (List.Mem.tail _ hx))
      have hle := ih (N.erase a) (List.nodup_cons.mp hM).2 hsub_as
      simp only [List.length_cons]
      omega
  have hle := hsub L ((List.range p).erase 0) hnd (fun x hx => by
    have hrx := hr x hx
    exact (List.mem_erase_of_ne (by omega)).mpr (List.mem_range.mpr hrx.2))
  have h0mem : 0 ∈ List.range p := List.mem_range.mpr hp
  have hlen : ((List.range p).erase 0).length = p - 1 := by
    rw [List.length_erase_of_mem h0mem, List.length_range]
  omega

/-- **Theorem 5 (Exact Prime-Modulus Denominator & Parity Theorem — Direct Higher-Dimensional
    Generalization of Louboutin Theorem 6 & Corollary 11 to ALL even dimensions `2m ≥ 2`):**
    For EVERY odd prime `p ≥ 3`, EVERY `m ≥ 1`, and EVERY subgroup `H ≤ (ℤ/pℤ)*` of odd order `n > 1`:
    1. `(2 * p^(2m)) ∣ I_full(p, H, m)`, i.e.,
       `2^(2m-1) * S_{2m}^full(H, p) = (1 / (2p)) * ∑_{h_2,...,h_{2m} ∈ H} d(p; 1, h_2, ..., h_{2m}) ∈ ℤ`;
    2. `2^(2m-1) * S_{2m}^full(H, p) ≡ (p - 1) / 2 (mod 2)`. -/
theorem prime_denominator_and_parity {p : Nat} (hp : 3 ≤ p) (hodd_p : p % 2 = 1)
    (hprime : ∀ k, k ∣ p → k = 1 ∨ k = p)
    (H : SubgroupMod p) (hgt : 1 < H.elems.length) (hodd_n : H.elems.length % 2 = 1)
    (m : Nat) (hm : 1 ≤ m) :
    (2 * (p : Int) ^ (2 * m)) ∣ I_full p H m ∧
    (I_full p H m / (2 * (p : Int) ^ (2 * m))) % 2 = (((p - 1) / 2 : Nat) : Int) % 2 := by
  have hdvd_tr : p ∣ traceNat H := prime_dvd_trace (by omega) hprime H hgt
  have hg_eq : Nat.gcd p (traceNat H) = p := Nat.gcd_eq_left hdvd_tr
  have hlen_lt : H.elems.length < p := nodup_length_lt (by omega) H.nodup H.in_range
  have hc_eq : Nat.gcd p H.elems.length = 1 := by
    cases hprime _ (Nat.gcd_dvd_left p H.elems.length) with
    | inl h1 => exact h1
    | inr h2 =>
      have hdvd_len : p ∣ H.elems.length := by
        rcases Nat.gcd_dvd_right p H.elems.length with ⟨q, hq⟩
        rw [h2] at hq
        exact ⟨q, hq⟩
      have : p ≤ H.elems.length := Nat.le_of_dvd (by omega) hdvd_len
      omega
  have hmain := odd_denominator_and_parity hp hodd_p H hodd_n m hm
  dsimp only at hmain
  rw [hg_eq, hc_eq] at hmain
  simp only [Int.ofNat_one, Int.one_mul] at hmain
  exact hmain

/-- **Corollary (Exact Sharpness for `p ≡ 3 (mod 4)`):**
    Whenever `p ≡ 3 (mod 4)` is prime, `|H| > 1` is odd, and `m ≥ 1`,
    `(4 * p^(2m))` does NOT divide `I_full(p, H, m)`, so the denominator `2^(2m-1)` of
    `S_{2m}^full(H, p)` is exact and unimprovable. -/
theorem prime_denominator_exact_3mod4 {p : Nat} (hp : 3 ≤ p) (hp34 : p % 4 = 3)
    (hprime : ∀ k, k ∣ p → k = 1 ∨ k = p)
    (H : SubgroupMod p) (hgt : 1 < H.elems.length) (hodd_n : H.elems.length % 2 = 1)
    (m : Nat) (hm : 1 ≤ m) :
    ¬ ((4 * (p : Int) ^ (2 * m)) ∣ I_full p H m) := by
  have hodd_p : p % 2 = 1 := by omega
  have ⟨_, hpar⟩ := prime_denominator_and_parity hp hodd_p hprime H hgt hodd_n m hm
  intro h4
  rcases h4 with ⟨q, hq⟩
  have hden_pos : (0 : Int) < 2 * (p : Int) ^ (2 * m) := by
    have : (0 : Int) < (p : Int) ^ (2 * m) := Int.pow_pos (by omega)
    omega
  have hq2 : I_full p H m = (2 * (p : Int) ^ (2 * m)) * (2 * q) := by
    rw [hq]
    calc 4 * (p : Int) ^ (2 * m) * q
        = 2 * (2 * (p : Int) ^ (2 * m)) * q := by
          congr 1; omega
      _ = 2 * (p : Int) ^ (2 * m) * (2 * q) := by
          rw [Int.mul_comm 2 (2 * (p : Int) ^ (2 * m)), Int.mul_assoc]
  rw [hq2, Int.mul_ediv_cancel_left (2 * q) (by omega)] at hpar
  omega

end HigherDimDedekind

#print axioms HigherDimDedekind.subgroup_trace_gcd_gt_one
#print axioms HigherDimDedekind.neg_one_mem_vanishes
#print axioms HigherDimDedekind.composite_denominator_bound
#print axioms HigherDimDedekind.odd_denominator_and_parity
#print axioms HigherDimDedekind.prime_denominator_and_parity
#print axioms HigherDimDedekind.prime_denominator_exact_3mod4
