import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

namespace GrundyZeroDivisors

/-- The minimum excluded nonnegative integer. -/
def mex (options : Finset ℕ) : ℕ := Nat.find (Infinite.exists_notMem_finset options)

/-- A move splits a heap into positive unequal parts. `a` is the smaller part. -/
def nimber (n : ℕ) : ℕ :=
  mex (((Finset.range n).filter (fun a => 0 < a ∧ a < n - a)).attach.image
    (fun ⟨a, ha⟩ =>
      have bounds := Finset.mem_filter.mp ha
      have left : a < n := Finset.mem_range.mp bounds.1
      have right : n - a < n := by omega
      nimber a ^^^ nimber (n - a)))
termination_by n

/-- The value of a single heap cannot equal the xor of the values after a legal split. -/
theorem split_exclusion {z b : ℕ} (hz : 0 < z) (hb : z < b) :
    nimber (b + z) ≠ nimber z ^^^ nimber b := by
  conv_lhs => rw [nimber]
  intro h
  have absent := Nat.find_spec (Infinite.exists_notMem_finset
    (((Finset.range (b + z)).filter (fun a => 0 < a ∧ a < b + z - a)).attach.image
      (fun a => nimber a.1 ^^^ nimber (b + z - a.1))))
  change (mex _) ∉ _ at absent
  rw [h] at absent
  apply absent
  apply Finset.mem_image.mpr
  have member : z ∈ (Finset.range (b + z)).filter (fun a => 0 < a ∧ a < b + z - a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hz, by omega⟩
  exact ⟨⟨z, member⟩, Finset.mem_attach _ _, by simp⟩

/-- Every positive zero heap gives an obstruction at every larger starting heap. -/
theorem zero_shift {z b : ℕ} (hz : 0 < z) (hb : z < b) (hzero : nimber z = 0) :
    nimber (b + z) ≠ nimber b := by
  simpa [hzero] using split_exclusion hz hb

/-- A period is a positive translation with an arbitrary onset. -/
def EventuallyPeriod (p : ℕ) : Prop :=
  0 < p ∧ ∃ N, ∀ n, N ≤ n → nimber (n + p) = nimber n

/-- Given a positive zero heap z, every positive divisor p of z is excluded as an
 eventual period, for every onset. The boundary b = z is never used as a legal split. -/
theorem divisor_of_zero_not_period {z p : ℕ} (hz : 0 < z) (hzero : nimber z = 0)
    (divides : p ∣ z) : ¬ EventuallyPeriod p := by
  rintro ⟨_, N, period⟩
  let b := max N (z + 1)
  have above : N ≤ b := Nat.le_max_left _ _
  have larger : z < b := Nat.lt_of_succ_le (Nat.le_max_right _ _)
  have iter (k : ℕ) : nimber (b + p * k) = nimber b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, period _ (by omega), ih]
  obtain ⟨k, hk⟩ := divides
  exact zero_shift hz larger hzero (hk ▸ iter k)

/-- Values for the 1223-row certificate, packed in six-bit words with heap 0 in
 the least significant word (the largest value in this prefix is 32). -/
private def packed : ℕ :=
  0x11108444d1113444472511d73075cc81d3200898020dc5434550c52031482455c44571115c94502510895822458175825d60975825c30970e040309a0c22030970c25c30971022832050d61435853161435870db1c36c70d60835900c40831025c40971020cb0832c241109018228608a44228608a80229d08580216008530214c1050c414310f0d109010241109738241109744f0c43c358f0dd3da05168145a0516034450d11435850d60834420d108444211108e30240c3c330f0cc2833096814550425414580514034500c540314d11134470211608458010c00430011600430d10c6843051031440c51031420c50831420c508320210808414d10834415710560458211668459a5d40975025d408b2422c90980c54031500c54031570c85c321710528414a0c50831500d60835820d00833420d61435850c40831025c40971026840980c228308a10240409044241109010240e08530214c5853041431050c41431020c40832c20cb0832c20c40831020c40831020c40851021440851021430850c21430850c23c344f0c214e08f3820100800cc1431000c40161095840981026034550d14034500d134445511160408538201008040c00358049635258d4901520c51031560c55431420c534114d04534414d10534414d10534414d10508414210e0840c21030840c01030900c24031500c54030890c22431550c55431440c50831420c508128204a08640219008634218d1461051840892c210b2040c21030840c24030900c22030880c22030870c21431c50ce1431050cb1432c70cb0832c20c80832020c80832020c40831024040851021440851021440850c21430850c21430850c21430850c21430800c20031000c41c31073040851021440850c21430050c01480031020c808504214108004214130004c0014000500814020500810c240308e0c034308d0c234108d04234108d04234114d04534114004e0013800430840c01030040c01030840c21030840c21030840c51031440c51031420c50811420450812821030840c21030840c21030840c21030840c21030840c510314a0c530314c0c72031c80c73031c50c71432050c80832c20cb0832c20cb0832020c60831820c60831022040881021440851021440851021430850c21430850c21430850c21430850c21430850c41c31070c41c31021440851020c40831020c40831020c40830420c10850420010800441411050441411020440811020430811000c40031000c40830420c1080042001080040000

private def lookup (n : ℕ) : ℕ := (packed >>> (6 * n)) % 64

private def moves (g : ℕ → ℕ) (n : ℕ) : List ℕ :=
  (List.range ((n - 1) / 2)).map fun k => g (k + 1) ^^^ g (n - (k + 1))

/-- A row certifies mex by excluding its proposed value and realizing each smaller one. -/
private def rowOK (n : ℕ) : Bool :=
  let available := moves lookup n
  !(available.contains (lookup n)) && (List.range (lookup n)).all available.contains

private theorem heap_eq_mex (n : ℕ) : nimber n = mex (moves nimber n).toFinset := by
  rw [nimber]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, Finset.mem_range, List.mem_toFinset, moves, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ⟨_, ha, hb⟩, rfl⟩
    exact ⟨a - 1, by omega, by simp [Nat.sub_add_cancel ha]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k + 1, ⟨by omega, by omega, by omega⟩, rfl⟩

private theorem prefix_correct (ok : (List.range 1223).all rowOK = true) :
    ∀ n, n < 1223 → nimber n = lookup n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have good := List.all_eq_true.mp ok n (List.mem_range.mpr hn)
    simp only [rowOK, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      List.all_eq_true, List.mem_range, List.contains_iff_mem] at good
    have same : moves nimber n = moves lookup n := by
      apply List.map_congr_left
      intro k hk
      have hk := List.mem_range.mp hk
      rw [ih (k + 1) (by omega) (by omega), ih (n - (k + 1)) (by omega) (by omega)]
    rw [heap_eq_mex, same]
    apply Nat.le_antisymm
    · apply Nat.find_min'
      simpa using good.1
    · by_contra! smaller
      have absent := Nat.find_spec (Infinite.exists_notMem_finset (moves lookup n).toFinset)
      apply absent
      apply List.mem_toFinset.mpr
      exact good.2 _ smaller

/-- A bit is set exactly when its index occurs among the option nimbers. -/
private def optionMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| optionMask xs

private theorem mask_correct (xs : List ℕ) (i : ℕ) :
    (optionMask xs).testBit i = xs.contains i := by
  induction xs with
  | nil => simp [optionMask]
  | cons x xs ih =>
    simp only [optionMask, Nat.testBit_or, Nat.testBit_two_pow, ih, List.contains_cons]
    by_cases h : x = i
    · subst i; simp
    · simp [h, Ne.symm h]

private def quickRow (n : ℕ) : Bool :=
  let mask := optionMask (moves lookup n)
  !(mask.testBit (lookup n)) && (List.range (lookup n)).all mask.testBit

private theorem quickRow_correct (n : ℕ) : quickRow n = rowOK n := by
  have masks (xs : List ℕ) : (optionMask xs).testBit = xs.contains := funext (mask_correct xs)
  simp only [quickRow, rowOK, masks]

/-- Batches limit the amount of reduction retained by a single kernel computation. -/
private def batch (start : ℕ) := (List.range' start (min 64 (1223 - start))).all quickRow

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_0 : batch 0 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_1 : batch 64 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_2 : batch 128 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_3 : batch 192 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_4 : batch 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_5 : batch 320 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_6 : batch 384 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_7 : batch 448 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_8 : batch 512 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_9 : batch 576 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_10 : batch 640 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_11 : batch 704 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_12 : batch 768 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_13 : batch 832 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_14 : batch 896 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_15 : batch 960 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_16 : batch 1024 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_17 : batch 1088 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_18 : batch 1152 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem batch_19 : batch 1216 = true := by decide +kernel

private theorem allBatches (i : Fin 20) : batch (64 * i.val) = true := by
  fin_cases i
  · exact batch_0
  · exact batch_1
  · exact batch_2
  · exact batch_3
  · exact batch_4
  · exact batch_5
  · exact batch_6
  · exact batch_7
  · exact batch_8
  · exact batch_9
  · exact batch_10
  · exact batch_11
  · exact batch_12
  · exact batch_13
  · exact batch_14
  · exact batch_15
  · exact batch_16
  · exact batch_17
  · exact batch_18
  · exact batch_19

private theorem table_ok : (List.range 1223).all rowOK = true := by
  apply List.all_eq_true.mpr
  intro n hn
  have hn := List.mem_range.mp hn
  let i : Fin 20 := ⟨n / 64, by omega⟩
  have mem : n ∈ List.range' (64 * i.val) (min 64 (1223 - 64 * i.val)) := by
    simp only [List.mem_range'_1, i]
    omega
  rw [← quickRow_correct]
  exact List.all_eq_true.mp (allBatches i) n mem

/-- Positive zero heaps through 1222, with a kernel-checked link to the game below. -/
def recordedZeros : List ℕ := [1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282,
  285, 288, 316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392, 566, 630,
  633, 636, 639, 673, 676, 682, 685, 923, 926, 929, 932, 1222]

/-- All positive divisors of the listed heaps, without repetition. -/
def ruledOut : List ℕ := (List.range 1223).filter fun p =>
  decide (0 < p) && recordedZeros.any (fun z => decide (p ∣ z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Independent kernel computation of the divisor count. -/
theorem divisor_count : ruledOut.length = 125 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Exactly the integers 1 to 28 occur among the first 29 positive candidates. -/
theorem initial_divisors : ruledOut.takeWhile (· ≤ 29) = List.range' 1 28 := by decide +kernel

set_option maxRecDepth 8192 in
/-- The positive entries with nimber zero in the checked prefix are exactly this list. -/
private theorem zero_filter : (List.range' 1 1222).filter (fun z => decide (lookup z = 0)) =
    recordedZeros := by decide +kernel

/-- Each listed zero is a zero of the actual recursive game. -/
theorem recorded_zero_correct {z : ℕ} (hz : z ∈ recordedZeros) : nimber z = 0 := by
  rw [← zero_filter] at hz
  obtain ⟨range, iszero⟩ := List.mem_filter.mp hz
  have lt : z < 1223 := by
    simp only [List.mem_range'_1] at range
    omega
  exact (prefix_correct table_ok z lt).trans (of_decide_eq_true iszero)

/-- All 125 listed positive divisors are impossible, including arbitrarily late onsets. -/
theorem listed_divisors_not_periods {p : ℕ} (mem : p ∈ ruledOut) : ¬ EventuallyPeriod p := by
  obtain ⟨_, h⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨z, hz, divides⟩ := h.2
  have positive : ∀ z ∈ recordedZeros, 0 < z := by decide
  exact divisor_of_zero_not_period (positive z hz) (recorded_zero_correct hz) divides

/-- In particular any eventual period has length at least 29. -/
theorem period_length_at_least_29 {p : ℕ} (period : EventuallyPeriod p) : 29 ≤ p := by
  by_contra! small
  have pos := period.1
  have member : p ∈ List.range' 1 28 := by simp [List.mem_range'_1]; omega
  rw [← initial_divisors] at member
  exact listed_divisors_not_periods (List.takeWhile_subset _ member) period

end GrundyZeroDivisors
