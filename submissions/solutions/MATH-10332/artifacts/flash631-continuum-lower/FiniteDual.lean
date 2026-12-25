import Std

namespace MinimumOverlap

open Std Lean.Grind

variable {R : Type u} [CommRing R]

/-- Sum a function over a finite list. -/
def total (indices : List I) (f : I → R) : R := (indices.map f).sum

@[simp] theorem total_nil (f : I → R) : total [] f = 0 := rfl

@[simp] theorem total_cons (i : I) (indices : List I) (f : I → R) :
    total (i :: indices) f = f i + total indices f := rfl

private theorem total_sub (indices : List I) (f g : I → R) :
    total indices (fun i => f i - g i) = total indices f - total indices g := by
  induction indices with
  | nil => simp; grind
  | cons i tail ih => simp only [total_cons, ih]; grind

private theorem total_mul (indices : List I) (f : I → R) (c : R) :
    total indices (fun i => f i * c) = total indices f * c := by
  induction indices with
  | nil => simp [Semiring.zero_mul]
  | cons i tail ih => simp only [total_cons, ih]; grind

private theorem total_zero (indices : List I) : total indices (fun _ => (0 : R)) = 0 := by
  induction indices with
  | nil => rfl
  | cons i tail ih => simp [ih, Semiring.add_zero]

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LawfulOrderLT R] in
private theorem total_le {indices : List I} {f g : I → R}
    (h : ∀ i ∈ indices, f i ≤ g i) : total indices f ≤ total indices g := by
  induction indices with
  | nil => simp [Std.le_refl]
  | cons i tail ih =>
    simp only [total_cons]
    exact OrderedAdd.add_le_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

omit [LawfulOrderLT R] in
private theorem total_nonneg {indices : List I} {f : I → R}
    (h : ∀ i ∈ indices, 0 ≤ f i) : 0 ≤ total indices f := by
  rw [← total_zero indices]
  exact total_le h

/-- A directed Bernoulli mismatch with independent draws. -/
def directedMismatch (a b : R) : R := a * (1 - b)

/-- The directed mismatch obeys a triangle inequality, including repeated probabilities. -/
theorem directedTriangle (a b c : R) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    directedMismatch a c ≤ directedMismatch a b + directedMismatch b c := by
  have ab : 0 ≤ 1 - b := by grind
  have aa : 0 ≤ 1 - a := by grind
  have ac : 0 ≤ 1 - c := by grind
  have h₁ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ab ha.1) hc.1
  have h₂ := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hb.1 aa) ac
  unfold directedMismatch
  grind

/-- Last probability in a chain, with an explicit initial vertex. -/
def chainEnd (a : R) : List R → R
  | [] => a
  | b :: rest => chainEnd b rest

/-- Sum of mismatch costs along the chain. -/
def chainCost (a : R) : List R → R
  | [] => 0
  | b :: rest => directedMismatch a b + chainCost b rest

/-- The endpoint mismatch is bounded by the cost of any chain with at least one edge. -/
theorem directedChain (a b : R) (tail : List R) (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) (ht : ∀ c ∈ tail, 0 ≤ c ∧ c ≤ 1) :
    directedMismatch a (chainEnd b tail) ≤ directedMismatch a b + chainCost b tail := by
  induction tail generalizing a b with
  | nil => simp [chainEnd, chainCost, Semiring.add_zero, Std.le_refl]
  | cons c rest ih =>
    have hc := ht c List.mem_cons_self
    have hr (d : R) (hd : d ∈ rest) := ht d (List.mem_cons_of_mem _ hd)
    simp only [chainEnd, chainCost]
    exact Std.le_trans (ih a c ha hc hr) (by
      have p := directedTriangle a b c ha hb hc
      grind)

/-- A finite expectation preserves the endpoint inequality for arbitrary chains. -/
theorem expectedDirectedChain (samples : List I) (w a b : I → R) (paths : I → List R)
    (hw : ∀ i ∈ samples, 0 ≤ w i)
    (ha : ∀ i ∈ samples, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ samples, 0 ≤ b i ∧ b i ≤ 1)
    (hp : ∀ i ∈ samples, ∀ c ∈ paths i, 0 ≤ c ∧ c ≤ 1) :
    total samples (fun i => w i * directedMismatch (a i) (chainEnd (b i) (paths i))) ≤
      total samples (fun i => w i * (directedMismatch (a i) (b i) + chainCost (b i) (paths i))) := by
  apply total_le
  intro i hi
  exact OrderedRing.mul_le_mul_of_nonneg_left
    (directedChain (a i) (b i) (paths i) (ha i hi) (hb i hi) (hp i hi)) (hw i hi)

variable [DecidableLE R]

/-- Positive part. The decidable order is explicit in the abstract ring. -/
def positive (z : R) : R := if 0 ≤ z then z else 0

private theorem positive_nonneg (a : R) : 0 ≤ positive a := by
  unfold positive
  split <;> grind

private theorem positive_sub (a : R) : positive a - a = positive (-a) := by
  unfold positive
  split <;> split <;> grind

/-- A lag with a signed coefficient and an upper-cap multiplier. -/
structure Side (R : Type u) where
  weight : R
  cap : R
  value : R

def Side.norm (s : Side R) : R := positive s.weight * s.cap

def Side.contribution (s : Side R) : R := s.weight * s.value

def Side.slack (s : Side R) (Ω : R) : R := s.norm * Ω - s.contribution

private theorem sideSlack (s : Side R) (Ω : R) :
    s.slack Ω = positive s.weight * (s.cap * Ω - s.value) + positive (-s.weight) * s.value := by
  unfold Side.slack Side.norm Side.contribution
  rw [← positive_sub]
  grind

private theorem sideLower (s : Side R) (Ω x : R) (hs₀ : 0 ≤ s.value)
    (hs₁ : s.value ≤ s.cap * Ω) (hx : x ≤ positive s.weight) :
    x * (s.cap * Ω - s.value) ≤ s.slack Ω := by
  rw [sideSlack]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hx (show 0 ≤ s.cap * Ω - s.value by grind)
  have h₂ := OrderedRing.mul_nonneg (positive_nonneg (-s.weight)) hs₀
  grind

/-- A pair of interior signed lags and the amount charged against both signs. -/
structure LagPair (R : Type u) where
  plusWeight : R
  minusWeight : R
  plusValue : R
  minusValue : R
  spend : R
  slope : R

def LagPair.plus (p : LagPair R) : Side R := ⟨p.plusWeight, 1, p.plusValue⟩
def LagPair.minus (p : LagPair R) : Side R := ⟨p.minusWeight, 1, p.minusValue⟩

def LagPair.norm (p : LagPair R) : R := p.plus.norm + p.minus.norm
def LagPair.contribution (p : LagPair R) : R := p.plus.contribution + p.minus.contribution
def LagPair.slack (p : LagPair R) (Ω : R) : R := p.norm * Ω - p.contribution

def LagPair.valid (p : LagPair R) (Ω S₀ : R) : Prop :=
  (0 ≤ p.plusValue ∧ p.plusValue ≤ Ω) ∧
  (0 ≤ p.minusValue ∧ p.minusValue ≤ Ω) ∧
  (0 ≤ p.spend ∧ p.spend ≤ positive p.plusWeight ∧ p.spend ≤ positive p.minusWeight) ∧
  p.plusValue + p.minusValue ≤ p.slope * S₀

private theorem pairLower (p : LagPair R) (Ω S₀ : R) (h : p.valid Ω S₀) :
    (2 * p.spend) * Ω - (p.slope * p.spend) * S₀ ≤ p.slack Ω := by
  obtain ⟨hp, hm, ⟨h₀, hx, hy⟩, hsum⟩ := h
  have Hplus := sideLower p.plus Ω p.spend hp.1 (by simpa [LagPair.plus, Semiring.one_mul] using hp.2) hx
  have Hminus := sideLower p.minus Ω p.spend hm.1 (by simpa [LagPair.minus, Semiring.one_mul] using hm.2) hy
  have H := OrderedRing.mul_le_mul_of_nonneg_left hsum h₀
  simp only [LagPair.plus, LagPair.minus, Semiring.one_mul] at Hplus Hminus
  unfold LagPair.slack LagPair.norm LagPair.contribution Side.slack at *
  unfold LagPair.plus LagPair.minus Side.norm Side.contribution at *
  grind

/-- Data for one summand of the diagonal-deficit recovery. -/
structure Cell (R : Type u) where
  weight : R
  capacity : R
  deficit : R

def Cell.penalty (c : Cell R) (θ : R) : R := positive (θ - c.weight) * c.capacity

private theorem thresholdTerm (c : Cell R) (θ : R) (h₀ : 0 ≤ c.deficit)
    (h₁ : c.deficit ≤ c.capacity) :
    θ * c.deficit - c.penalty θ ≤ c.weight * c.deficit := by
  unfold Cell.penalty positive
  split
  · rename_i h
    have H := OrderedRing.mul_le_mul_of_nonneg_left h₁ h
    grind
  · rename_i h
    have h' : θ - c.weight ≤ 0 := by grind
    have H := OrderedRing.mul_le_mul_of_nonneg_right h' h₀
    grind

/-- The threshold recovery keeps a uniform diagonal coefficient and pays an
exact penalty against the cell capacities. -/
theorem thresholdDiagonal (cells : List (Cell R)) (θ : R)
    (h : ∀ c ∈ cells, 0 ≤ c.deficit ∧ c.deficit ≤ c.capacity) :
    θ * total cells Cell.deficit - total cells (fun c => c.penalty θ) ≤
      total cells (fun c => c.weight * c.deficit) := by
  have ht := total_le (indices := cells) (fun c hc => thresholdTerm c θ (h c hc).1 (h c hc).2)
  rw [total_sub] at ht
  have hmul : total cells (fun c => θ * c.deficit) = θ * total cells Cell.deficit := by
    have H := total_mul cells Cell.deficit θ
    simpa only [CommSemiring.mul_comm] using H
  rw [hmul] at ht
  exact ht

/-- The coefficient of the peak after accounting for positive weights and caps. -/
def dualNorm (zeroWeight : R) (pairs : List (LagPair R)) (extra : List (Side R)) : R :=
  positive zeroWeight + total pairs LagPair.norm + total extra Side.norm

/-- The weighted sum of signed lag values, before extracting any slack. -/
def signedSum (zeroWeight S₀ : R) (pairs : List (LagPair R)) (extra : List (Side R)) : R :=
  zeroWeight * S₀ + total pairs LagPair.contribution + total extra Side.contribution

/-- Total lag-pair slope debit. -/
def debit (pairs : List (LagPair R)) : R := total pairs (fun p => p.slope * p.spend)

/-- Four times the remaining zero-lag coefficient. -/
def scaledRemainder (n θ zeroWeight : R) (pairs : List (LagPair R)) : R :=
  2 * n * θ + 4 * (positive (-zeroWeight) - debit pairs)

/-- Nonnegative slack from unused signed sides remains valid even with negative
weights. Each charged pair removes twice its spend from the peak coefficient. -/
theorem signedSlackSum (pairs : List (LagPair R)) (extra : List (Side R)) (zeroWeight Ω S₀ : R)
    (hzero : 0 ≤ S₀ ∧ S₀ ≤ Ω)
    (hp : ∀ p ∈ pairs, p.valid Ω S₀)
    (he : ∀ s ∈ extra, 0 ≤ s.value ∧ s.value ≤ s.cap * Ω) :
    signedSum zeroWeight S₀ pairs extra ≤
      (dualNorm zeroWeight pairs extra - 2 * total pairs LagPair.spend) * Ω -
        (positive (-zeroWeight) - debit pairs) * S₀ := by
  have hPair := total_le (indices := pairs) (fun p h => pairLower p Ω S₀ (hp p h))
  simp only [LagPair.slack] at hPair
  rw [total_sub, total_sub, total_mul, total_mul, total_mul] at hPair
  have hm : total pairs (fun p => 2 * p.spend) = 2 * total pairs LagPair.spend := by
    have H := total_mul pairs LagPair.spend 2
    simpa only [CommSemiring.mul_comm] using H
  rw [hm] at hPair
  have hExtra := total_nonneg (indices := extra) (f := fun s => s.slack Ω) (fun s h => by
    have H := sideLower s Ω 0 (he s h).1 (he s h).2 (positive_nonneg s.weight)
    simpa only [Semiring.zero_mul] using H)
  simp only [Side.slack] at hExtra
  rw [total_sub, total_mul] at hExtra
  have t := sideSlack (⟨zeroWeight, 1, S₀⟩ : Side R) Ω
  simp only [Side.slack, Side.norm, Side.contribution, Semiring.mul_one, Semiring.one_mul] at t
  have q := OrderedRing.mul_nonneg (positive_nonneg zeroWeight) (show 0 ≤ Ω - S₀ by grind)
  unfold signedSum dualNorm debit
  grind

/-- Finite recombination of the signed source inequality, the threshold
diagonal, and the paired lag charges. `recovery` is the term denoted αG in
the application, and `d` is any certified floor for the zero lag. -/
theorem finiteRecombination (pairs : List (LagPair R)) (extra : List (Side R))
    (cells : List (Cell R)) (zeroWeight Ω S₀ n θ L recovery d : R)
    (hzero : 0 ≤ S₀ ∧ S₀ ≤ Ω)
    (hp : ∀ p ∈ pairs, p.valid Ω S₀)
    (he : ∀ s ∈ extra, 0 ≤ s.value ∧ s.value ≤ s.cap * Ω)
    (hc : ∀ c ∈ cells, 0 ≤ c.deficit ∧ c.deficit ≤ c.capacity)
    (hdiag : total cells Cell.deficit = 2 * n * S₀)
    (hsource : 4 * dualNorm zeroWeight pairs extra * L + recovery +
      total cells (fun c => c.weight * c.deficit) ≤ 4 * signedSum zeroWeight S₀ pairs extra)
    (hbudget : 0 ≤ scaledRemainder n θ zeroWeight pairs) (hfloor : d ≤ S₀) :
    4 * dualNorm zeroWeight pairs extra * L + recovery - total cells (fun c => c.penalty θ) +
      scaledRemainder n θ zeroWeight pairs * d ≤
       4 * (dualNorm zeroWeight pairs extra - 2 * total pairs LagPair.spend) * Ω := by
  have hd := thresholdDiagonal cells θ hc
  rw [hdiag] at hd
  have hs := signedSlackSum pairs extra zeroWeight Ω S₀ hzero hp he
  have h4 : (0 : R) ≤ 4 := by grind
  have hws := OrderedRing.mul_le_mul_of_nonneg_left hs h4
  have hr := OrderedRing.mul_le_mul_of_nonneg_left hfloor hbudget
  unfold scaledRemainder at hr ⊢
  grind

/-- A checked candidate passes from the cross-multiplied inequality to a lower
bound only with a positive coefficient. -/
theorem extractBound (den rhs candidate Ω : R) (hden : 0 < den)
    (hcandidate : den * candidate ≤ rhs) (hrecombined : rhs ≤ den * Ω) : candidate ≤ Ω := by
  by_cases h : candidate ≤ Ω
  · exact h
  · have H : Ω < candidate := by grind
    have P := OrderedRing.mul_lt_mul_of_pos_left H hden
    grind

end MinimumOverlap

#print axioms MinimumOverlap.directedTriangle
#print axioms MinimumOverlap.directedChain
#print axioms MinimumOverlap.expectedDirectedChain
#print axioms MinimumOverlap.thresholdDiagonal
#print axioms MinimumOverlap.signedSlackSum
#print axioms MinimumOverlap.finiteRecombination
#print axioms MinimumOverlap.extractBound
