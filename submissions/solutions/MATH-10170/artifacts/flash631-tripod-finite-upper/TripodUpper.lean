import Std

/-! A finite tripod occupies three positive coordinate arms of length n.
The three-projection certificate bounds the number of centers in [0,n)^3
by 210, 408 and 488 for n = 22, 31 and 34, respectively. -/
namespace TripodUpper

abbrev Centers := Nat → Nat → Nat → Prop

def Occupies (n x y z a b c : Nat) : Prop :=
  (x ≤ a ∧ a < x+n ∧ b = y ∧ c = z) ∨
  (y ≤ b ∧ b < y+n ∧ a = x ∧ c = z) ∨
  (z ≤ c ∧ c < z+n ∧ a = x ∧ b = y)

structure Packing (n : Nat) (s : Centers) : Prop where
  inside : ∀ {x y z}, s x y z → x < n ∧ y < n ∧ z < n
  disjoint : ∀ {x y z u v w}, s x y z → s u v w →
    (x ≠ u ∨ y ≠ v ∨ z ≠ w) → ∀ a b c,
    ¬ (Occupies n x y z a b c ∧ Occupies n u v w a b c)

private def Ordered (x y z u v w : Nat) : Prop :=
  (x < u ∧ y < v) ∨ (x < u ∧ z < w) ∨ (y < v ∧ z < w)

private theorem compareCenters {n s} (p : Packing n s) {x y z u v w}
    (ha : s x y z) (hb : s u v w) :
    (x = u ∧ y = v ∧ z = w) ∨ Ordered x y z u v w ∨ Ordered u v w x y z := by
  apply Classical.byContradiction
  intro h
  obtain ⟨hx, hy, hz⟩ := p.inside ha
  obtain ⟨hu, hv, hw⟩ := p.inside hb
  have hd : x ≠ u ∨ y ≠ v ∨ z ≠ w := by omega
  apply p.disjoint ha hb hd (max x u) (max y v) (max z w)
  unfold Ordered at h
  constructor <;> unfold Occupies <;> omega

private theorem uniqueX {n s} (p : Packing n s) {x u y z}
    (a : s x y z) (b : s u y z) : x = u := by
  have h := compareCenters p a b
  unfold Ordered at h
  omega

private theorem uniqueY {n s} (p : Packing n s) {x y v z}
    (a : s x y z) (b : s x v z) : y = v := by
  have h := compareCenters p a b
  unfold Ordered at h
  omega

private theorem uniqueZ {n s} (p : Packing n s) {x y z w}
    (a : s x y z) (b : s x y w) : z = w := by
  have h := compareCenters p a b
  unfold Ordered at h
  omega

/-- If a color occurs in both the row and the column of an entry, it is that entry's color. -/
theorem crossingColor {n s} (p : Packing n s) {x y z u v w}
    (a : s x y z) (b : s x v w) (c : s u y w) : w = z := by
  have h₁ := compareCenters p a b
  have h₂ := compareCenters p a c
  have h₃ := compareCenters p b c
  unfold Ordered at *
  omega

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem totalCongr {n} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, total, ih (by intros; apply h; omega), h n (by omega)]

private theorem totalMono {n} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_le_add (ih (by intros; apply h; omega)) (h n (by omega))

private theorem totalAdd (n) (f g : Nat → Int) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih]; omega

private theorem totalConst (n : Nat) (c : Int) :
    total n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem totalMul (n) (f : Nat → Int) (c : Int) :
    total n (fun i => f i * c) = total n f * c := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Int.add_mul]

private theorem totalSwap (n m) (f : Nat → Nat → Int) :
    total n (fun x => total m (f x)) = total m (fun y => total n (fun x => f x y)) := by
  induction n with
  | zero => simp [total, totalConst]
  | succ n ih => simp only [total, ih, totalAdd]

noncomputable def indicator (h : Prop) : Int := by
  classical
  exact if h then 1 else 0

private theorem totalSingle (n a) (ha : a < n) :
    total n (fun i => indicator (i = a)) = 1 := by
  classical
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [total]
    by_cases hn : n = a
    · have h₀ : total n (fun i => indicator (i = a)) = total n (fun _ => 0) :=
        totalCongr (by intro i hi; simp [indicator, show i ≠ a by omega])
      rw [h₀, totalConst]
      simp [indicator, hn]
    · rw [ih (by omega)]
      simp [indicator, hn]

private theorem totalUnique {n} (p : Nat → Prop)
    (hu : ∀ i j, p i → p j → i = j) :
    total n (fun i => indicator (p i)) = indicator (∃ i, i < n ∧ p i) := by
  classical
  by_cases hex : ∃ i, i < n ∧ p i
  · obtain ⟨a, ha, hpa⟩ := hex
    have e : total n (fun i => indicator (p i)) = total n (fun i => indicator (i = a)) := by
      apply totalCongr
      intro i _
      exact congrArg indicator (propext ⟨fun hi => hu i a hi hpa, fun h => h ▸ hpa⟩)
    rw [e, totalSingle n a ha]
    simp [indicator, show ∃ i, i < n ∧ p i from ⟨a, ha, hpa⟩]
  · have e : total n (fun i => indicator (p i)) = total n (fun _ => 0) := by
      apply totalCongr
      intro i hi
      simp [indicator, show ¬ p i from fun h => hex ⟨i, hi, h⟩]
    rw [e, totalConst]
    simp [indicator, hex]

noncomputable def entry (n : Nat) (s : Centers) (x y : Nat) : Int :=
  indicator (∃ z, z < n ∧ s x y z)

noncomputable def row (n : Nat) (s : Centers) (x : Nat) : Int := total n (entry n s x)

noncomputable def col (n : Nat) (s : Centers) (y : Nat) : Int :=
  total n (fun x => entry n s x y)

noncomputable def size (n : Nat) (s : Centers) : Int :=
  total n (fun x => total n (fun y => total n (fun z => indicator (s x y z))))

private theorem rowColors {n s} (p : Packing n s) (x) :
    row n s x = total n (fun z => indicator (∃ v, v < n ∧ s x v z)) := by
  unfold row entry
  have expand := totalCongr (n := n) (fun y _ =>
    (totalUnique (n := n) (fun z => s x y z) (fun _ _ a b => uniqueZ p a b)).symm)
  rw [expand]
  rw [totalSwap]
  apply totalCongr
  intro z _
  exact totalUnique _ (fun _ _ a b => uniqueY p a b)

private theorem colColors {n s} (p : Packing n s) (y) :
    col n s y = total n (fun z => indicator (∃ u, u < n ∧ s u y z)) := by
  unfold col entry
  have expand := totalCongr (n := n) (fun x _ =>
    (totalUnique (n := n) (fun z => s x y z) (fun _ _ a b => uniqueZ p a b)).symm)
  rw [expand]
  rw [totalSwap]
  apply totalCongr
  intro z _
  exact totalUnique _ (fun _ _ a b => uniqueX p a b)

private theorem sizeRows {n s} (p : Packing n s) :
    size n s = total n (row n s) := by
  apply totalCongr
  intro x _
  apply totalCongr
  intro y _
  exact totalUnique _ (fun _ _ a b => uniqueZ p a b)

noncomputable def commonColumns (n : Nat) (s : Centers) (x u : Nat) : Int :=
  total n (fun k => indicator (∃ w, w < n ∧ s u k w ∧ ∃ v, s x k v))

private def gridSum (n : Nat) (f : Nat → Nat → Int) : Int :=
  total n (fun x => total n (f x))

private theorem gridCongr {n} {f g : Nat → Nat → Int}
    (h : ∀ x y, x < n → y < n → f x y = g x y) : gridSum n f = gridSum n g :=
  totalCongr (fun x hx => totalCongr (fun y hy => h x y hx hy))

private theorem gridMono {n} {f g : Nat → Nat → Int}
    (h : ∀ x y, x < n → y < n → f x y ≤ g x y) : gridSum n f ≤ gridSum n g :=
  totalMono (fun x hx => totalMono (fun y hy => h x y hx hy))

private theorem gridAdd (n) (f g : Nat → Nat → Int) :
    gridSum n (fun x y => f x y + g x y) = gridSum n f + gridSum n g := by
  simp only [gridSum, totalAdd]

private theorem gridMul (n) (f : Nat → Nat → Int) (a : Int) :
    gridSum n (fun x y => f x y * a) = gridSum n f * a := by
  simp only [gridSum, totalMul]

private noncomputable def mask (x u : Nat) : Int := indicator (u ≠ x)

private theorem maskedSum {n x} (hx : x < n) (f : Nat → Int) :
    total n (fun u => mask x u * f u) = total n f - f x := by
  classical
  have e := totalCongr (n := n) (f := fun u => mask x u * f u +
    indicator (u = x) * f x) (g := f) (by
      intro u _
      by_cases h : u = x <;> simp [mask, indicator, h])
  rw [totalAdd, totalMul, totalSingle n x hx] at e
  omega

private theorem entryCases (n s x y) : entry n s x y = 0 ∨ entry n s x y = 1 := by
  unfold entry indicator
  split <;> simp

private theorem commonProduct {n s} (p : Packing n s) (x u) :
    commonColumns n s x u = total n (fun j => entry n s x j * entry n s u j) := by
  apply totalCongr
  intro j _
  classical
  by_cases hx : ∃ z, z < n ∧ s x j z <;> by_cases hu : ∃ z, z < n ∧ s u j z
  · obtain ⟨v, hv, a⟩ := hx
    obtain ⟨w, hw, b⟩ := hu
    simp [entry, indicator, show ∃ w, w < n ∧ s u j w ∧ ∃ v, s x j v from
      ⟨w, hw, b, v, a⟩, show ∃ z, z < n ∧ s x j z from ⟨v,hv,a⟩,
      show ∃ z, z < n ∧ s u j z from ⟨w,hw,b⟩]
  all_goals
    have he : ¬ ∃ w, w < n ∧ s u j w ∧ ∃ v, s x j v := by
      rintro ⟨w, hw, b, v, a⟩
      first | exact hu ⟨w, hw, b⟩ | exact hx ⟨v, (p.inside a).2.2, a⟩
    simp [entry, indicator, he, hx, hu]

/-- Count ordered pairs of distinct rows meeting in a column, with a weight
on the first cell. The second row can be any other entry in that column. -/
private theorem weightedWedges (n s) (w : Nat → Nat → Int) :
    gridSum n (fun x u => total n (fun j =>
      mask x u * (entry n s x j * entry n s u j) * w x j)) =
    gridSum n (fun x j => entry n s x j * w x j * (col n s j - 1)) := by
  apply totalCongr
  intro x hx
  rw [totalSwap]
  apply totalCongr
  intro j _
  let e := entry n s
  change total n (fun u => mask x u * (e x j * e u j) * w x j) = _
  have h := totalCongr (n := n) (f := fun u => mask x u * (e x j * e u j) * w x j)
    (g := fun u => (mask x u * e u j) * (e x j * w x j)) (by intros; grind)
  rw [h, totalMul, maskedSum hx]
  change (col n s j - entry n s x j) * (entry n s x j * w x j) = _
  rcases entryCases n s x j with h | h <;> rw [h] <;> grind

private theorem integerTangent (d a : Int) : (2*a)*d ≤ d*(d-1) + a*(a+1) := by
  by_cases h : a < d
  · have := Int.mul_nonneg (a := d-a) (b := d-a-1) (by omega) (by omega)
    grind
  · have := Int.mul_nonneg_of_nonpos_of_nonpos (a := d-a) (b := d-a-1) (by omega) (by omega)
    grind

private def transpose (s : Centers) : Centers := fun x y z => s y x z

private theorem swapPacking {n s} (p : Packing n s) : Packing n (transpose s) := by
  constructor
  · intro x y z a
    obtain ⟨hy, hx, hz⟩ := p.inside a
    exact ⟨hx, hy, hz⟩
  · intro x y z u v w a b hd i j k ho
    apply p.disjoint a b (by omega) j i k
    unfold Occupies at *
    omega

private def flipYZ (s : Centers) : Centers := fun x y z => s x z y

private theorem flipPacking {n s} (p : Packing n s) : Packing n (flipYZ s) := by
  constructor
  · intro x y z a
    obtain ⟨hx, hz, hy⟩ := p.inside a
    exact ⟨hx, hy, hz⟩
  · intro x y z u v w a b hd i j k ho
    apply p.disjoint a b (by omega) i k j
    unfold Occupies at *
    omega

private noncomputable def layer (n : Nat) (s : Centers) (z : Nat) : Int := col n (flipYZ s) z

private theorem rowFlip {n s} (p : Packing n s) (x) :
    row n (flipYZ s) x = row n s x := (rowColors p x).symm

private theorem layerTrans {n s} (p : Packing n s) (z) :
    layer n (transpose s) z = layer n s z := by
  change total n (fun y => indicator (∃ x, x < n ∧ s x y z)) =
    total n (fun x => indicator (∃ y, y < n ∧ s x y z))
  have e := totalCongr (n := n) (fun y _ =>
    (totalUnique (n := n) (fun x => s x y z) (fun _ _ a b => uniqueX p a b)).symm)
  rw [e, totalSwap]
  exact totalCongr (fun x _ => totalUnique _ (fun _ _ a b => uniqueY p a b))

private noncomputable def centerSum (n : Nat) (s : Centers) (f : Nat → Nat → Nat → Int) : Int :=
  total n (fun x => total n (fun y => total n (fun z => indicator (s x y z) * f x y z)))

private theorem centerXY {n s} (p : Packing n s) (f : Nat → Nat → Int) :
    centerSum n s (fun x y _ => f x y) = gridSum n (fun x y => entry n s x y * f x y) := by
  apply gridCongr
  intro x y _ _
  rw [totalMul, totalUnique _ (fun _ _ a b => uniqueZ p a b)]
  rfl

private theorem centerFlip (n s) (f : Nat → Nat → Nat → Int) :
    centerSum n (flipYZ s) f = centerSum n s (fun x y z => f x z y) := by
  apply totalCongr
  intro x _
  exact totalSwap ..

private theorem centerTrans (n s) (f : Nat → Nat → Nat → Int) :
    centerSum n (transpose s) f = centerSum n s (fun x y z => f y x z) := totalSwap ..

private theorem centerAdd (n s) (f g : Nat → Nat → Nat → Int) :
    centerSum n s (fun x y z => f x y z + g x y z) = centerSum n s f + centerSum n s g := by
  simp only [centerSum, Int.mul_add, totalAdd]

private theorem centerMul (n s) (f : Nat → Nat → Nat → Int) (a : Int) :
    centerSum n s (fun x y z => f x y z * a) = centerSum n s f * a := by
  simp only [centerSum, ← Int.mul_assoc, totalMul]

private theorem centerConst (n s) (a : Int) :
    centerSum n s (fun _ _ _ => a) = size n s * a := by
  simp only [centerSum, size, totalMul]

private theorem centerMono {n s} {f g : Nat → Nat → Nat → Int}
    (h : ∀ x y z, s x y z → f x y z ≤ g x y z) : centerSum n s f ≤ centerSum n s g := by
  classical
  exact totalMono (fun x _ => totalMono (fun y _ => totalMono (fun z _ => by
    by_cases hs : s x y z <;> simp [indicator, hs]
    exact h _ _ _ hs)))

private theorem commonRowSum {n s} (p : Packing n s) (x u) :
    commonColumns n s x u =
    gridSum n (fun j z => indicator (s x j z) * entry n s u j) := by
  rw [commonProduct p]
  apply totalCongr
  intro j _
  rw [totalMul, totalUnique _ (fun _ _ a b => uniqueZ p a b)]
  rfl

private theorem coupledCommon {n s} (p : Packing n s) {x u} (hn : x ≠ u) :
    commonColumns n s x u + commonColumns n (flipYZ s) x u ≤ row n s x := by
  classical
  rw [commonRowSum p, commonRowSum (flipPacking p)]
  have sw : gridSum n (fun z j => indicator (flipYZ s x z j) * entry n (flipYZ s) u z) =
      gridSum n (fun j z => indicator (s x j z) * entry n (flipYZ s) u z) := totalSwap ..
  rw [sw, ← gridAdd]
  have de : gridSum n (fun j z => indicator (s x j z)) = row n s x :=
    totalCongr (fun j _ => totalUnique _ (fun _ _ a b => uniqueZ p a b))
  rw [← de]
  apply gridMono
  intro j z _ _
  by_cases a : s x j z
  · by_cases hb : ∃ v, v < n ∧ s u j v
    · have hc : ¬ ∃ k, k < n ∧ flipYZ s u z k := by
        rintro ⟨k, _, c⟩
        obtain ⟨v, _, b⟩ := hb
        have he := crossingColor p b c a
        exact hn (uniqueX p (he ▸ a) b)
      simp [a, entry, indicator, hb, hc]
    · rcases entryCases n (flipYZ s) u z with h | h <;> rw [h] <;>
        simp [indicator, a, entry, hb]
  · simp [indicator, a]

private theorem unionIndicator (r t c e f : Prop) (hr : r → c → e) (ht : t → c → f) :
    indicator r + indicator t + indicator c ≤
    (1 + indicator r * indicator t) + (indicator e + indicator f) := by
  classical
  by_cases a : r <;> by_cases b : t <;> by_cases d : c <;>
    by_cases j : e <;> by_cases k : f <;> simp_all [indicator]

private theorem unionBound {n s} (p : Packing n s) {x u j z q} (a : s x j z) (b : s u j q) :
    row n s x + row n s u + col n s j ≤
    (n : Int) + commonColumns n (flipYZ s) x u + 2 := by
  rw [rowColors p, rowColors p, colColors p, commonProduct (flipPacking p)]
  let R x w := ∃ k, k < n ∧ s x k w
  let C w := ∃ y, y < n ∧ s y j w
  have bound (w : Nat) := unionIndicator (R x w) (R u w) (C w) (w=z) (w=q)
    (by rintro ⟨_, _, hr⟩ ⟨_, _, hc⟩; exact crossingColor p a hr hc)
    (by rintro ⟨_, _, hr⟩ ⟨_, _, hc⟩; exact crossingColor p b hr hc)
  have h := totalMono (n := n) (fun w _ => bound w)
  simp only [totalAdd, totalConst, Int.mul_one, totalSingle n z (p.inside a).2.2,
    totalSingle n q (p.inside b).2.2, Int.reduceAdd] at h
  exact h

private noncomputable def flow (n : Nat) (s : Centers) (x u : Nat) : Int :=
  total n (fun j => (entry n s x j * entry n s u j) * (col n s j - ((n : Int)+2)))

private theorem integratedUnion {n s} (p : Packing n s) (x u) :
    commonColumns n s x u * (row n s x + row n s u) + flow n s x u ≤
    commonColumns n s x u * commonColumns n (flipYZ s) x u := by
  classical
  let c := commonColumns n (flipYZ s) x u
  let e := entry n s
  let r := row n s
  let d := col n s
  have h := totalMono (n := n)
    (f := fun j => (e x j * e u j) * (r x + r u) + (e x j * e u j) * (d j-((n:Int)+2)))
    (g := fun j => (e x j * e u j) * c) (by
      intro j _
      by_cases hx : ∃ z, z<n ∧ s x j z
      · by_cases hu : ∃ q, q<n ∧ s u j q
        · have ex : e x j = 1 := by simp [e, entry, indicator, hx]
          have eu : e u j = 1 := by simp [e, entry, indicator, hu]
          obtain ⟨_, _, a⟩ := hx
          obtain ⟨_, _, b⟩ := hu
          have k := unionBound p a b
          simp only [ex, eu, Int.one_mul, r, d, c]
          omega
        · simp [e, entry, indicator, hu]
      · simp [e, entry, indicator, hx])
  rw [totalAdd, totalMul, totalMul] at h
  simpa only [commonProduct p x u, flow, e, r, d, c] using h

private theorem commonNonneg (n s x u) : 0 ≤ commonColumns n s x u := by
  have e := totalMono (n := n) (f := fun _ => 0) (g := fun j =>
    indicator (∃ w, w < n ∧ s u j w ∧ ∃ v, s x j v)) (by
      intro j _; unfold indicator; split <;> decide)
  simpa only [totalConst, Int.mul_zero, commonColumns] using e

private theorem pairCoupling {n s} (p : Packing n s) {x u} (hn : x ≠ u) :
    (commonColumns n s x u + commonColumns n (flipYZ s) x u) *
      (row n s x + 2*row n s u) + 2*(flow n s x u + flow n (flipYZ s) x u) ≤ 0 := by
  let c := commonColumns n s x u
  let d := commonColumns n (flipYZ s) x u
  let rx := row n s x
  let ru := row n s u
  have h₁ := integratedUnion p x u
  have h₂ := integratedUnion (flipPacking p) x u
  rw [rowFlip p, rowFlip p] at h₂
  change c*(rx+ru) + flow n s x u ≤ c*d at h₁
  change d*(rx+ru) + flow n (flipYZ s) x u ≤ d*c at h₂
  have hd : c+d ≤ rx := coupledCommon p hn
  have nonneg : 0 ≤ c+d := Int.add_nonneg (commonNonneg ..) (commonNonneg ..)
  have mul := Int.mul_le_mul_of_nonneg_right hd nonneg
  have sq := Int.sq_nonneg (c-d)
  change (c+d)*(rx+2*ru) + _ ≤ 0
  grind

private noncomputable def weightedCommon (n : Nat) (s : Centers) (f : Nat → Nat → Int) (x u : Nat) : Int :=
  total n (fun j => (entry n s x j * entry n s u j) * f x j)

private theorem projectWedge (n s) (f : Nat → Nat → Int) :
    gridSum n (fun x u => mask x u * weightedCommon n s f x u) =
    gridSum n (fun x j => entry n s x j * f x j * (col n s j-1)) := by
  rw [← weightedWedges]
  apply gridCongr
  intro x u _ _
  unfold weightedCommon
  rw [Int.mul_comm (mask x u), ← totalMul]
  apply totalCongr
  intros
  grind

private theorem commonExchange {n s} (p : Packing n s) (x u) :
    commonColumns n s x u = commonColumns n s u x := by
  rw [commonProduct p, commonProduct p]
  apply totalCongr
  intros
  exact Int.mul_comm ..

private theorem summedAnchor {n s} (p : Packing n s) :
    gridSum n (fun x u => mask x u * (commonColumns n s x u * (row n s x + 2*row n s u)
      + 2*flow n s x u)) =
    gridSum n (fun x j => entry n s x j *
      ((3*row n s x + 2*(col n s j-((n:Int)+2)))*(col n s j-1))) := by
  let r := row n s
  let d := col n s
  let c := commonColumns n s
  let e := entry n s
  let a x u := mask x u*c x u*r x
  let b x u := mask x u*c x u*r u
  let g x u := mask x u*flow n s x u
  have splitSum : gridSum n (fun x u => mask x u * (c x u * (r x+2*r u) + 2*flow n s x u)) =
      gridSum n a + gridSum n b * 2 + gridSum n g * 2 := by
    rw [← gridMul, ← gridMul, ← gridAdd, ← gridAdd]
    apply gridCongr
    intros
    dsimp [a,b,g]
    grind
  have swap : gridSum n b = gridSum n a := by
    unfold gridSum
    rw [totalSwap]
    apply gridCongr
    intro x u _ _
    dsimp only [a,b,c]
    rw [commonExchange p u x]
    have : mask u x = mask x u := by
      unfold mask
      exact congrArg indicator (propext ne_comm)
    rw [this]
  have proj : gridSum n a = gridSum n (fun x j => e x j * r x * (d j-1)) := by
    rw [← projectWedge n s (fun x _ => r x)]
    apply gridCongr
    intro x u _ _
    simp only [a, c, commonProduct p, weightedCommon, totalMul]
    grind
  have flowProj : gridSum n g = gridSum n (fun x j => e x j*(d j-((n:Int)+2))*(d j-1)) :=
    projectWedge n s (fun _ j => d j-((n:Int)+2))
  rw [splitSum, swap, proj, flowProj, ← gridMul, ← gridMul, ← gridAdd, ← gridAdd]
  apply gridCongr
  intro x j _ _
  change e x j*r x*(d j-1)+(e x j*r x*(d j-1))*2+(e x j*(d j-((n:Int)+2))*(d j-1))*2 =
    e x j*((3*r x+2*(d j-((n:Int)+2)))*(d j-1))
  grind

private def angle (n : Nat) (a b : Int) : Int := (3*a+2*(b-((n:Int)+2)))*(b-1)

private theorem anchor {n s} (p : Packing n s) :
    centerSum n s (fun x y z => angle n (row n s x) (col n s y) +
      angle n (row n s x) (layer n s z)) ≤ 0 := by
  classical
  let expr (s : Centers) x u := mask x u * (commonColumns n s x u *
    (row n s x + 2*row n s u) + 2*flow n s x u)
  have h := gridMono (n := n) (f := fun x u => expr s x u + expr (flipYZ s) x u)
    (g := fun _ _ => 0) (by
      intro x u _ _
      dsimp only [expr]
      by_cases he : x=u
      · simp [he, mask, indicator]
      · simp only [rowFlip p]
        have hm : mask x u = 1 := by simp [mask, indicator, Ne.symm he]
        rw [hm]
        have h := pairCoupling p he
        grind)
  have h₀ : gridSum n (fun _ _ => (0:Int)) = 0 := by simp [gridSum, totalConst]
  rw [gridAdd, h₀] at h
  dsimp only [expr] at h
  rw [summedAnchor p, summedAnchor (flipPacking p)] at h
  rw [centerAdd, centerXY p]
  have flip := centerFlip n s (fun x y _ => angle n (row n (flipYZ s) x) (col n (flipYZ s) y))
  rw [centerXY (flipPacking p)] at flip
  simp only [rowFlip p] at flip h
  change _ + centerSum n s (fun x _ z => angle n (row n s x) (col n (flipYZ s) z)) ≤ 0
  rw [← flip]
  exact h

private theorem angles {n s} (p : Packing n s) :
    centerSum n s (fun x y z =>
      (angle n (row n s x) (col n s y) + angle n (row n s x) (layer n s z)) +
      (angle n (col n s y) (row n s x) + angle n (col n s y) (layer n s z)) +
      (angle n (layer n s z) (row n s x) + angle n (layer n s z) (col n s y))) ≤ 0 := by
  have hx := anchor p
  have hy := anchor (swapPacking p)
  have hz := anchor (swapPacking (flipPacking p))
  rw [centerTrans] at hy
  rw [centerTrans, centerFlip] at hz
  simp only [layerTrans p] at hy
  simp only [layerTrans (flipPacking p)] at hz
  change centerSum n s (fun x y z =>
    angle n (layer n s z) (row n (flipYZ s) x) + angle n (layer n s z) (col n s y)) ≤ 0 at hz
  simp only [rowFlip p] at hz
  rw [centerAdd n s (fun x y z =>
    (angle n (row n s x) (col n s y) + angle n (row n s x) (layer n s z)) +
    (angle n (col n s y) (row n s x) + angle n (col n s y) (layer n s z))),
    centerAdd n s (fun x y z => angle n (row n s x) (col n s y) + angle n (row n s x) (layer n s z))]
  exact Int.le_trans (Int.add_le_add (Int.add_le_add hx hy) hz) (by decide)

private theorem squareTangent (d a : Int) : (2*a+1)*d ≤ d*d+a*(a+1) := by
  have h := integerTangent d a
  grind

private theorem rowLower {n s} (p : Packing n s) (a : Int) :
    size n s*(2*a+1) ≤ centerSum n s (fun x _ _ => row n s x) + (n:Int)*(a*(a+1)) := by
  have h := totalMono (n := n) (f := fun x => row n s x*(2*a+1))
    (g := fun x => row n s x*row n s x+a*(a+1)) (by
      intro x _
      simpa only [Int.mul_comm (2*a+1)] using squareTangent (row n s x) a)
  rw [totalMul, totalAdd, totalConst, ← sizeRows p] at h
  rw [centerXY p]
  simp only [gridSum, totalMul]
  exact h

private theorem sizeTrans (n s) : size n (transpose s) = size n s := totalSwap ..
private theorem sizeFlip (n s) : size n (flipYZ s) = size n s :=
  totalCongr (fun _ _ => totalSwap ..)

private theorem degreeLower {n s} (p : Packing n s) (a : Int) :
    3*(size n s*(2*a+1)-(n:Int)*(a*(a+1))) ≤
    centerSum n s (fun x y z => row n s x + col n s y + layer n s z) := by
  have hx := rowLower p a
  have hy := rowLower (swapPacking p) a
  have hz := rowLower (swapPacking (flipPacking p)) a
  rw [sizeTrans, centerTrans] at hy
  rw [sizeTrans, sizeFlip, centerTrans, centerFlip] at hz
  change _ ≤ centerSum n s (fun _ y _ => col n s y) + _ at hy
  change _ ≤ centerSum n s (fun _ _ z => layer n s z) + _ at hz
  rw [centerAdd, centerAdd]
  change _ ≤ centerSum n s (fun x _ _ => row n s x) +
    centerSum n s (fun _ y _ => col n s y) + centerSum n s (fun _ _ z => layer n s z)
  omega

def coeff (n : Nat) (u v : Int) : Int := 3*(2*u+1)+(2*v+1)-(4*(n:Int)+18)
def intercept (n : Nat) (u v : Int) : Int :=
  3*u*(u+1)+3*v*(v+1)-12*((n:Int)+2)

private theorem centerQuadratic (n : Nat) (u v a b c : Int) :
    (a+b+c)*coeff n u v + (-intercept n u v) ≤
    (angle n a b+angle n a c)+(angle n b a+angle n b c)+(angle n c a+angle n c b) := by
  have ht := squareTangent (a+b+c) u
  have ha := squareTangent a v
  have hb := squareTangent b v
  have hc := squareTangent c v
  unfold angle coeff intercept
  grind

/-- The three coordinate projections bound the sum of squared degrees through
the degrees of the three coordinates of each individual center. -/
theorem coupledCertificate {n s} (p : Packing n s) (a u v : Int)
    (hcoeff : 0 ≤ coeff n u v) :
    (3*(size n s*(2*a+1)-(n:Int)*(a*(a+1))))*coeff n u v ≤ size n s*intercept n u v := by
  have low := Int.mul_le_mul_of_nonneg_right (degreeLower p a) hcoeff
  have h := centerMono (n := n) (s := s) (fun x y z _ =>
    centerQuadratic n u v (row n s x) (col n s y) (layer n s z))
  have h' := Int.le_trans h (angles p)
  rw [centerAdd, centerMul, centerConst] at h'
  grind

theorem improved22 {s : Centers} (p : Packing 22 s) : size 22 s ≤ 210 := by
  have h := coupledCertificate p 9 28 9 (by decide)
  simp only [coeff, intercept] at h
  omega

theorem improved31 {s : Centers} (p : Packing 31 s) : size 31 s ≤ 408 := by
  have h := coupledCertificate p 13 39 13 (by decide)
  simp only [coeff, intercept] at h
  omega

theorem improved34 {s : Centers} (p : Packing 34 s) : size 34 s ≤ 488 := by
  have h := coupledCertificate p 14 43 14 (by decide)
  simp only [coeff, intercept] at h
  omega

end TripodUpper
