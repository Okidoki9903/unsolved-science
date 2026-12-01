import Std

/-! A finite tripod occupies three positive coordinate arms of length n.
The main theorem bounds the number of centers in the half-open cube [0,n)^3. -/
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

theorem degreeBound {n s} (p : Packing n s) {x y z} (a : s x y z) :
    row n s x + col n s y ≤ (n : Int) + 1 := by
  classical
  rw [rowColors p, colColors p, ← totalAdd]
  have le := totalMono (n := n)
    (f := fun w => indicator (∃ v, v < n ∧ s x v w) + indicator (∃ u, u < n ∧ s u y w))
    (g := fun w => 1 + indicator (w = z)) (by
      intro w _
      by_cases hr : ∃ v, v < n ∧ s x v w <;> by_cases hc : ∃ u, u < n ∧ s u y w
      · obtain ⟨v, _, b⟩ := hr
        obtain ⟨u, _, c⟩ := hc
        have he := crossingColor p a b c
        simp [indicator, he, show ∃ v, v < n ∧ s x v z from ⟨v, (p.inside b).2.1, he ▸ b⟩,
          show ∃ u, u < n ∧ s u y z from ⟨u, (p.inside c).1, he ▸ c⟩]
      all_goals simp [indicator, hr, hc]; split <;> decide)
  simpa [totalAdd, totalConst, totalSingle n z (p.inside a).2.2] using le

private theorem sizeRows {n s} (p : Packing n s) :
    size n s = total n (row n s) := by
  apply totalCongr
  intro x _
  apply totalCongr
  intro y _
  exact totalUnique _ (fun _ _ a b => uniqueZ p a b)

private theorem sizeCols {n s} (p : Packing n s) :
    size n s = total n (col n s) := by
  rw [sizeRows p]
  exact totalSwap n n (entry n s)

private theorem sumSquares {n s} (p : Packing n s) :
    total n (fun x => row n s x * row n s x) +
      total n (fun y => col n s y * col n s y) ≤ size n s * ((n : Int) + 1) := by
  classical
  let e := entry n s
  let r := row n s
  let c := col n s
  have localBound (x y : Nat) :
      e x y * r x + e x y * c y ≤ e x y * ((n : Int)+1) := by
    by_cases h : ∃ z, z < n ∧ s x y z
    · have he : e x y = 1 := by simp [e, entry, indicator, h]
      obtain ⟨z, _, a⟩ := h
      simpa [he, r, c] using degreeBound p a
    · simp [e, entry, indicator, h]
  have h := totalMono (n := n) (fun x _ =>
    totalMono (n := n) (fun y _ => localBound x y))
  simp only [totalAdd, totalMul] at h
  have transpose : total n (fun x => total n (fun y => e x y * c y)) =
      total n (fun y => c y * c y) := by
    rw [totalSwap]
    simp only [totalMul]
    rfl
  rw [transpose] at h
  change total n (fun x => r x * r x) + total n (fun y => c y * c y) ≤
    total n (row n s) * _ at h
  simpa only [sizeRows p] using h

/-- The number of disjoint tripods in the cube is at most n(n+1)/2. -/
theorem packingBound {n s} (p : Packing n s) :
    2 * size n s ≤ (n : Int) * ((n : Int) + 1) := by
  let t : Int := (n : Int) + 1
  have tangent (d : Int) : 4*t*d ≤ 4*(d*d) + t*t := by
    have h := Int.sq_nonneg (2*d - t)
    grind
  have sumTangent (d : Nat → Int) : total n d * (4*t) ≤
      total n (fun i => d i * d i) * 4 + (n : Int)*(t*t) := by
    have h := totalMono (n := n) (f := fun i => d i * (4*t))
      (g := fun i => d i * d i * 4 + t*t) (by
        intro i _
        have h := tangent (d i)
        grind)
    simp only [totalAdd, totalMul, totalConst] at h
    grind
  have hr := sumTangent (row n s)
  have hc := sumTangent (col n s)
  rw [← sizeRows p] at hr
  rw [← sizeCols p] at hc
  have hs := sumSquares p
  change _ ≤ size n s * t at hs
  have combined : (2 * size n s) * t ≤ ((n : Int)*t) * t := by
    grind
  have ht : 0 < t := by unfold t; omega
  exact Int.le_of_mul_le_mul_right combined ht

noncomputable def commonColumns (n : Nat) (s : Centers) (x u : Nat) : Int :=
  total n (fun k => indicator (∃ w, w < n ∧ s u k w ∧ ∃ v, s x k v))

private theorem commonByColor {n s} (p : Packing n s) (x u : Nat) :
    commonColumns n s x u =
      total n (fun w => indicator (∃ k, k < n ∧ s u k w ∧ ∃ v, s x k v)) := by
  unfold commonColumns
  have expand := totalCongr (n := n) (fun k _ =>
    (totalUnique (n := n) (fun w => s u k w ∧ ∃ v, s x k v)
      (fun _ _ a b => uniqueZ p a.1 b.1)).symm)
  rw [expand, totalSwap]
  apply totalCongr
  intro w _
  exact totalUnique _ (fun _ _ a b => uniqueY p a.1 b.1)

private theorem indicatorBound (d r c e f : Prop) (h₁ : ¬ (d ∧ r))
    (h₂ : r → c → e) (h₃ : d → c → f) :
    indicator d + indicator r + indicator c ≤ 1 + indicator e + indicator f := by
  classical
  by_cases hd : d <;> by_cases hr : r <;> by_cases hc : c <;>
    by_cases he : e <;> by_cases hf : f <;> simp_all [indicator]

/-- At a common column, each of the other common columns gives a distinct
color missing from both the first row and the chosen column. -/
theorem commonColumnBound {n s} (p : Packing n s) {x u y z q}
    (hne : x ≠ u) (a : s x y z) (b : s u y q) :
    commonColumns n s x u + row n s x + col n s y ≤ (n : Int) + 2 := by
  classical
  rw [commonByColor p, rowColors p, colColors p, ← totalAdd, ← totalAdd]
  let R (w : Nat) := ∃ k, k < n ∧ s x k w
  let C (w : Nat) := ∃ t, t < n ∧ s t y w
  let D (w : Nat) := ∃ k, k < n ∧ s u k w ∧ ∃ v, s x k v
  have rd {w} (hr : R w) (hd : D w) : False := by
    obtain ⟨t, _, ht⟩ := hr
    obtain ⟨k, _, hk, v, hv⟩ := hd
    have he := crossingColor p hv ht hk
    apply hne
    exact uniqueX p hv (he ▸ hk)
  have rc {w} (hr : R w) (hc : C w) : w = z := by
    obtain ⟨_, _, h⟩ := hr
    obtain ⟨_, _, h'⟩ := hc
    exact crossingColor p a h h'
  have dc {w} (hd : D w) (hc : C w) : w = q := by
    obtain ⟨_, _, h, _⟩ := hd
    obtain ⟨_, _, h'⟩ := hc
    exact crossingColor p b h h'
  have pointwise (w : Nat) :
      indicator (D w) + indicator (R w) + indicator (C w) ≤
        1 + indicator (w = z) + indicator (w = q) := by
    exact indicatorBound _ _ _ _ _ (fun h => rd h.2 h.1) rc dc
  have h := totalMono (n := n) (fun w _ => pointwise w)
  simpa only [totalAdd, totalConst, Int.mul_one, totalSingle n z (p.inside a).2.2,
    totalSingle n q (p.inside b).2.2, Int.add_assoc, Int.reduceAdd] using h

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

private theorem gridMask (n : Nat) :
    gridSum n mask = (n : Int)*((n : Int)-1) := by
  unfold gridSum
  have e := totalCongr (n := n) (f := fun x => total n (mask x))
    (g := fun _ => (n : Int)-1) (by
      intro x hx
      simpa [totalConst] using maskedSum hx (fun _ => 1))
  rw [e, totalConst]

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

private noncomputable def gap (n : Nat) (s : Centers) (x j : Nat) : Int :=
  (n : Int)+1 - row n s x - col n s j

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

private theorem commonCount {n s} (p : Packing n s) :
    gridSum n (fun x u => mask x u * commonColumns n s x u) =
    total n (fun j => col n s j * (col n s j - 1)) := by
  let e := entry n s
  have h := gridCongr (n := n)
    (f := fun x u => mask x u * commonColumns n s x u)
    (g := fun x u => total n (fun j => mask x u * (e x j * e u j) * 1)) (by
      intro x u _ _
      rw [commonProduct p]
      simp only [Int.mul_one, Int.mul_comm (mask x u), totalMul, e])
  rw [h, weightedWedges]
  simp only [Int.mul_one]
  rw [gridSum, totalSwap]
  simp only [totalMul]
  rfl

private theorem fourCycles {n s} (p : Packing n s) :
    gridSum n (fun x u => mask x u * commonColumns n s x u * (commonColumns n s x u - 1)) ≤
    gridSum n (fun x j => entry n s x j * gap n s x j * (col n s j - 1)) := by
  classical
  let e := entry n s
  let c := commonColumns n s
  let h := gap n s
  have step (x u j : Nat) :
      (e x j * e u j) * (mask x u * (c x u - 1)) ≤ mask x u * (e x j * e u j) * h x j := by
    by_cases eq : u = x
    · simp [mask, indicator, eq]
    by_cases hx : ∃ z, z < n ∧ s x j z
    · by_cases hu : ∃ z, z < n ∧ s u j z
      · have ex : e x j = 1 := by simp [e, entry, indicator, hx]
        have eu : e u j = 1 := by simp [e, entry, indicator, hu]
        obtain ⟨_, _, a⟩ := hx
        obtain ⟨_, _, b⟩ := hu
        have k := commonColumnBound p (Ne.symm eq) a b
        simp [ex, eu, mask, indicator, eq, c, h, gap]
        omega
      · simp [e, entry, indicator, hu]
    · simp [e, entry, indicator, hx]
  have summed := gridMono (n := n) (fun x u _ _ => totalMono (n := n) (fun j _ => step x u j))
  change _ ≤ gridSum n (fun x u => total n (fun j =>
    mask x u * (entry n s x j * entry n s u j) * gap n s x j)) at summed
  rw [weightedWedges] at summed
  apply Int.le_trans (Int.le_of_eq ?_) summed
  apply gridCongr
  intro x u _ _
  rw [totalMul, ← commonProduct p]
  change mask x u * c x u * (c x u - 1) = c x u * (mask x u * (c x u - 1))
  grind

private theorem integerTangent (d a : Int) : (2*a)*d ≤ d*(d-1) + a*(a+1) := by
  by_cases h : a < d
  · have := Int.mul_nonneg (a := d-a) (b := d-a-1) (by omega) (by omega)
    grind
  · have := Int.mul_nonneg_of_nonpos_of_nonpos (a := d-a) (b := d-a-1) (by omega) (by omega)
    grind

private noncomputable def wedges (n : Nat) (d : Nat → Int) : Int :=
  total n (fun i => d i * (d i - 1))

private theorem directionalCount {n s} (p : Packing n s) (b : Int) :
    wedges n (col n s) * (2*b) ≤
      gridSum n (fun x j => entry n s x j * gap n s x j * (col n s j - 1)) +
      ((n : Int)*((n : Int)-1)) * (b*(b+1)) := by
  let c := commonColumns n s
  have h := gridMono (n := n)
    (f := fun x u => (mask x u * c x u) * (2*b))
    (g := fun x u => mask x u * c x u * (c x u - 1) + mask x u * (b*(b+1))) (by
      intro x u _ _
      have k := integerTangent (c x u) b
      by_cases h : u = x <;> simp [mask, indicator, h] <;> grind)
  rw [gridMul, gridAdd, gridMul, gridMask] at h
  rw [wedges, ← commonCount p]
  exact Int.le_trans h (Int.add_le_add_right (fourCycles p) _)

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

private theorem rowCount {n s} (p : Packing n s) (b : Int) :
    wedges n (row n s) * (2*b) ≤
      gridSum n (fun x j => entry n s x j * gap n s x j * (row n s x - 1)) +
      ((n : Int)*((n : Int)-1)) * (b*(b+1)) := by
  have h := directionalCount (swapPacking p) b
  have e : gridSum n (fun x j => entry n (transpose s) x j *
      gap n (transpose s) x j * (col n (transpose s) j - 1)) =
      gridSum n (fun x j => entry n s x j * gap n s x j * (row n s x - 1)) := by
    unfold gridSum
    rw [totalSwap]
    apply totalCongr
    intro x _
    apply totalCongr
    intro j _
    change entry n s x j * ((n : Int)+1-col n s j-row n s x) * (row n s x-1) =
      entry n s x j * ((n : Int)+1-row n s x-col n s j) * (row n s x-1)
    grind
  rw [e] at h
  exact h

private theorem bothWedges {n s} (p : Packing n s) :
    gridSum n (fun x j => entry n s x j * gap n s x j) +
      (wedges n (row n s) + wedges n (col n s)) = size n s * ((n : Int)-1) := by
  let e := entry n s
  let r := row n s
  let c := col n s
  have hr : gridSum n (fun x j => e x j * (r x - 1)) = wedges n r := by
    simp only [gridSum, totalMul]
    rfl
  have hc : gridSum n (fun x j => e x j * (c j - 1)) = wedges n c := by
    rw [gridSum, totalSwap]
    simp only [totalMul]
    rfl
  have hm : gridSum n e = size n s := (sizeRows p).symm
  change gridSum n (fun x j => e x j * gap n s x j) + (wedges n r + wedges n c) = _
  rw [← hr, ← hc, ← gridAdd, ← gridAdd, ← hm, ← gridMul]
  apply gridCongr
  intro x j _ _
  unfold gap
  change e x j * ((n : Int)+1-r x-c j) + (e x j*(r x-1)+e x j*(c j-1)) = _
  grind

private theorem gapEnvelope {n s} (p : Packing n s) (k : Int) :
    gridSum n (fun x j => entry n s x j * gap n s x j * (row n s x - 1)) +
    gridSum n (fun x j => entry n s x j * gap n s x j * (col n s j - 1)) ≤
    size n s * (k*(k+1)) +
    gridSum n (fun x j => entry n s x j * gap n s x j) * ((n : Int)-2-2*k) := by
  have hm : gridSum n (entry n s) = size n s := (sizeRows p).symm
  rw [← hm, ← gridMul, ← gridMul, ← gridAdd, ← gridAdd]
  apply gridMono
  intro x j _ _
  have t := integerTangent (gap n s x j) k
  rcases entryCases n s x j with he | he <;> rw [he]
  · simp
  · simp only [Int.one_mul]
    unfold gap at *
    grind

private theorem degreeTangent (n : Nat) (d : Nat → Int) (a : Int) :
    total n d * (2*a) ≤ wedges n d + (n : Int)*(a*(a+1)) := by
  have h := totalMono (n := n) (f := fun i => d i * (2*a))
    (g := fun i => d i * (d i-1) + a*(a+1)) (by
      intro i _
      have := integerTangent (d i) a
      grind)
  simp only [totalAdd, totalMul, totalConst] at h
  change _ ≤ wedges n d + _ at h
  grind

/-- Integer supporting lines for the four-cycle and missing-color counts. -/
theorem countCertificate {n s} (p : Packing n s) (a b k : Int)
    (hc : 0 ≤ 2*b+(n : Int)-2-2*k) :
    (4*a*size n s-2*(n : Int)*a*(a+1)) * (2*b+(n : Int)-2-2*k) ≤
    size n s * (k*(k+1)) + size n s * ((n : Int)-1) * ((n : Int)-2-2*k) +
    2*(n : Int)*((n : Int)-1)*b*(b+1) := by
  let w := wedges n (row n s) + wedges n (col n s)
  have dr := degreeTangent n (row n s) a
  have dc := degreeTangent n (col n s) a
  rw [← sizeRows p] at dr
  rw [← sizeCols p] at dc
  have dw : 4*a*size n s - 2*(n : Int)*a*(a+1) ≤ w := by
    dsimp [w]
    grind
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right dw hc)
  have r := rowCount p b
  have c := directionalCount p b
  have upper := gapEnvelope p k
  have wh := bothWedges p
  change _ + w = _ at wh
  have miss : gridSum n (fun x j => entry n s x j * gap n s x j) =
      size n s * ((n : Int)-1) - w := by omega
  rw [miss] at upper
  change _ ≤ _ at upper
  dsimp [w] at *
  grind

theorem bound31 {s : Centers} (p : Packing 31 s) : size 31 s ≤ 421 := by
  have h := countCertificate p 13 5 4 (by decide)
  omega

theorem bound34 {s : Centers} (p : Packing 34 s) : size 34 s ≤ 505 := by
  have h := countCertificate p 14 6 5 (by decide)
  omega

end TripodUpper
