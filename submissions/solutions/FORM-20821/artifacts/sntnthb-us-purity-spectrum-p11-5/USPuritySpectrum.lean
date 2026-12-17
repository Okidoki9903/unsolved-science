/-
  Resolution of the Third Part of Problem 11.5 (Ziegler-type Spectrum for Uniform S-Purity)
  from R. J. Pandey and A. K. Pandey (2026),
  "Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349.

  Problem 11.5 (third part):
    "Is there a topological space whose closed subsets correspond to the classes closed under
     products, direct limits and u-S-pure submodules?"

  Main Result (Negative Resolution):
    Over the bivariate polynomial ring R = Z[x, y] (a Noetherian UFD of characteristic 0) with the
    multiplicative subset S = {1, x, x^2, ...} consisting entirely of non-zero-divisors, the poset
    L_{uS}(R) of classes of R-modules closed under isomorphism, direct products, direct limits, and
    u-S-pure submodules is NOT distributive. Consequently, there does NOT exist any topological
    space X (in any universe) whose lattice of closed subsets is order-isomorphic (or
    order-anti-isomorphic) to L_{uS}(R).

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace USPuritySpectrum

/-! ## 1. Finite Sums over Int -/

/-- Inclusive finite sum `f 0 + f 1 + ... + f n`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => finSum n f + f (n + 1)

theorem finSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k ≤ n → f k = g k) :
    finSum n f = finSum n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (n + 1) (Nat.le_refl (n + 1))]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, Int.add_zero]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_neg (n : Nat) (f : Nat → Int) :
    finSum n (fun k => -f k) = -finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun k => c * f k) = c * finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    finSum n (fun k => f k * c) = finSum n f * c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, Int.add_mul]

theorem finSum_succ_start (n : Nat) (f : Nat → Int) :
    finSum (n + 1) f = f 0 + finSum n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finSum (n + 1) f + f (n + 2) = f 0 + (finSum n (fun k => f (k + 1)) + f (n + 2))
    rw [ih]
    omega

theorem finSum_rev (n : Nat) (f : Nat → Int) :
    finSum n (fun k => f (n - k)) = finSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finSum_succ_start]
    simp only [Nat.sub_zero]
    have h1 : finSum n (fun k => f (n + 1 - (k + 1))) = finSum n (fun k => f (n - k)) := by
      apply finSum_congr
      intro k _
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
    rw [h1, ih]
    simp only [finSum]
    omega

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_tri (n : Nat) (F : Nat → Nat → Nat → Int) :
    finSum n (fun a => finSum a (fun b => F b (a - b) (n - a))) =
    finSum n (fun b => finSum (n - b) (fun c => F b c (n - b - c))) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    have h1 : finSum n (fun a => finSum a (fun b => F b (a - b) (n + 1 - a))) =
              finSum n (fun a => finSum a (fun b => F b (a - b) ((n - a) + 1))) := by
      apply finSum_congr; intro a ha
      apply finSum_congr; intro b _
      have : n + 1 - a = (n - a) + 1 := by omega
      rw [this]
    rw [h1, ih (fun b c d => F b c (d + 1))]
    have h2 : (finSum n (fun b => F b (n + 1 - b) (n + 1 - (n + 1))) +
               F (n + 1) (n + 1 - (n + 1)) (n + 1 - (n + 1))) =
              finSum n (fun b => F b (n + 1 - b) 0) + F (n + 1) 0 0 := by
      simp only [Nat.sub_self]
    rw [h2]
    have h3 : finSum n (fun b => finSum (n - b) (fun c => F b c (n - b - c + 1))) +
              finSum n (fun b => F b (n + 1 - b) 0) =
              finSum n (fun b => finSum (n + 1 - b) (fun c => F b c (n + 1 - b - c))) := by
      rw [← finSum_add]
      apply finSum_congr
      intro b hb
      have hsub : n + 1 - b = (n - b) + 1 := by omega
      rw [hsub]
      simp only [finSum]
      have hterm : finSum (n - b) (fun c => F b c (n - b - c + 1)) =
                   finSum (n - b) (fun c => F b c (n - b + 1 - c)) := by
        apply finSum_congr; intro c hc
        have : n - b - c + 1 = n - b + 1 - c := by omega
        rw [this]
      rw [hterm]
      have hlast : n - b + 1 - (n - b + 1) = 0 := by omega
      rw [hlast]
    have h4 : F (n + 1) 0 0 =
              finSum (n + 1 - (n + 1)) (fun c => F (n + 1) c (n + 1 - (n + 1) - c)) := by
      simp only [Nat.sub_self, finSum]
    rw [← Int.add_assoc, h3, h4]

/-! ## 2. Commutative Rings, Multiplicative Subsets, and Modules -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

namespace CommRingData

theorem add_zero (R : CommRingData) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem neg_add (R : CommRingData) (a : R.Carrier) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

theorem mul_one (R : CommRingData) (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib (R : CommRingData) (a b c : R.Carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a R.zero))) h
  simp only [R.add_assoc, R.add_neg, R.add_zero] at h2
  exact h2

theorem zero_mul (R : CommRingData) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

def IsNonZeroDivisor (R : CommRingData) (s : R.Carrier) : Prop :=
  ∀ r : R.Carrier, R.mul s r = R.zero → r = R.zero

end CommRingData

structure MultSubset (R : CommRingData) where
  mem : R.Carrier → Prop
  one_mem : mem R.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (R.mul a b)

structure ModData (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

namespace ModData

theorem add_zero {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem neg_add {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.add (M.neg x) x = M.zero := by
  rw [M.add_comm, M.add_neg]

theorem add_left_cancel {R : CommRingData} (M : ModData R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add, M.zero_add, M.zero_add] at h1
  exact h1

theorem smul_zero {R : CommRingData} (M : ModData R) (r : R.Carrier) :
    M.smul r M.zero = M.zero := by
  have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.add (M.smul r M.zero) M.zero := by
    rw [← M.smul_add, M.zero_add, M.add_zero]
  exact M.add_left_cancel h

theorem zero_smul {R : CommRingData} (M : ModData R) (x : M.Carrier) :
    M.smul R.zero x = M.zero := by
  have h : M.add (M.smul R.zero x) (M.smul R.zero x) = M.add (M.smul R.zero x) M.zero := by
    rw [← M.add_smul, R.zero_add, M.add_zero]
  exact M.add_left_cancel h

theorem smul_neg {R : CommRingData} (M : ModData R) (r : R.Carrier) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  have h : M.add (M.smul r x) (M.smul r (M.neg x)) = M.add (M.smul r x) (M.neg (M.smul r x)) := by
    rw [← M.smul_add, M.add_neg, M.smul_zero, M.add_neg]
  exact M.add_left_cancel h

end ModData

structure LinMap {R : CommRingData} (M N : ModData R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

namespace LinMap

theorem map_zero {R : CommRingData} {M N : ModData R} (f : LinMap M N) :
    f.toFun M.zero = N.zero := by
  have h : N.add (f.toFun M.zero) (f.toFun M.zero) = N.add (f.toFun M.zero) N.zero := by
    rw [← f.map_add, M.zero_add, N.add_zero]
  exact N.add_left_cancel h

theorem map_neg {R : CommRingData} {M N : ModData R} (f : LinMap M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  have h : N.add (f.toFun x) (f.toFun (M.neg x)) = N.add (f.toFun x) (N.neg (f.toFun x)) := by
    rw [← f.map_add, M.add_neg, f.map_zero, N.add_neg]
  exact N.add_left_cancel h

end LinMap

structure ModIso {R : CommRingData} (M N : ModData R) where
  toFun : LinMap M N
  invFun : LinMap N M
  left_inv : ∀ x, invFun.toFun (toFun.toFun x) = x
  right_inv : ∀ y, toFun.toFun (invFun.toFun y) = y

/-! ## 3. Direct Products and Direct Limits of Modules -/

def DirectProd (R : CommRingData) (I : Type) (F : I → ModData R) : ModData R where
  Carrier := (i : I) → (F i).Carrier
  zero := fun i => (F i).zero
  add := fun x y i => (F i).add (x i) (y i)
  neg := fun x i => (F i).neg (x i)
  smul := fun r x i => (F i).smul r (x i)
  add_assoc := fun x y z => funext fun i => (F i).add_assoc (x i) (y i) (z i)
  add_comm := fun x y => funext fun i => (F i).add_comm (x i) (y i)
  zero_add := fun x => funext fun i => (F i).zero_add (x i)
  add_neg := fun x => funext fun i => (F i).add_neg (x i)
  smul_add := fun r x y => funext fun i => (F i).smul_add r (x i) (y i)
  add_smul := fun r s x => funext fun i => (F i).add_smul r s (x i)
  mul_smul := fun r s x => funext fun i => (F i).mul_smul r s (x i)
  one_smul := fun x => funext fun i => (F i).one_smul (x i)

structure DirectedPreorder where
  Idx : Type
  le : Idx → Idx → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  nonempty : Nonempty Idx
  directed : ∀ i j, ∃ k, le i k ∧ le j k

structure DirectSystem (R : CommRingData) (D : DirectedPreorder) where
  obj : D.Idx → ModData R
  map : ∀ {i j}, D.le i j → LinMap (obj i) (obj j)
  map_id : ∀ i x, (map (D.refl i)).toFun x = x
  map_comp : ∀ {i j k} (hij : D.le i j) (hjk : D.le j k) x,
    (map hjk).toFun ((map hij).toFun x) = (map (D.trans hij hjk)).toFun x

def DLimRel {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    (p q : Σ i : D.Idx, (Sys.obj i).Carrier) : Prop :=
  ∃ (k : D.Idx) (hi : D.le p.1 k) (hj : D.le q.1 k),
    (Sys.map hi).toFun p.2 = (Sys.map hj).toFun q.2

theorem DLimRel_refl {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    (p : Σ i : D.Idx, (Sys.obj i).Carrier) : DLimRel Sys p p :=
  ⟨p.1, D.refl p.1, D.refl p.1, rfl⟩

theorem DLimRel_symm {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    {p q : Σ i : D.Idx, (Sys.obj i).Carrier} (h : DLimRel Sys p q) : DLimRel Sys q p := by
  rcases h with ⟨k, hi, hj, heq⟩
  exact ⟨k, hj, hi, heq.symm⟩

theorem DLimRel_trans {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    {p q r : Σ i : D.Idx, (Sys.obj i).Carrier}
    (hpq : DLimRel Sys p q) (hqr : DLimRel Sys q r) : DLimRel Sys p r := by
  rcases hpq with ⟨k1, h1, h2, heq1⟩
  rcases hqr with ⟨k2, h3, h4, heq2⟩
  rcases D.directed k1 k2 with ⟨k3, hk1, hk2⟩
  refine ⟨k3, D.trans h1 hk1, D.trans h4 hk2, ?_⟩
  rw [← Sys.map_comp h1 hk1, heq1, Sys.map_comp h2 hk1]
  rw [← Sys.map_comp h4 hk2, ← heq2, Sys.map_comp h3 hk2]

/-- Standard quotient exactness for an equivalence relation. -/
theorem quot_exact_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ a, r a a) (hsymm : ∀ {a b}, r a b → r b a)
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (fun x => r a x) (fun x y hxy =>
    propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  have ha : P (Quot.mk r a) := hrefl a
  rw [h] at ha
  exact ha

/-- Binary quotient lift built directly from `Quot.lift`. -/
def quotLift2 {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a1 a2 ha => funext fun qb => by
      induction qb using Quot.ind with
      | _ b => exact hl a1 a2 b ha)

abbrev DirectLimitCarrier (R : CommRingData) (D : DirectedPreorder) (Sys : DirectSystem R D) : Type :=
  Quot (DLimRel Sys)

noncomputable def dlimZero (R : CommRingData) (D : DirectedPreorder) (Sys : DirectSystem R D) :
    DirectLimitCarrier R D Sys :=
  let i0 := Classical.choice D.nonempty
  Quot.mk (DLimRel Sys) ⟨i0, (Sys.obj i0).zero⟩

theorem dlim_mk_eq_zero_iff {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    (i : D.Idx) (x : (Sys.obj i).Carrier) :
    Quot.mk (DLimRel Sys) ⟨i, x⟩ = dlimZero R D Sys ↔
    ∃ (k : D.Idx) (hi : D.le i k), (Sys.map hi).toFun x = (Sys.obj k).zero := by
  constructor
  · intro h
    have hr := quot_exact_of_equiv (DLimRel_refl Sys) (DLimRel_symm Sys) (DLimRel_trans Sys) h
    rcases hr with ⟨k, hi, hi0, heq⟩
    rw [(Sys.map hi0).map_zero] at heq
    exact ⟨k, hi, heq⟩
  · intro h
    rcases h with ⟨k, hi, hx⟩
    let i0 := Classical.choice D.nonempty
    rcases D.directed k i0 with ⟨m, hkm, hi0m⟩
    apply Quot.sound
    refine ⟨m, D.trans hi hkm, hi0m, ?_⟩
    rw [← Sys.map_comp hi hkm, hx, (Sys.map hkm).map_zero, (Sys.map hi0m).map_zero]

noncomputable def dlimAddRaw {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    (p q : Σ i : D.Idx, (Sys.obj i).Carrier) : DirectLimitCarrier R D Sys :=
  let hdir := D.directed p.1 q.1
  let k := Classical.choose hdir
  let hk := Classical.choose_spec hdir
  Quot.mk (DLimRel Sys) ⟨k, (Sys.obj k).add ((Sys.map hk.1).toFun p.2) ((Sys.map hk.2).toFun q.2)⟩

theorem dlimAddRaw_eq {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    (p q : Σ i : D.Idx, (Sys.obj i).Carrier) (m : D.Idx) (hp : D.le p.1 m) (hq : D.le q.1 m) :
    dlimAddRaw Sys p q =
    Quot.mk (DLimRel Sys) ⟨m, (Sys.obj m).add ((Sys.map hp).toFun p.2) ((Sys.map hq).toFun q.2)⟩ := by
  unfold dlimAddRaw
  dsimp only
  let k := Classical.choose (D.directed p.1 q.1)
  let hk := Classical.choose_spec (D.directed p.1 q.1)
  rcases D.directed k m with ⟨u, hku, hmu⟩
  apply Quot.sound
  refine ⟨u, hku, hmu, ?_⟩
  rw [(Sys.map hku).map_add, (Sys.map hmu).map_add]
  rw [Sys.map_comp hk.1 hku, Sys.map_comp hk.2 hku]
  rw [Sys.map_comp hp hmu, Sys.map_comp hq hmu]

noncomputable def dlimAdd {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D) :
    DirectLimitCarrier R D Sys → DirectLimitCarrier R D Sys → DirectLimitCarrier R D Sys :=
  quotLift2 (dlimAddRaw Sys)
    (fun p q1 q2 hq => by
      rcases hq with ⟨k, hq1, hq2, heq⟩
      rcases D.directed p.1 k with ⟨m, hpm, hkm⟩
      rw [dlimAddRaw_eq Sys p q1 m hpm (D.trans hq1 hkm)]
      rw [dlimAddRaw_eq Sys p q2 m hpm (D.trans hq2 hkm)]
      rw [← Sys.map_comp hq1 hkm, heq, Sys.map_comp hq2 hkm])
    (fun p1 p2 q hp => by
      rcases hp with ⟨k, hp1, hp2, heq⟩
      rcases D.directed k q.1 with ⟨m, hkm, hqm⟩
      rw [dlimAddRaw_eq Sys p1 q m (D.trans hp1 hkm) hqm]
      rw [dlimAddRaw_eq Sys p2 q m (D.trans hp2 hkm) hqm]
      rw [← Sys.map_comp hp1 hkm, heq, Sys.map_comp hp2 hkm])

def dlimNeg {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D) :
    DirectLimitCarrier R D Sys → DirectLimitCarrier R D Sys :=
  Quot.lift (fun p => Quot.mk (DLimRel Sys) ⟨p.1, (Sys.obj p.1).neg p.2⟩)
    (fun p q h => by
      rcases h with ⟨k, hp, hq, heq⟩
      apply Quot.sound
      exact ⟨k, hp, hq, by rw [(Sys.map hp).map_neg, (Sys.map hq).map_neg, heq]⟩)

def dlimSmul {R : CommRingData} {D : DirectedPreorder} (Sys : DirectSystem R D)
    (r : R.Carrier) : DirectLimitCarrier R D Sys → DirectLimitCarrier R D Sys :=
  Quot.lift (fun p => Quot.mk (DLimRel Sys) ⟨p.1, (Sys.obj p.1).smul r p.2⟩)
    (fun p q h => by
      rcases h with ⟨k, hp, hq, heq⟩
      apply Quot.sound
      exact ⟨k, hp, hq, by rw [(Sys.map hp).map_smul, (Sys.map hq).map_smul, heq]⟩)

noncomputable def DirectLimit (R : CommRingData) (D : DirectedPreorder) (Sys : DirectSystem R D) :
    ModData R where
  Carrier := DirectLimitCarrier R D Sys
  zero := dlimZero R D Sys
  add := dlimAdd Sys
  neg := dlimNeg Sys
  smul := dlimSmul Sys
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    induction c using Quot.ind with | _ s =>
    rcases D.directed p.1 q.1 with ⟨k1, hpk1, hqk1⟩
    rcases D.directed k1 s.1 with ⟨m, hk1m, hsm⟩
    have hpm : D.le p.1 m := D.trans hpk1 hk1m
    have hqm : D.le q.1 m := D.trans hqk1 hk1m
    change dlimAdd Sys (dlimAddRaw Sys p q) (Quot.mk _ s) =
           dlimAdd Sys (Quot.mk _ p) (dlimAddRaw Sys q s)
    rw [dlimAddRaw_eq Sys p q m hpm hqm, dlimAddRaw_eq Sys q s m hqm hsm]
    change dlimAddRaw Sys ⟨m, _⟩ s = dlimAddRaw Sys p ⟨m, _⟩
    rw [dlimAddRaw_eq Sys ⟨m, _⟩ s m (D.refl m) hsm]
    rw [dlimAddRaw_eq Sys p ⟨m, _⟩ m hpm (D.refl m)]
    simp only [Sys.map_id, (Sys.obj m).add_assoc]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rcases D.directed p.1 q.1 with ⟨m, hpm, hqm⟩
    change dlimAddRaw Sys p q = dlimAddRaw Sys q p
    rw [dlimAddRaw_eq Sys p q m hpm hqm, dlimAddRaw_eq Sys q p m hqm hpm]
    rw [(Sys.obj m).add_comm]
  zero_add := fun a => by
    induction a using Quot.ind with | _ p =>
    let i0 := Classical.choice D.nonempty
    rcases D.directed i0 p.1 with ⟨m, hi0m, hpm⟩
    change dlimAddRaw Sys ⟨i0, (Sys.obj i0).zero⟩ p = Quot.mk (DLimRel Sys) p
    rw [dlimAddRaw_eq Sys ⟨i0, (Sys.obj i0).zero⟩ p m hi0m hpm]
    rw [(Sys.map hi0m).map_zero, (Sys.obj m).zero_add]
    apply Quot.sound
    exact ⟨m, D.refl m, hpm, Sys.map_id m _⟩
  add_neg := fun a => by
    induction a using Quot.ind with | _ p =>
    change dlimAddRaw Sys p ⟨p.1, (Sys.obj p.1).neg p.2⟩ = dlimZero R D Sys
    rw [dlimAddRaw_eq Sys p ⟨p.1, (Sys.obj p.1).neg p.2⟩ p.1 (D.refl p.1) (D.refl p.1)]
    simp only [Sys.map_id, (Sys.obj p.1).add_neg]
    exact (dlim_mk_eq_zero_iff Sys p.1 (Sys.obj p.1).zero).2
      ⟨p.1, D.refl p.1, (Sys.map (D.refl p.1)).map_zero⟩
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ p =>
    induction b using Quot.ind with | _ q =>
    rcases D.directed p.1 q.1 with ⟨m, hpm, hqm⟩
    change dlimSmul Sys r (dlimAddRaw Sys p q) =
           dlimAddRaw Sys ⟨p.1, (Sys.obj p.1).smul r p.2⟩ ⟨q.1, (Sys.obj q.1).smul r q.2⟩
    rw [dlimAddRaw_eq Sys p q m hpm hqm]
    rw [dlimAddRaw_eq Sys ⟨p.1, (Sys.obj p.1).smul r p.2⟩ ⟨q.1, (Sys.obj q.1).smul r q.2⟩ m hpm hqm]
    change Quot.mk (DLimRel Sys) ⟨m, (Sys.obj m).smul r _⟩ = _
    rw [(Sys.obj m).smul_add, (Sys.map hpm).map_smul, (Sys.map hqm).map_smul]
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ p =>
    change Quot.mk (DLimRel Sys) ⟨p.1, (Sys.obj p.1).smul (R.add r s) p.2⟩ =
           dlimAddRaw Sys ⟨p.1, (Sys.obj p.1).smul r p.2⟩ ⟨p.1, (Sys.obj p.1).smul s p.2⟩
    rw [dlimAddRaw_eq Sys ⟨p.1, (Sys.obj p.1).smul r p.2⟩ ⟨p.1, (Sys.obj p.1).smul s p.2⟩ p.1 (D.refl p.1) (D.refl p.1)]
    simp only [Sys.map_id, (Sys.obj p.1).add_smul]
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ p =>
    change Quot.mk (DLimRel Sys) ⟨p.1, (Sys.obj p.1).smul (R.mul r s) p.2⟩ =
           Quot.mk (DLimRel Sys) ⟨p.1, (Sys.obj p.1).smul r ((Sys.obj p.1).smul s p.2)⟩
    rw [(Sys.obj p.1).mul_smul]
  one_smul := fun a => by
    induction a using Quot.ind with | _ p =>
    change Quot.mk (DLimRel Sys) ⟨p.1, (Sys.obj p.1).smul R.one p.2⟩ = Quot.mk (DLimRel Sys) p
    rw [(Sys.obj p.1).one_smul]

/-! ## 4. Tensor Products and u-S-Pure Submodules (Zhang 2023) -/

inductive TensorExpr (R : CommRingData) (N M : ModData R) where
  | zero : TensorExpr R N M
  | tmul : N.Carrier → M.Carrier → TensorExpr R N M
  | add : TensorExpr R N M → TensorExpr R N M → TensorExpr R N M
  | neg : TensorExpr R N M → TensorExpr R N M

inductive TensorRel (R : CommRingData) (N M : ModData R) :
    TensorExpr R N M → TensorExpr R N M → Prop where
  | add_assoc (a b c) : TensorRel R N M (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b) : TensorRel R N M (.add a b) (.add b a)
  | zero_add (a) : TensorRel R N M (.add .zero a) a
  | add_neg (a) : TensorRel R N M (.add a (.neg a)) .zero
  | add_congr_left {a1 a2} (b) : TensorRel R N M a1 a2 → TensorRel R N M (.add a1 b) (.add a2 b)
  | add_congr_right (a) {b1 b2} : TensorRel R N M b1 b2 → TensorRel R N M (.add a b1) (.add a b2)
  | neg_congr {a1 a2} : TensorRel R N M a1 a2 → TensorRel R N M (.neg a1) (.neg a2)
  | tmul_add_left (n1 n2 m) :
      TensorRel R N M (.tmul (N.add n1 n2) m) (.add (.tmul n1 m) (.tmul n2 m))
  | tmul_add_right (n m1 m2) :
      TensorRel R N M (.tmul n (M.add m1 m2)) (.add (.tmul n m1) (.tmul n m2))
  | tmul_smul (r n m) :
      TensorRel R N M (.tmul (N.smul r n) m) (.tmul n (M.smul r m))

abbrev TensorCarrier (R : CommRingData) (N M : ModData R) : Type :=
  Quot (TensorRel R N M)

def tZero {R : CommRingData} {N M : ModData R} : TensorCarrier R N M :=
  Quot.mk (TensorRel R N M) TensorExpr.zero

def tAdd {R : CommRingData} {N M : ModData R} :
    TensorCarrier R N M → TensorCarrier R N M → TensorCarrier R N M :=
  quotLift2 (fun a b => Quot.mk (TensorRel R N M) (TensorExpr.add a b))
    (fun a _ _ h => Quot.sound (TensorRel.add_congr_right a h))
    (fun _ _ b h => Quot.sound (TensorRel.add_congr_left b h))

def tNeg {R : CommRingData} {N M : ModData R} :
    TensorCarrier R N M → TensorCarrier R N M :=
  Quot.lift (fun a => Quot.mk (TensorRel R N M) (TensorExpr.neg a))
    (fun _ _ h => Quot.sound (TensorRel.neg_congr h))

theorem tAdd_assoc {R : CommRingData} {N M : ModData R} (a b c : TensorCarrier R N M) :
    tAdd (tAdd a b) c = tAdd a (tAdd b c) := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  induction c using Quot.ind with | _ z =>
  exact Quot.sound (TensorRel.add_assoc x y z)

theorem tAdd_comm {R : CommRingData} {N M : ModData R} (a b : TensorCarrier R N M) :
    tAdd a b = tAdd b a := by
  induction a using Quot.ind with | _ x =>
  induction b using Quot.ind with | _ y =>
  exact Quot.sound (TensorRel.add_comm x y)

theorem tZero_add {R : CommRingData} {N M : ModData R} (a : TensorCarrier R N M) :
    tAdd tZero a = a := by
  induction a using Quot.ind with | _ x =>
  exact Quot.sound (TensorRel.zero_add x)

theorem tAdd_neg {R : CommRingData} {N M : ModData R} (a : TensorCarrier R N M) :
    tAdd a (tNeg a) = tZero := by
  induction a using Quot.ind with | _ x =>
  exact Quot.sound (TensorRel.add_neg x)

theorem tAdd_left_cancel {R : CommRingData} {N M : ModData R} {a b c : TensorCarrier R N M}
    (h : tAdd a b = tAdd a c) : b = c := by
  have h1 := congrArg (tAdd (tNeg a)) h
  rw [← tAdd_assoc, ← tAdd_assoc, tAdd_comm (tNeg a) a, tAdd_neg, tZero_add, tZero_add] at h1
  exact h1

theorem tNeg_add {R : CommRingData} {N M : ModData R} (a b : TensorCarrier R N M) :
    tNeg (tAdd a b) = tAdd (tNeg a) (tNeg b) := by
  apply tAdd_left_cancel (a := tAdd a b)
  rw [tAdd_neg, tAdd_assoc, ← tAdd_assoc b, tAdd_comm b (tNeg a), tAdd_assoc (tNeg a),
      tAdd_neg, tAdd_comm (tNeg a), tZero_add, tAdd_neg]

def tensorSmulExpr {R : CommRingData} {N M : ModData R} (r : R.Carrier) :
    TensorExpr R N M → TensorExpr R N M
  | .zero => .zero
  | .tmul n m => .tmul n (M.smul r m)
  | .add a b => .add (tensorSmulExpr r a) (tensorSmulExpr r b)
  | .neg a => .neg (tensorSmulExpr r a)

theorem tensorSmulExpr_sound {R : CommRingData} {N M : ModData R} (r : R.Carrier)
    {a b : TensorExpr R N M} (h : TensorRel R N M a b) :
    Quot.mk (TensorRel R N M) (tensorSmulExpr r a) =
    Quot.mk (TensorRel R N M) (tensorSmulExpr r b) := by
  induction h with
  | add_assoc _ _ _ => exact Quot.sound (TensorRel.add_assoc _ _ _)
  | add_comm _ _ => exact Quot.sound (TensorRel.add_comm _ _)
  | zero_add _ => exact Quot.sound (TensorRel.zero_add _)
  | add_neg _ => exact Quot.sound (TensorRel.add_neg _)
  | add_congr_left z _ ih =>
    exact congrArg (fun u => tAdd u (Quot.mk (TensorRel R N M) (tensorSmulExpr r z))) ih
  | add_congr_right x _ ih =>
    exact congrArg (fun v => tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr r x)) v) ih
  | neg_congr _ ih =>
    exact congrArg tNeg ih
  | tmul_add_left n1 n2 m =>
    exact Quot.sound (TensorRel.tmul_add_left n1 n2 (M.smul r m))
  | tmul_add_right n m1 m2 =>
    dsimp only [tensorSmulExpr]
    rw [M.smul_add]
    exact Quot.sound (TensorRel.tmul_add_right n (M.smul r m1) (M.smul r m2))
  | tmul_smul s n m =>
    dsimp only [tensorSmulExpr]
    have h1 : Quot.mk (TensorRel R N M) (TensorExpr.tmul (N.smul s n) (M.smul r m)) =
              Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul s (M.smul r m))) :=
      Quot.sound (TensorRel.tmul_smul s n (M.smul r m))
    rw [h1, ← M.mul_smul, R.mul_comm s r, M.mul_smul]

def TensorProd (R : CommRingData) (N M : ModData R) : ModData R where
  Carrier := TensorCarrier R N M
  zero := tZero
  add := tAdd
  neg := tNeg
  smul := fun r => Quot.lift (fun a => Quot.mk (TensorRel R N M) (tensorSmulExpr r a))
    (fun _ _ h => tensorSmulExpr_sound r h)
  add_assoc := tAdd_assoc
  add_comm := tAdd_comm
  zero_add := tZero_add
  add_neg := tAdd_neg
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    rfl
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    change Quot.mk (TensorRel R N M) (tensorSmulExpr (R.add r s) x) =
           tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr r x))
                (Quot.mk (TensorRel R N M) (tensorSmulExpr s x))
    induction x with
    | zero => exact (tZero_add tZero).symm
    | tmul n m =>
      change Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul (R.add r s) m)) =
             tAdd (Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul r m)))
                  (Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul s m)))
      rw [M.add_smul]
      exact Quot.sound (TensorRel.tmul_add_right n _ _)
    | add x y ihx ihy =>
      change tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr (R.add r s) x))
                  (Quot.mk (TensorRel R N M) (tensorSmulExpr (R.add r s) y)) =
             tAdd (tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr r x))
                        (Quot.mk (TensorRel R N M) (tensorSmulExpr r y)))
                  (tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr s x))
                        (Quot.mk (TensorRel R N M) (tensorSmulExpr s y)))
      rw [ihx, ihy]
      rw [tAdd_assoc, ← tAdd_assoc (Quot.mk (TensorRel R N M) (tensorSmulExpr s x)),
          tAdd_comm (Quot.mk (TensorRel R N M) (tensorSmulExpr s x))
                    (Quot.mk (TensorRel R N M) (tensorSmulExpr r y)),
          tAdd_assoc (Quot.mk (TensorRel R N M) (tensorSmulExpr r y)), ← tAdd_assoc]
    | neg x ihx =>
      change tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr (R.add r s) x)) =
             tAdd (tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr r x)))
                  (tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr s x)))
      rw [ihx]
      exact tNeg_add _ _
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    change Quot.mk (TensorRel R N M) (tensorSmulExpr (R.mul r s) x) =
           Quot.mk (TensorRel R N M) (tensorSmulExpr r (tensorSmulExpr s x))
    induction x with
    | zero => rfl
    | tmul n m =>
      change Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul (R.mul r s) m)) =
             Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul r (M.smul s m)))
      rw [M.mul_smul]
    | add x y ihx ihy =>
      change tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr (R.mul r s) x))
                  (Quot.mk (TensorRel R N M) (tensorSmulExpr (R.mul r s) y)) =
             tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr r (tensorSmulExpr s x)))
                  (Quot.mk (TensorRel R N M) (tensorSmulExpr r (tensorSmulExpr s y)))
      rw [ihx, ihy]
    | neg x ihx =>
      change tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr (R.mul r s) x)) =
             tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr r (tensorSmulExpr s x)))
      rw [ihx]
  one_smul := fun a => by
    induction a using Quot.ind with | _ x =>
    change Quot.mk (TensorRel R N M) (tensorSmulExpr R.one x) = Quot.mk (TensorRel R N M) x
    induction x with
    | zero => rfl
    | tmul n m =>
      change Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul R.one m)) =
             Quot.mk (TensorRel R N M) (TensorExpr.tmul n m)
      rw [M.one_smul]
    | add x y ihx ihy =>
      change tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr R.one x))
                  (Quot.mk (TensorRel R N M) (tensorSmulExpr R.one y)) =
             tAdd (Quot.mk (TensorRel R N M) x) (Quot.mk (TensorRel R N M) y)
      rw [ihx, ihy]
    | neg x ihx =>
      change tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr R.one x)) =
             tNeg (Quot.mk (TensorRel R N M) x)
      rw [ihx]

/-- If `s` annihilates `M`, then `s` annihilates `N ⊗_R M` for every `R`-module `N`. -/
theorem tensor_smul_eq_zero_of_ann {R : CommRingData} (N M : ModData R) (s : R.Carrier)
    (hann : ∀ m : M.Carrier, M.smul s m = M.zero) (z : (TensorProd R N M).Carrier) :
    (TensorProd R N M).smul s z = (TensorProd R N M).zero := by
  dsimp only [TensorProd] at z ⊢
  induction z using Quot.ind with | _ e =>
  change Quot.mk (TensorRel R N M) (tensorSmulExpr s e) = tZero
  induction e with
  | zero => rfl
  | tmul n m =>
    have h0 : Quot.mk (TensorRel R N M) (TensorExpr.tmul n M.zero) = tZero := by
      have h1 : tAdd (Quot.mk (TensorRel R N M) (TensorExpr.tmul n M.zero))
                     (Quot.mk (TensorRel R N M) (TensorExpr.tmul n M.zero)) =
                tAdd (Quot.mk (TensorRel R N M) (TensorExpr.tmul n M.zero)) tZero := by
        have h2 : Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.add M.zero M.zero)) =
                  tAdd (Quot.mk (TensorRel R N M) (TensorExpr.tmul n M.zero))
                       (Quot.mk (TensorRel R N M) (TensorExpr.tmul n M.zero)) :=
          Quot.sound (TensorRel.tmul_add_right n M.zero M.zero)
        rw [← h2, M.zero_add, tAdd_comm, tZero_add]
      exact tAdd_left_cancel h1
    change Quot.mk (TensorRel R N M) (TensorExpr.tmul n (M.smul s m)) = tZero
    rw [hann m]
    exact h0
  | add x y ihx ihy =>
    change tAdd (Quot.mk (TensorRel R N M) (tensorSmulExpr s x))
                (Quot.mk (TensorRel R N M) (tensorSmulExpr s y)) = tZero
    rw [ihx, ihy, tZero_add]
  | neg x ihx =>
    change tNeg (Quot.mk (TensorRel R N M) (tensorSmulExpr s x)) = tZero
    rw [ihx]
    have h := tAdd_neg (tZero : TensorCarrier R N M)
    rw [tZero_add] at h
    exact h

def tensorMapExpr {R : CommRingData} (N : ModData R) {M1 M2 : ModData R} (f : LinMap M1 M2) :
    TensorExpr R N M1 → TensorExpr R N M2
  | .zero => .zero
  | .tmul n m => .tmul n (f.toFun m)
  | .add a b => .add (tensorMapExpr N f a) (tensorMapExpr N f b)
  | .neg a => .neg (tensorMapExpr N f a)

theorem tensorMapExpr_sound {R : CommRingData} (N : ModData R) {M1 M2 : ModData R}
    (f : LinMap M1 M2) {a b : TensorExpr R N M1} (h : TensorRel R N M1 a b) :
    Quot.mk (TensorRel R N M2) (tensorMapExpr N f a) =
    Quot.mk (TensorRel R N M2) (tensorMapExpr N f b) := by
  induction h with
  | add_assoc x y z => exact Quot.sound (TensorRel.add_assoc _ _ _)
  | add_comm x y => exact Quot.sound (TensorRel.add_comm _ _)
  | zero_add x => exact Quot.sound (TensorRel.zero_add _)
  | add_neg x => exact Quot.sound (TensorRel.add_neg _)
  | add_congr_left z _ ih =>
    exact congrArg (fun u => tAdd u (Quot.mk (TensorRel R N M2) (tensorMapExpr N f z))) ih
  | add_congr_right x _ ih =>
    exact congrArg (fun v => tAdd (Quot.mk (TensorRel R N M2) (tensorMapExpr N f x)) v) ih
  | neg_congr _ ih =>
    exact congrArg tNeg ih
  | tmul_add_left n1 n2 m =>
    exact Quot.sound (TensorRel.tmul_add_left n1 n2 (f.toFun m))
  | tmul_add_right n m1 m2 =>
    dsimp only [tensorMapExpr]
    rw [f.map_add]
    exact Quot.sound (TensorRel.tmul_add_right n (f.toFun m1) (f.toFun m2))
  | tmul_smul r n m =>
    dsimp only [tensorMapExpr]
    rw [f.map_smul]
    exact Quot.sound (TensorRel.tmul_smul r n (f.toFun m))

def tensorMap {R : CommRingData} (N : ModData R) {M1 M2 : ModData R} (f : LinMap M1 M2) :
    LinMap (TensorProd R N M1) (TensorProd R N M2) where
  toFun := Quot.lift (fun e => Quot.mk (TensorRel R N M2) (tensorMapExpr N f e))
    (fun _ _ h => tensorMapExpr_sound N f h)
  map_add := fun a b => by
    dsimp only [TensorProd] at a b ⊢
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    rfl
  map_smul := fun r a => by
    dsimp only [TensorProd] at a ⊢
    induction a using Quot.ind with | _ e =>
    change Quot.mk (TensorRel R N M2) (tensorMapExpr N f (tensorSmulExpr r e)) =
           Quot.mk (TensorRel R N M2) (tensorSmulExpr r (tensorMapExpr N f e))
    induction e with
    | zero => rfl
    | tmul n m =>
      change Quot.mk (TensorRel R N M2) (TensorExpr.tmul n (f.toFun (M1.smul r m))) =
             Quot.mk (TensorRel R N M2) (TensorExpr.tmul n (M2.smul r (f.toFun m)))
      rw [f.map_smul]
    | add x y ihx ihy =>
      change tAdd (Quot.mk (TensorRel R N M2) (tensorMapExpr N f (tensorSmulExpr r x)))
                  (Quot.mk (TensorRel R N M2) (tensorMapExpr N f (tensorSmulExpr r y))) =
             tAdd (Quot.mk (TensorRel R N M2) (tensorSmulExpr r (tensorMapExpr N f x)))
                  (Quot.mk (TensorRel R N M2) (tensorSmulExpr r (tensorMapExpr N f y)))
      rw [ihx, ihy]
    | neg x ihx =>
      change tNeg (Quot.mk (TensorRel R N M2) (tensorMapExpr N f (tensorSmulExpr r x))) =
             tNeg (Quot.mk (TensorRel R N M2) (tensorSmulExpr r (tensorMapExpr N f x)))
      rw [ihx]

/-- Short exact sequence `0 → A →f B →g C → 0`. -/
def IsShortExact {R : CommRingData} {A B C : ModData R}
    (f : LinMap A B) (g : LinMap B C) : Prop :=
  (∀ a1 a2, f.toFun a1 = f.toFun a2 → a1 = a2) ∧
  (∀ b, g.toFun b = C.zero ↔ ∃ a, f.toFun a = b) ∧
  (∀ c, ∃ b, g.toFun b = c)

/-- Uniform `s`-exactness of a short sequence `0 → A →f B →g C → 0` for a fixed `s ∈ S`. -/
def IsSExactAt {R : CommRingData} {A B C : ModData R}
    (s : R.Carrier) (f : LinMap A B) (g : LinMap B C) : Prop :=
  (∀ a, f.toFun a = B.zero → A.smul s a = A.zero) ∧
  (∀ a, g.toFun (f.toFun a) = C.zero) ∧
  (∀ b, g.toFun b = C.zero → ∃ a, f.toFun a = B.smul s b) ∧
  (∀ c, ∃ b, g.toFun b = C.smul s c)

/--
  A monomorphism `f : A → B` is `u-S-pure` (Zhang 2023) if it fits into a short exact sequence
  `0 → A →f B →g C → 0` such that there exists `s ∈ S` making
  `0 → N ⊗_R A → N ⊗_R B → N ⊗_R C → 0` `s`-exact for every `R`-module `N`.
-/
def IsUSPureMono {R : CommRingData} (S : MultSubset R) {A B : ModData R}
    (f : LinMap A B) : Prop :=
  ∃ (C : ModData R) (g : LinMap B C),
    IsShortExact f g ∧
    ∃ s : R.Carrier, S.mem s ∧
      ∀ (N : ModData R), IsSExactAt s (tensorMap N f) (tensorMap N g)

/-! ## 5. u-S-Definable Classes and Topological Spaces -/

def ModClass (R : CommRingData) : Type 1 := ModData R → Prop

structure IsUSDefinable (R : CommRingData) (S : MultSubset R) (K : ModClass R) : Prop where
  closed_iso : ∀ {M N : ModData R}, ModIso M N → K M → K N
  closed_prod : ∀ (I : Type) (F : I → ModData R), (∀ i, K (F i)) → K (DirectProd R I F)
  closed_dlim : ∀ (D : DirectedPreorder) (Sys : DirectSystem R D),
    (∀ i, K (Sys.obj i)) → K (DirectLimit R D Sys)
  closed_uspure : ∀ {A B : ModData R} (f : LinMap A B), IsUSPureMono S f → K B → K A

def USDefClass (R : CommRingData) (S : MultSubset R) : Type 1 :=
  { K : ModClass R // IsUSDefinable R S K }

def USDefLe {R : CommRingData} {S : MultSubset R} (K1 K2 : USDefClass R S) : Prop :=
  ∀ M : ModData R, K1.1 M → K2.1 M

structure TopSpace.{u} (X : Type u) where
  IsClosed : (X → Prop) → Prop
  closed_empty : IsClosed (fun _ => False)
  closed_univ : IsClosed (fun _ => True)
  closed_union : ∀ {F G}, IsClosed F → IsClosed G → IsClosed (fun x => F x ∨ G x)
  closed_sInter : ∀ (Fam : (X → Prop) → Prop),
    (∀ F, Fam F → IsClosed F) → IsClosed (fun x => ∀ F, Fam F → F x)

def ClosedSet.{u} {X : Type u} (T : TopSpace X) : Type u :=
  { F : X → Prop // T.IsClosed F }

def ClosedLe.{u} {X : Type u} {T : TopSpace X} (F G : ClosedSet T) : Prop :=
  ∀ x : X, F.1 x → G.1 x

def closedInter.{u} {X : Type u} {T : TopSpace X} (F G : ClosedSet T) : ClosedSet T :=
  ⟨fun x => F.1 x ∧ G.1 x, by
    have h := T.closed_sInter (fun H => H = F.1 ∨ H = G.1) (fun H hH => by
      cases hH with
      | inl h => rw [h]; exact F.2
      | inr h => rw [h]; exact G.2)
    have heq : (fun x => F.1 x ∧ G.1 x) = (fun x => ∀ H, (H = F.1 ∨ H = G.1) → H x) := by
      funext x
      exact propext ⟨fun ⟨h1, h2⟩ H hH => by cases hH with | inl h => rw [h]; exact h1 | inr h => rw [h]; exact h2,
                     fun h => ⟨h F.1 (Or.inl rfl), h G.1 (Or.inr rfl)⟩⟩
    rw [heq]
    exact h⟩

def closedUnion.{u} {X : Type u} {T : TopSpace X} (F G : ClosedSet T) : ClosedSet T :=
  ⟨fun x => F.1 x ∨ G.1 x, T.closed_union F.2 G.2⟩

structure OrderIso.{u, v} (α : Type u) (β : Type v)
    (leA : α → α → Prop) (leB : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_le_iff : ∀ a1 a2, leB (toFun a1) (toFun a2) ↔ leA a1 a2

structure OrderAntiIso.{u, v} (α : Type u) (β : Type v)
    (leA : α → α → Prop) (leB : β → β → Prop) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_le_iff : ∀ a1 a2, leB (toFun a1) (toFun a2) ↔ leA a2 a1

/-! ## 6. The Ring R = Z[x, y] and Multiplicative Subset S = {x^n} -/

def ZPow2 : Type := Nat → Nat → Int

def zpowZero : ZPow2 := fun _ _ => 0

def zpowOne : ZPow2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

def zpowAdd (f g : ZPow2) : ZPow2 := fun i j => f i j + g i j

def zpowNeg (f : ZPow2) : ZPow2 := fun i j => -f i j

def zpowMul (f g : ZPow2) : ZPow2 :=
  fun i j => finSum i (fun a => finSum j (fun b => f a b * g (i - a) (j - b)))

theorem zpowMul_comm (f g : ZPow2) : zpowMul f g = zpowMul g f := by
  funext i j
  unfold zpowMul
  rw [← finSum_rev i]
  apply finSum_congr; intro a ha
  rw [← finSum_rev j]
  apply finSum_congr; intro b hb
  have ha' : i - (i - a) = a := by omega
  have hb' : j - (j - b) = b := by omega
  rw [ha', hb', Int.mul_comm]

theorem zpowMul_one_left (f : ZPow2) : zpowMul zpowOne f = f := by
  funext i j
  unfold zpowMul zpowOne
  have h1 : finSum i (fun a => finSum j (fun b =>
      (if a = 0 ∧ b = 0 then (1 : Int) else 0) * f (i - a) (j - b))) =
      finSum i (fun a => if a = 0 then f i j else 0) := by
    apply finSum_congr; intro a _
    by_cases ha : a = 0
    · subst ha
      simp only [Nat.sub_zero, true_and, ite_true]
      cases j with
      | zero => simp only [finSum, ite_true, Int.one_mul, Nat.sub_zero]
      | succ j' =>
        rw [finSum_succ_start]
        simp only [ite_true, Int.one_mul, Nat.sub_zero]
        have hz : finSum j' (fun k => (if k + 1 = 0 then (1 : Int) else 0) * f i (j' + 1 - (k + 1))) = 0 :=
          Eq.trans (finSum_congr (fun k _ => by simp only [Nat.succ_ne_zero, ite_false, Int.zero_mul]))
                   (finSum_zero j')
        rw [hz, Int.add_zero]
    · simp only [ha, false_and, ite_false, Int.zero_mul, finSum_zero]
  rw [h1]
  cases i with
  | zero => simp only [finSum, ite_true]
  | succ i' =>
    rw [finSum_succ_start]
    simp only [ite_true]
    have hz : finSum i' (fun k => if k + 1 = 0 then f (i' + 1) j else 0) = 0 :=
      Eq.trans (finSum_congr (fun k _ => by simp only [Nat.succ_ne_zero, ite_false]))
               (finSum_zero i')
    rw [hz, Int.add_zero]

theorem zpowMul_left_distrib (f g h : ZPow2) :
    zpowMul f (zpowAdd g h) = zpowAdd (zpowMul f g) (zpowMul f h) := by
  funext i j
  unfold zpowMul zpowAdd
  rw [← finSum_add]
  apply finSum_congr; intro a _
  rw [← finSum_add]
  apply finSum_congr; intro b _
  exact Int.mul_add _ _ _

theorem zpowMul_assoc (f g h : ZPow2) :
    zpowMul (zpowMul f g) h = zpowMul f (zpowMul g h) := by
  funext i j
  unfold zpowMul
  have hL : finSum i (fun a => finSum j (fun b =>
      finSum a (fun a1 => finSum b (fun b1 => f a1 b1 * g (a - a1) (b - b1))) * h (i - a) (j - b))) =
      finSum i (fun a => finSum a (fun a1 =>
        finSum j (fun b => finSum b (fun b1 =>
          f a1 b1 * g (a - a1) (b - b1) * h (i - a) (j - b))))) := by
    apply finSum_congr; intro a _
    have hstep1 : finSum j (fun b =>
        finSum a (fun a1 => finSum b (fun b1 => f a1 b1 * g (a - a1) (b - b1))) * h (i - a) (j - b)) =
        finSum j (fun b => finSum a (fun a1 =>
          finSum b (fun b1 => f a1 b1 * g (a - a1) (b - b1) * h (i - a) (j - b)))) := by
      apply finSum_congr; intro b _
      rw [← finSum_mul_right]
      apply finSum_congr; intro a1 _
      rw [← finSum_mul_right]
    rw [hstep1, finSum_swap j a]
  rw [hL]
  rw [finSum_tri i (fun a1 a2 a3 =>
    finSum j (fun b => finSum b (fun b1 => f a1 b1 * g a2 (b - b1) * h a3 (j - b))))]
  apply finSum_congr; intro a1 _
  have hinner : finSum (i - a1) (fun a2 =>
      finSum j (fun b => finSum b (fun b1 => f a1 b1 * g a2 (b - b1) * h (i - a1 - a2) (j - b)))) =
      finSum (i - a1) (fun a2 =>
        finSum j (fun b1 => finSum (j - b1) (fun b2 =>
          f a1 b1 * (g a2 b2 * h (i - a1 - a2) (j - b1 - b2))))) := by
    apply finSum_congr; intro a2 _
    rw [finSum_tri j (fun b1 b2 b3 => f a1 b1 * g a2 b2 * h (i - a1 - a2) b3)]
    apply finSum_congr; intro b1 _
    apply finSum_congr; intro b2 _
    exact Int.mul_assoc _ _ _
  rw [hinner, finSum_swap (i - a1) j]
  apply finSum_congr; intro b1 _
  rw [← finSum_mul_left]
  apply finSum_congr; intro a2 _
  rw [← finSum_mul_left]

/-- Bivariate polynomials `Z[x, y]` represented as finitely-supported bivariate series. -/
def IsPoly (f : ZPow2) : Prop :=
  ∃ d : Nat, ∀ i j : Nat, d < i + j → f i j = 0

def ZPoly2Carrier : Type := { f : ZPow2 // IsPoly f }

theorem zpowZero_isPoly : IsPoly zpowZero := ⟨0, fun _ _ _ => rfl⟩

theorem zpowOne_isPoly : IsPoly zpowOne := ⟨0, fun i j h => by
  unfold zpowOne
  have hne : ¬ (i = 0 ∧ j = 0) := by omega
  simp only [hne, ite_false]⟩

theorem zpowAdd_isPoly {f g : ZPow2} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (zpowAdd f g) := by
  rcases hf with ⟨df, hdf⟩
  rcases hg with ⟨dg, hdg⟩
  refine ⟨df + dg, fun i j h => ?_⟩
  unfold zpowAdd
  rw [hdf i j (by omega), hdg i j (by omega), Int.add_zero]

theorem zpowNeg_isPoly {f : ZPow2} (hf : IsPoly f) : IsPoly (zpowNeg f) := by
  rcases hf with ⟨df, hdf⟩
  refine ⟨df, fun i j h => ?_⟩
  unfold zpowNeg
  rw [hdf i j h]
  rfl

theorem zpowMul_isPoly {f g : ZPow2} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (zpowMul f g) := by
  rcases hf with ⟨df, hdf⟩
  rcases hg with ⟨dg, hdg⟩
  refine ⟨df + dg, fun i j h => ?_⟩
  unfold zpowMul
  rw [← finSum_zero i]
  apply finSum_congr; intro a ha
  rw [← finSum_zero j]
  apply finSum_congr; intro b hb
  by_cases h1 : df < a + b
  · rw [hdf a b h1, Int.zero_mul]
  · have h2 : dg < (i - a) + (j - b) := by omega
    rw [hdg (i - a) (j - b) h2, Int.mul_zero]

def ZPoly2 : CommRingData where
  Carrier := ZPoly2Carrier
  zero := ⟨zpowZero, zpowZero_isPoly⟩
  one := ⟨zpowOne, zpowOne_isPoly⟩
  add := fun f g => ⟨zpowAdd f.1 g.1, zpowAdd_isPoly f.2 g.2⟩
  neg := fun f => ⟨zpowNeg f.1, zpowNeg_isPoly f.2⟩
  mul := fun f g => ⟨zpowMul f.1 g.1, zpowMul_isPoly f.2 g.2⟩
  add_assoc := fun f g h => Subtype.ext (funext fun i => funext fun j => Int.add_assoc (f.1 i j) (g.1 i j) (h.1 i j))
  add_comm := fun f g => Subtype.ext (funext fun i => funext fun j => Int.add_comm (f.1 i j) (g.1 i j))
  zero_add := fun f => Subtype.ext (funext fun i => funext fun j => Int.zero_add (f.1 i j))
  add_neg := fun f => Subtype.ext (funext fun i => funext fun j => Int.add_right_neg (f.1 i j))
  mul_assoc := fun f g h => Subtype.ext (zpowMul_assoc f.1 g.1 h.1)
  mul_comm := fun f g => Subtype.ext (zpowMul_comm f.1 g.1)
  one_mul := fun f => Subtype.ext (zpowMul_one_left f.1)
  left_distrib := fun f g h => Subtype.ext (zpowMul_left_distrib f.1 g.1 h.1)

/-- The indeterminate `x ∈ Z[x, y]`. -/
def xPoly : ZPoly2.Carrier :=
  ⟨fun i j => if i = 1 ∧ j = 0 then 1 else 0, ⟨1, fun i j h => by
    have hne : ¬ (i = 1 ∧ j = 0) := by omega
    simp only [hne, ite_false]⟩⟩

/-- The indeterminate `y ∈ Z[x, y]`. -/
def yPoly : ZPoly2.Carrier :=
  ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0, ⟨1, fun i j h => by
    have hne : ¬ (i = 0 ∧ j = 1) := by omega
    simp only [hne, ite_false]⟩⟩

/-- Powers `x^n ∈ Z[x, y]`. -/
def xPow : Nat → ZPoly2.Carrier
  | 0 => ZPoly2.one
  | n + 1 => ZPoly2.mul xPoly (xPow n)

theorem xPow_add (m n : Nat) : ZPoly2.mul (xPow m) (xPow n) = xPow (m + n) := by
  induction m with
  | zero =>
    simp only [xPow, Nat.zero_add, ZPoly2.one_mul]
  | succ m ih =>
    have h1 : m + 1 + n = (m + n) + 1 := by omega
    rw [h1]
    simp only [xPow]
    rw [ZPoly2.mul_assoc, ih]

/-- The multiplicative subset `S = {1, x, x^2, ...} ⊆ Z[x, y]`. -/
def S_x : MultSubset ZPoly2 where
  mem := fun r => ∃ n : Nat, r = xPow n
  one_mem := ⟨0, rfl⟩
  mul_mem := fun {a b} ha hb => by
    rcases ha with ⟨m, rfl⟩
    rcases hb with ⟨n, rfl⟩
    exact ⟨m + n, xPow_add m n⟩

theorem mul_xPoly_coeff (f : ZPoly2.Carrier) (i j : Nat) :
    (ZPoly2.mul xPoly f).1 (i + 1) j = f.1 i j := by
  change zpowMul xPoly.1 f.1 (i + 1) j = f.1 i j
  unfold zpowMul xPoly
  dsimp only
  have h1 : finSum (i + 1) (fun a => finSum j (fun b =>
      (if a = 1 ∧ b = 0 then (1 : Int) else 0) * f.1 (i + 1 - a) (j - b))) =
      finSum (i + 1) (fun a => if a = 1 then f.1 i j else 0) := by
    apply finSum_congr; intro a _
    by_cases ha : a = 1
    · subst ha
      simp only [true_and, ite_true]
      have hsub : i + 1 - 1 = i := by omega
      rw [hsub]
      cases j with
      | zero => simp only [finSum, ite_true, Int.one_mul, Nat.sub_zero]
      | succ j' =>
        rw [finSum_succ_start]
        simp only [ite_true, Int.one_mul, Nat.sub_zero]
        have hz : finSum j' (fun k => (if k + 1 = 0 then (1 : Int) else 0) * f.1 i (j' + 1 - (k + 1))) = 0 :=
          Eq.trans (finSum_congr (fun k _ => by simp only [Nat.succ_ne_zero, ite_false, Int.zero_mul]))
                   (finSum_zero j')
        rw [hz, Int.add_zero]
    · simp only [ha, false_and, ite_false, Int.zero_mul, finSum_zero]
  rw [h1]
  rw [finSum_succ_start]
  simp only [show (0 : Nat) ≠ 1 by decide, ite_false, Int.zero_add]
  cases i with
  | zero => simp only [finSum, ite_true]
  | succ i' =>
    rw [finSum_succ_start]
    simp only [ite_true]
    have hz : finSum i' (fun k => if k + 1 + 1 = 1 then f.1 (i' + 1) j else 0) = 0 :=
      Eq.trans (finSum_congr (fun k _ => by
        have hne : k + 1 + 1 ≠ 1 := by omega
        simp only [hne, ite_false]))
        (finSum_zero i')
    rw [hz, Int.add_zero]

theorem xPoly_nonZeroDivisor : ZPoly2.IsNonZeroDivisor xPoly := by
  intro f hf
  apply Subtype.ext
  funext i j
  have h := congrFun (congrFun (congrArg Subtype.val hf) (i + 1)) j
  rw [mul_xPoly_coeff] at h
  exact h

/-- Every element of `S_x` is a non-zero-divisor in `Z[x, y]` (in particular `0 ∉ S_x`). -/
theorem S_x_nonZeroDivisors : ∀ s, S_x.mem s → ZPoly2.IsNonZeroDivisor s := by
  intro s hs
  rcases hs with ⟨n, rfl⟩
  induction n with
  | zero =>
    intro r hr
    rw [xPow, ZPoly2.one_mul] at hr
    exact hr
  | succ n ih =>
    intro r hr
    rw [xPow, ZPoly2.mul_assoc] at hr
    exact ih r (xPoly_nonZeroDivisor _ hr)

theorem zero_not_mem_S_x : ¬ S_x.mem ZPoly2.zero := by
  intro h
  have h1 := S_x_nonZeroDivisors ZPoly2.zero h ZPoly2.one (ZPoly2.zero_mul ZPoly2.one)
  have h2 := congrFun (congrFun (congrArg Subtype.val h1) 0) 0
  change (1 : Int) = 0 at h2
  omega

/-! ## 7. Low-Degree Multiplication Formulas in Z[x, y] -/

theorem zpowMul_00 (f g : ZPow2) :
    zpowMul f g 0 0 = f 0 0 * g 0 0 := rfl

theorem zpowMul_10 (f g : ZPow2) :
    zpowMul f g 1 0 = f 0 0 * g 1 0 + f 1 0 * g 0 0 := rfl

theorem zpowMul_01 (f g : ZPow2) :
    zpowMul f g 0 1 = f 0 0 * g 0 1 + f 0 1 * g 0 0 := rfl

/-! ## 8. The Counterexample Modules M₀, B₀, C₀, Q₀ and Short Exact Sequence -/

/-- `M₀ = Z[x, y] / (x^2, xy, y^2) ≅ Z^3`, representing `a + bx + cy`. -/
def M0 : ModData ZPoly2 where
  Carrier := Int × Int × Int
  zero := (0, 0, 0)
  add := fun u v => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  neg := fun u => (-u.1, -u.2.1, -u.2.2)
  smul := fun f u =>
    (f.1 0 0 * u.1,
     f.1 0 0 * u.2.1 + f.1 1 0 * u.1,
     f.1 0 0 * u.2.2 + f.1 0 1 * u.1)
  add_assoc := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ ⟨a3, b3, c3⟩ => by
    simp only [Int.add_assoc]
  add_comm := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
    simp only [Int.add_comm]
  zero_add := fun ⟨a, b, c⟩ => by
    simp only [Int.zero_add]
  add_neg := fun ⟨a, b, c⟩ => by
    simp only [Int.add_right_neg]
  smul_add := fun f ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
    change (f.1 0 0 * (a1 + a2),
            f.1 0 0 * (b1 + b2) + f.1 1 0 * (a1 + a2),
            f.1 0 0 * (c1 + c2) + f.1 0 1 * (a1 + a2)) =
           (f.1 0 0 * a1 + f.1 0 0 * a2,
            (f.1 0 0 * b1 + f.1 1 0 * a1) + (f.1 0 0 * b2 + f.1 1 0 * a2),
            (f.1 0 0 * c1 + f.1 0 1 * a1) + (f.1 0 0 * c2 + f.1 0 1 * a2))
    refine Prod.ext (Int.mul_add _ _ _) (Prod.ext ?_ ?_) <;> dsimp only
    · rw [Int.mul_add, Int.mul_add]; omega
    · rw [Int.mul_add, Int.mul_add]; omega
  add_smul := fun f g ⟨a, b, c⟩ => by
    change ((f.1 0 0 + g.1 0 0) * a,
            (f.1 0 0 + g.1 0 0) * b + (f.1 1 0 + g.1 1 0) * a,
            (f.1 0 0 + g.1 0 0) * c + (f.1 0 1 + g.1 0 1) * a) =
           (f.1 0 0 * a + g.1 0 0 * a,
            (f.1 0 0 * b + f.1 1 0 * a) + (g.1 0 0 * b + g.1 1 0 * a),
            (f.1 0 0 * c + f.1 0 1 * a) + (g.1 0 0 * c + g.1 0 1 * a))
    refine Prod.ext (Int.add_mul _ _ _) (Prod.ext ?_ ?_) <;> dsimp only
    · rw [Int.add_mul, Int.add_mul]; omega
    · rw [Int.add_mul, Int.add_mul]; omega
  mul_smul := fun f g ⟨a, b, c⟩ => by
    change (zpowMul f.1 g.1 0 0 * a,
            zpowMul f.1 g.1 0 0 * b + zpowMul f.1 g.1 1 0 * a,
            zpowMul f.1 g.1 0 0 * c + zpowMul f.1 g.1 0 1 * a) =
           (f.1 0 0 * (g.1 0 0 * a),
            f.1 0 0 * (g.1 0 0 * b + g.1 1 0 * a) + f.1 1 0 * (g.1 0 0 * a),
            f.1 0 0 * (g.1 0 0 * c + g.1 0 1 * a) + f.1 0 1 * (g.1 0 0 * a))
    rw [zpowMul_00, zpowMul_10, zpowMul_01]
    refine Prod.ext (Int.mul_assoc _ _ _) (Prod.ext ?_ ?_) <;> dsimp only
    · rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      omega
    · rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
      omega
  one_smul := fun ⟨a, b, c⟩ => by
    change (1 * a, 1 * b + 0 * a, 1 * c + 0 * a) = (a, b, c)
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero]

/-- `B₀ = Z[x, y] / (x, y^2) ≅ Z^2`, representing `a + cy`. -/
def B0 : ModData ZPoly2 where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  smul := fun f u => (f.1 0 0 * u.1, f.1 0 0 * u.2 + f.1 0 1 * u.1)
  add_assoc := fun ⟨a1, c1⟩ ⟨a2, c2⟩ ⟨a3, c3⟩ => by simp only [Int.add_assoc]
  add_comm := fun ⟨a1, c1⟩ ⟨a2, c2⟩ => by simp only [Int.add_comm]
  zero_add := fun ⟨a, c⟩ => by simp only [Int.zero_add]
  add_neg := fun ⟨a, c⟩ => by simp only [Int.add_right_neg]
  smul_add := fun f ⟨a1, c1⟩ ⟨a2, c2⟩ => by
    change (f.1 0 0 * (a1 + a2), f.1 0 0 * (c1 + c2) + f.1 0 1 * (a1 + a2)) =
           (f.1 0 0 * a1 + f.1 0 0 * a2,
            (f.1 0 0 * c1 + f.1 0 1 * a1) + (f.1 0 0 * c2 + f.1 0 1 * a2))
    refine Prod.ext (Int.mul_add _ _ _) ?_
    dsimp only; rw [Int.mul_add, Int.mul_add]; omega
  add_smul := fun f g ⟨a, c⟩ => by
    change ((f.1 0 0 + g.1 0 0) * a, (f.1 0 0 + g.1 0 0) * c + (f.1 0 1 + g.1 0 1) * a) =
           (f.1 0 0 * a + g.1 0 0 * a,
            (f.1 0 0 * c + f.1 0 1 * a) + (g.1 0 0 * c + g.1 0 1 * a))
    refine Prod.ext (Int.add_mul _ _ _) ?_
    dsimp only; rw [Int.add_mul, Int.add_mul]; omega
  mul_smul := fun f g ⟨a, c⟩ => by
    change (zpowMul f.1 g.1 0 0 * a, zpowMul f.1 g.1 0 0 * c + zpowMul f.1 g.1 0 1 * a) =
           (f.1 0 0 * (g.1 0 0 * a),
            f.1 0 0 * (g.1 0 0 * c + g.1 0 1 * a) + f.1 0 1 * (g.1 0 0 * a))
    rw [zpowMul_00, zpowMul_01]
    refine Prod.ext (Int.mul_assoc _ _ _) ?_
    dsimp only
    rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  one_smul := fun ⟨a, c⟩ => by
    change (1 * a, 1 * c + 0 * a) = (a, c)
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero]

/-- `C₀ = Z[x, y] / (y, x^2) ≅ Z^2`, representing `a + bx`. -/
def C0 : ModData ZPoly2 where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun u v => (u.1 + v.1, u.2 + v.2)
  neg := fun u => (-u.1, -u.2)
  smul := fun f u => (f.1 0 0 * u.1, f.1 0 0 * u.2 + f.1 1 0 * u.1)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by simp only [Int.add_assoc]
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by simp only [Int.add_comm]
  zero_add := fun ⟨a, b⟩ => by simp only [Int.zero_add]
  add_neg := fun ⟨a, b⟩ => by simp only [Int.add_right_neg]
  smul_add := fun f ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    change (f.1 0 0 * (a1 + a2), f.1 0 0 * (b1 + b2) + f.1 1 0 * (a1 + a2)) =
           (f.1 0 0 * a1 + f.1 0 0 * a2,
            (f.1 0 0 * b1 + f.1 1 0 * a1) + (f.1 0 0 * b2 + f.1 1 0 * a2))
    refine Prod.ext (Int.mul_add _ _ _) ?_
    dsimp only; rw [Int.mul_add, Int.mul_add]; omega
  add_smul := fun f g ⟨a, b⟩ => by
    change ((f.1 0 0 + g.1 0 0) * a, (f.1 0 0 + g.1 0 0) * b + (f.1 1 0 + g.1 1 0) * a) =
           (f.1 0 0 * a + g.1 0 0 * a,
            (f.1 0 0 * b + f.1 1 0 * a) + (g.1 0 0 * b + g.1 1 0 * a))
    refine Prod.ext (Int.add_mul _ _ _) ?_
    dsimp only; rw [Int.add_mul, Int.add_mul]; omega
  mul_smul := fun f g ⟨a, b⟩ => by
    change (zpowMul f.1 g.1 0 0 * a, zpowMul f.1 g.1 0 0 * b + zpowMul f.1 g.1 1 0 * a) =
           (f.1 0 0 * (g.1 0 0 * a),
            f.1 0 0 * (g.1 0 0 * b + g.1 1 0 * a) + f.1 1 0 * (g.1 0 0 * a))
    rw [zpowMul_00, zpowMul_10]
    refine Prod.ext (Int.mul_assoc _ _ _) ?_
    dsimp only
    rw [Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  one_smul := fun ⟨a, b⟩ => by
    change (1 * a, 1 * b + 0 * a) = (a, b)
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero]

/-- `Q₀ = Z[x, y] / (x, y) ≅ Z`. -/
def Q0 : ModData ZPoly2 where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  smul := fun f a => f.1 0 0 * a
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  smul_add := fun f a b => Int.mul_add _ _ _
  add_smul := fun f g a => Int.add_mul _ _ _
  mul_smul := fun f g a => by
    change zpowMul f.1 g.1 0 0 * a = f.1 0 0 * (g.1 0 0 * a)
    rw [zpowMul_00, Int.mul_assoc]
  one_smul := fun a => Int.one_mul a

/-- Direct product `B₀ × C₀` realized via `DirectProd ZPoly2 Bool`. -/
def B0xC0 : ModData ZPoly2 :=
  DirectProd ZPoly2 Bool (fun b => if b then B0 else C0)

/-- The canonical embedding `ι : M₀ ↪ B₀ × C₀`. -/
def iotaMap : LinMap M0 B0xC0 where
  toFun := fun u b =>
    match b with
    | true => (u.1, u.2.2)
    | false => (u.1, u.2.1)
  map_add := fun ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ => by
    funext b; cases b <;> rfl
  map_smul := fun f ⟨a, b, c⟩ => by
    funext idx; cases idx <;> rfl

/-- The canonical projection `π : B₀ × C₀ ↠ Q₀`, sending `(u_B, u_C) ↦ u_B.1 - u_C.1`. -/
def piMap : LinMap B0xC0 Q0 where
  toFun := fun v => (v true).1 - (v false).1
  map_add := fun v w => by
    change ((v true).1 + (w true).1) - ((v false).1 + (w false).1) =
           ((v true).1 - (v false).1) + ((w true).1 - (w false).1)
    omega
  map_smul := fun f v => by
    change f.1 0 0 * (v true).1 - f.1 0 0 * (v false).1 =
           f.1 0 0 * ((v true).1 - (v false).1)
    rw [Int.mul_sub]

theorem iota_pi_shortExact : IsShortExact iotaMap piMap := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    have ht := congrFun h true
    have hf := congrFun h false
    dsimp only [iotaMap] at ht hf
    have ha : a1 = a2 := congrArg Prod.fst ht
    have hc : c1 = c2 := congrArg Prod.snd ht
    have hb : b1 = b2 := congrArg Prod.snd hf
    subst ha; subst hb; subst hc; rfl
  · intro v
    constructor
    · intro hv
      change (v true).1 - (v false).1 = 0 at hv
      have ha : (v true).1 = (v false).1 := by omega
      refine ⟨((v true).1, (v false).2, (v true).2), ?_⟩
      funext idx
      cases idx with
      | true => exact Prod.ext rfl rfl
      | false => exact Prod.ext ha rfl
    · intro ⟨⟨a, b, c⟩, hv⟩
      subst hv
      change a - a = 0
      omega
  · intro q
    let qI : Int := q
    refine ⟨fun idx => match idx with | true => (qI, 0) | false => (0, 0), ?_⟩
    change qI - 0 = qI
    omega

theorem xPow2_coeffs :
    (xPow 2).1 0 0 = 0 ∧ (xPow 2).1 1 0 = 0 ∧ (xPow 2).1 0 1 = 0 := by
  refine ⟨rfl, rfl, rfl⟩

theorem xPow2_ann_M0 (u : M0.Carrier) : M0.smul (xPow 2) u = M0.zero := by
  rcases u with ⟨a, b, c⟩
  rcases xPow2_coeffs with ⟨h00, h10, h01⟩
  change ((xPow 2).1 0 0 * a,
          (xPow 2).1 0 0 * b + (xPow 2).1 1 0 * a,
          (xPow 2).1 0 0 * c + (xPow 2).1 0 1 * a) = (0, 0, 0)
  rw [h00, h10, h01]
  simp only [Int.zero_mul, Int.add_zero]

theorem xPow2_ann_B0xC0 (v : B0xC0.Carrier) : B0xC0.smul (xPow 2) v = B0xC0.zero := by
  rcases xPow2_coeffs with ⟨h00, h10, h01⟩
  funext idx
  cases idx with
  | true =>
    change ((xPow 2).1 0 0 * (v true).1,
            (xPow 2).1 0 0 * (v true).2 + (xPow 2).1 0 1 * (v true).1) = (0, 0)
    rw [h00, h01]
    simp only [Int.zero_mul, Int.add_zero]
  | false =>
    change ((xPow 2).1 0 0 * (v false).1,
            (xPow 2).1 0 0 * (v false).2 + (xPow 2).1 1 0 * (v false).1) = (0, 0)
    rw [h00, h10]
    simp only [Int.zero_mul, Int.add_zero]

theorem xPow2_ann_Q0 (q : Q0.Carrier) : Q0.smul (xPow 2) q = Q0.zero := by
  rcases xPow2_coeffs with ⟨h00, _, _⟩
  let qI : Int := q
  change (xPow 2).1 0 0 * qI = 0
  rw [h00, Int.zero_mul]

/-- `ι : M₀ ↪ B₀ × C₀` is a `u-S-pure` monomorphism (with uniform witness `s = x^2 ∈ S_x`). -/
theorem iota_isUSPure : IsUSPureMono S_x iotaMap := by
  refine ⟨Q0, piMap, iota_pi_shortExact, xPow 2, ⟨2, rfl⟩, fun N => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a _
    exact tensor_smul_eq_zero_of_ann N M0 (xPow 2) xPow2_ann_M0 a
  · intro a
    dsimp only [TensorProd] at a ⊢
    induction a using Quot.ind with | _ e =>
    change Quot.mk (TensorRel ZPoly2 N Q0) (tensorMapExpr N piMap (tensorMapExpr N iotaMap e)) = tZero
    induction e with
    | zero => rfl
    | tmul n m =>
      have hcomp : piMap.toFun (iotaMap.toFun m) = Q0.zero :=
        (iota_pi_shortExact.2.1 (iotaMap.toFun m)).2 ⟨m, rfl⟩
      change Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n (piMap.toFun (iotaMap.toFun m))) = tZero
      rw [hcomp]
      have h1 : tAdd (Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n Q0.zero))
                     (Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n Q0.zero)) =
                tAdd (Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n Q0.zero)) tZero := by
        have h2 : Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n (Q0.add Q0.zero Q0.zero)) =
                  tAdd (Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n Q0.zero))
                       (Quot.mk (TensorRel ZPoly2 N Q0) (TensorExpr.tmul n Q0.zero)) :=
          Quot.sound (TensorRel.tmul_add_right n Q0.zero Q0.zero)
        rw [← h2, Q0.zero_add, tAdd_comm, tZero_add]
      exact tAdd_left_cancel h1
    | add x y ihx ihy =>
      change tAdd (Quot.mk (TensorRel ZPoly2 N Q0) (tensorMapExpr N piMap (tensorMapExpr N iotaMap x)))
                  (Quot.mk (TensorRel ZPoly2 N Q0) (tensorMapExpr N piMap (tensorMapExpr N iotaMap y))) = tZero
      rw [ihx, ihy, tZero_add]
    | neg x ihx =>
      change tNeg (Quot.mk (TensorRel ZPoly2 N Q0) (tensorMapExpr N piMap (tensorMapExpr N iotaMap x))) = tZero
      rw [ihx]
      have h := tAdd_neg (tZero : TensorCarrier ZPoly2 N Q0)
      rw [tZero_add] at h
      exact h
  · intro b _
    refine ⟨(TensorProd ZPoly2 N M0).zero, ?_⟩
    rw [(tensorMap N iotaMap).map_zero]
    exact (tensor_smul_eq_zero_of_ann N B0xC0 (xPow 2) xPow2_ann_B0xC0 b).symm
  · intro c
    refine ⟨(TensorProd ZPoly2 N B0xC0).zero, ?_⟩
    rw [(tensorMap N piMap).map_zero]
    exact (tensor_smul_eq_zero_of_ann N Q0 (xPow 2) xPow2_ann_Q0 c).symm

/--
  Sanity check: `ι : M₀ ↪ B₀ × C₀` is NOT Cohn-pure in the equational sense (P3):
  the system `x • u = ι(0, 1, 0)` and `y • u = 0` has a solution in `B₀ × C₀`
  (namely `u = ((0, 0), (1, 0))`), yet no solution in `M₀`.
  This confirms the failure of distributivity is specifically caused by `u-S-purity`.
-/
theorem iota_not_equationally_pure :
    (∃ u : B0xC0.Carrier,
      B0xC0.smul xPoly u = iotaMap.toFun (0, 1, 0) ∧ B0xC0.smul yPoly u = B0xC0.zero) ∧
    (¬ ∃ m : M0.Carrier,
      M0.smul xPoly m = (0, 1, 0) ∧ M0.smul yPoly m = M0.zero) := by
  constructor
  · refine ⟨fun idx => match idx with | true => (0, 0) | false => (1, 0), ?_, ?_⟩
    · funext idx; cases idx <;> rfl
    · funext idx; cases idx <;> rfl
  · rintro ⟨⟨a, b, c⟩, hx, hy⟩
    change ((0 : Int) * a, (0 : Int) * b + (1 : Int) * a, (0 : Int) * c + (0 : Int) * a) = (0, 1, 0) at hx
    change ((0 : Int) * a, (0 : Int) * b + (0 : Int) * a, (0 : Int) * c + (1 : Int) * a) = (0, 0, 0) at hy
    have ha1 : a = 1 := by
      have h := congrArg (fun p => p.2.1) hx
      dsimp only at h
      omega
    have ha0 : a = 0 := by
      have h := congrArg (fun p => p.2.2) hy
      dsimp only at h
      omega
    omega

/-! ## 9. The Three u-S-Definable Classes A, B, C and Non-Distributivity -/

def PredA (M : ModData ZPoly2) : Prop :=
  ∀ m : M.Carrier, M.smul xPoly m = M.zero ↔ M.smul yPoly m = M.zero

def PredB (M : ModData ZPoly2) : Prop :=
  ∀ m : M.Carrier, M.smul xPoly m = M.zero

def PredC (M : ModData ZPoly2) : Prop :=
  ∀ m : M.Carrier, M.smul yPoly m = M.zero

def PredK (M : ModData ZPoly2) : Prop :=
  ∀ m : M.Carrier, M.smul xPoly m = M.zero ∧ M.smul yPoly m = M.zero

theorem PredA_isUSDefinable : IsUSDefinable ZPoly2 S_x PredA where
  closed_iso := fun {M N} e hM n => by
    have hinv : ∀ r, N.smul r n = N.zero ↔ M.smul r (e.invFun.toFun n) = M.zero := by
      intro r
      constructor
      · intro h
        rw [← e.invFun.map_smul, h, e.invFun.map_zero]
      · intro h
        have h1 := congrArg e.toFun.toFun h
        rw [e.toFun.map_smul, e.right_inv, e.toFun.map_zero] at h1
        exact h1
    rw [hinv xPoly, hinv yPoly]
    exact hM (e.invFun.toFun n)
  closed_prod := fun I F hF x => by
    constructor
    · intro hx
      funext i
      have hi : (F i).smul xPoly (x i) = (F i).zero := congrFun hx i
      exact (hF i (x i)).1 hi
    · intro hy
      funext i
      have hi : (F i).smul yPoly (x i) = (F i).zero := congrFun hy i
      exact (hF i (x i)).2 hi
  closed_dlim := fun D Sys hSys a => by
    dsimp only [DirectLimit] at a ⊢
    induction a using Quot.ind with | _ p =>
    rcases p with ⟨i, m⟩
    change Quot.mk (DLimRel Sys) ⟨i, (Sys.obj i).smul xPoly m⟩ = dlimZero ZPoly2 D Sys ↔
           Quot.mk (DLimRel Sys) ⟨i, (Sys.obj i).smul yPoly m⟩ = dlimZero ZPoly2 D Sys
    rw [dlim_mk_eq_zero_iff, dlim_mk_eq_zero_iff]
    constructor
    · intro ⟨k, hi, hk⟩
      rw [(Sys.map hi).map_smul] at hk
      have hy := (hSys k ((Sys.map hi).toFun m)).1 hk
      rw [← (Sys.map hi).map_smul] at hy
      exact ⟨k, hi, hy⟩
    · intro ⟨k, hi, hk⟩
      rw [(Sys.map hi).map_smul] at hk
      have hx := (hSys k ((Sys.map hi).toFun m)).2 hk
      rw [← (Sys.map hi).map_smul] at hx
      exact ⟨k, hi, hx⟩
  closed_uspure := fun {A B} f hf hB a => by
    rcases hf with ⟨_, _, ⟨hinj, _, _⟩, _⟩
    have hmap : ∀ r, A.smul r a = A.zero ↔ B.smul r (f.toFun a) = B.zero := by
      intro r
      constructor
      · intro h; rw [← f.map_smul, h, f.map_zero]
      · intro h
        apply hinj
        rw [f.map_smul, f.map_zero, h]
    rw [hmap xPoly, hmap yPoly]
    exact hB (f.toFun a)

theorem PredB_isUSDefinable : IsUSDefinable ZPoly2 S_x PredB where
  closed_iso := fun {M N} e hM n => by
    have h1 := congrArg e.toFun.toFun (hM (e.invFun.toFun n))
    rw [e.toFun.map_smul, e.right_inv, e.toFun.map_zero] at h1
    exact h1
  closed_prod := fun I F hF x => funext fun i => hF i (x i)
  closed_dlim := fun D Sys hSys a => by
    dsimp only [DirectLimit] at a ⊢
    induction a using Quot.ind with | _ p =>
    rcases p with ⟨i, m⟩
    change Quot.mk (DLimRel Sys) ⟨i, (Sys.obj i).smul xPoly m⟩ = dlimZero ZPoly2 D Sys
    rw [dlim_mk_eq_zero_iff]
    exact ⟨i, D.refl i, by rw [hSys i m, (Sys.map (D.refl i)).map_zero]⟩
  closed_uspure := fun {A B} f hf hB a => by
    rcases hf with ⟨_, _, ⟨hinj, _, _⟩, _⟩
    apply hinj
    rw [f.map_smul, f.map_zero]
    exact hB (f.toFun a)

theorem PredC_isUSDefinable : IsUSDefinable ZPoly2 S_x PredC where
  closed_iso := fun {M N} e hM n => by
    have h1 := congrArg e.toFun.toFun (hM (e.invFun.toFun n))
    rw [e.toFun.map_smul, e.right_inv, e.toFun.map_zero] at h1
    exact h1
  closed_prod := fun I F hF x => funext fun i => hF i (x i)
  closed_dlim := fun D Sys hSys a => by
    dsimp only [DirectLimit] at a ⊢
    induction a using Quot.ind with | _ p =>
    rcases p with ⟨i, m⟩
    change Quot.mk (DLimRel Sys) ⟨i, (Sys.obj i).smul yPoly m⟩ = dlimZero ZPoly2 D Sys
    rw [dlim_mk_eq_zero_iff]
    exact ⟨i, D.refl i, by rw [hSys i m, (Sys.map (D.refl i)).map_zero]⟩
  closed_uspure := fun {A B} f hf hB a => by
    rcases hf with ⟨_, _, ⟨hinj, _, _⟩, _⟩
    apply hinj
    rw [f.map_smul, f.map_zero]
    exact hB (f.toFun a)

theorem PredK_isUSDefinable : IsUSDefinable ZPoly2 S_x PredK where
  closed_iso := fun e hM n =>
    ⟨PredB_isUSDefinable.closed_iso e (fun m => (hM m).1) n,
     PredC_isUSDefinable.closed_iso e (fun m => (hM m).2) n⟩
  closed_prod := fun I F hF x =>
    ⟨PredB_isUSDefinable.closed_prod I F (fun i m => (hF i m).1) x,
     PredC_isUSDefinable.closed_prod I F (fun i m => (hF i m).2) x⟩
  closed_dlim := fun D Sys hSys a =>
    ⟨PredB_isUSDefinable.closed_dlim D Sys (fun i m => (hSys i m).1) a,
     PredC_isUSDefinable.closed_dlim D Sys (fun i m => (hSys i m).2) a⟩
  closed_uspure := fun f hf hB a =>
    ⟨PredB_isUSDefinable.closed_uspure f hf (fun m => (hB m).1) a,
     PredC_isUSDefinable.closed_uspure f hf (fun m => (hB m).2) a⟩

def ClassA : USDefClass ZPoly2 S_x := ⟨PredA, PredA_isUSDefinable⟩
def ClassB : USDefClass ZPoly2 S_x := ⟨PredB, PredB_isUSDefinable⟩
def ClassC : USDefClass ZPoly2 S_x := ⟨PredC, PredC_isUSDefinable⟩
def ClassK : USDefClass ZPoly2 S_x := ⟨PredK, PredK_isUSDefinable⟩

theorem M0_in_A : PredA M0 := by
  intro ⟨a, b, c⟩
  change ((0 : Int) * a, (0 : Int) * b + (1 : Int) * a, (0 : Int) * c + (0 : Int) * a) = (0, 0, 0) ↔
         ((0 : Int) * a, (0 : Int) * b + (0 : Int) * a, (0 : Int) * c + (1 : Int) * a) = (0, 0, 0)
  simp only [Int.zero_mul, Int.one_mul, Int.zero_add, Int.add_zero]
  constructor
  · intro h
    have ha : a = 0 := congrArg (fun p => p.2.1) h
    subst ha; rfl
  · intro h
    have ha : a = 0 := congrArg (fun p => p.2.2) h
    subst ha; rfl

theorem B0_in_B : PredB B0 := by
  intro ⟨a, c⟩
  change ((0 : Int) * a, (0 : Int) * c + (0 : Int) * a) = (0, 0)
  simp only [Int.zero_mul, Int.add_zero]

theorem C0_in_C : PredC C0 := by
  intro ⟨a, b⟩
  change ((0 : Int) * a, (0 : Int) * b + (0 : Int) * a) = (0, 0)
  simp only [Int.zero_mul, Int.add_zero]

theorem M0_not_in_K : ¬ PredK M0 := by
  intro h
  have hx := (h (1, 0, 0)).1
  change ((0 : Int) * 1, (0 : Int) * 0 + (1 : Int) * 1, (0 : Int) * 0 + (0 : Int) * 1) = (0, 0, 0) at hx
  have h1 : (1 : Int) = 0 := congrArg (fun p => p.2.1) hx
  omega

/-- Every `u-S`-definable upper bound of `ClassB` and `ClassC` contains `M₀`. -/
theorem M0_in_every_upper_bound (U : USDefClass ZPoly2 S_x)
    (hBU : USDefLe ClassB U) (hCU : USDefLe ClassC U) : U.1 M0 := by
  have hB0 : U.1 B0 := hBU B0 B0_in_B
  have hC0 : U.1 C0 := hCU C0 C0_in_C
  have hProd : U.1 B0xC0 :=
    U.2.closed_prod Bool (fun b => if b then B0 else C0) (fun b => by cases b <;> assumption)
  exact U.2.closed_uspure iotaMap iota_isUSPure hProd

theorem K_le_A : USDefLe ClassK ClassA := fun _ hM m =>
  ⟨fun _ => (hM m).2, fun _ => (hM m).1⟩

theorem K_le_B : USDefLe ClassK ClassB := fun _ hM m => (hM m).1

theorem K_le_C : USDefLe ClassK ClassC := fun _ hM m => (hM m).2

theorem lower_bound_AB_le_K (W : USDefClass ZPoly2 S_x)
    (hWA : USDefLe W ClassA) (hWB : USDefLe W ClassB) : USDefLe W ClassK :=
  fun M hM m => ⟨hWB M hM m, (hWA M hM m).1 (hWB M hM m)⟩

theorem lower_bound_AC_le_K (W : USDefClass ZPoly2 S_x)
    (hWA : USDefLe W ClassA) (hWC : USDefLe W ClassC) : USDefLe W ClassK :=
  fun M hM m => ⟨(hWA M hM m).2 (hWC M hM m), hWC M hM m⟩

/--
  Main Theorem 1 (Failure of Distributivity):
  In the poset `(USDefClass Z[x,y] S_x, ≤)`:
  - `ClassK` is the greatest lower bound of `ClassA` and `ClassB`, AND also of `ClassA` and `ClassC`;
  - Yet for EVERY upper bound `U` of `ClassB` and `ClassC`, `M₀` lies in `ClassA` and in `U`,
    while `M₀ ∉ ClassK`.
  Hence the distributive law `A ∧ (B ∨ C) = (A ∧ B) ∨ (A ∧ C)` fails.
-/
theorem not_distributive_USDefClass :
    (∀ W, USDefLe W ClassA → USDefLe W ClassB → USDefLe W ClassK) ∧
    (∀ W, USDefLe W ClassA → USDefLe W ClassC → USDefLe W ClassK) ∧
    USDefLe ClassK ClassA ∧ USDefLe ClassK ClassB ∧ USDefLe ClassK ClassC ∧
    (∀ U, USDefLe ClassB U → USDefLe ClassC U → ClassA.1 M0 ∧ U.1 M0 ∧ ¬ ClassK.1 M0) :=
  ⟨lower_bound_AB_le_K, lower_bound_AC_le_K, K_le_A, K_le_B, K_le_C,
   fun U hBU hCU => ⟨M0_in_A, M0_in_every_upper_bound U hBU hCU, M0_not_in_K⟩⟩

/-! ## 10. Main Theorems: No Topological Space Exists (Order-Preserving or Order-Reversing) -/

/--
  Main Theorem 2 (Negative Resolution of Problem 11.5, third part):
  For `R = Z[x, y]` and `S = {1, x, x^2, ...}`, there is NO topological space `X` (in any universe)
  whose poset of closed subsets `(ClosedSet T, ⊆)` is order-isomorphic to `(USDefClass R S, ⊆)`.
-/
theorem no_topological_spectrum_for_uS_purity.{u} :
    ¬ ∃ (X : Type u) (T : TopSpace X),
        Nonempty (OrderIso (ClosedSet T) (USDefClass ZPoly2 S_x) ClosedLe USDefLe) := by
  rintro ⟨X, T, ⟨e⟩⟩
  let FA := e.invFun ClassA
  let FB := e.invFun ClassB
  let FC := e.invFun ClassC
  let FK := e.invFun ClassK
  have hle : ∀ (F : ClosedSet T) (K : USDefClass ZPoly2 S_x),
      ClosedLe F (e.invFun K) ↔ USDefLe (e.toFun F) K := by
    intro F K
    rw [← e.map_le_iff, e.right_inv]
  have hle' : ∀ (K : USDefClass ZPoly2 S_x) (F : ClosedSet T),
      ClosedLe (e.invFun K) F ↔ USDefLe K (e.toFun F) := by
    intro K F
    rw [← e.map_le_iff, e.right_inv]
  -- `FK` is the meet of `FA` and `FB`, so `closedInter FA FB ≤ FK`.
  have hAB_le_K : ClosedLe (closedInter FA FB) FK := by
    rw [hle]
    apply lower_bound_AB_le_K
    · rw [← hle]; exact fun _ hx => hx.1
    · rw [← hle]; exact fun _ hx => hx.2
  -- `FK` is also the meet of `FA` and `FC`, so `closedInter FA FC ≤ FK`.
  have hAC_le_K : ClosedLe (closedInter FA FC) FK := by
    rw [hle]
    apply lower_bound_AC_le_K
    · rw [← hle]; exact fun _ hx => hx.1
    · rw [← hle]; exact fun _ hx => hx.2
  -- By distributivity in `ClosedSet T`, `FA ∩ (FB ∪ FC) ⊆ FK`.
  have hdist : ClosedLe (closedInter FA (closedUnion FB FC)) FK := by
    intro x ⟨hxA, hxBC⟩
    cases hxBC with
    | inl hxB => exact hAB_le_K x ⟨hxA, hxB⟩
    | inr hxC => exact hAC_le_K x ⟨hxA, hxC⟩
  -- Let `U = e.toFun (closedUnion FB FC)`. Then `ClassB ≤ U` and `ClassC ≤ U`.
  let U := e.toFun (closedUnion FB FC)
  have hBU : USDefLe ClassB U := by
    rw [← hle']; exact fun _ hx => Or.inl hx
  have hCU : USDefLe ClassC U := by
    rw [← hle']; exact fun _ hx => Or.inr hx
  -- Let `W = e.toFun (closedInter FA (closedUnion FB FC))`.
  -- Wait: we also need `ClassA ∩ U` to be `≤ W`!
  -- Actually `W` is the meet of `ClassA` and `U`, and `ClassA ∩ U` is itself a `u-S`-definable class!
  let PredAU : ModClass ZPoly2 := fun M => ClassA.1 M ∧ U.1 M
  have hAU_def : IsUSDefinable ZPoly2 S_x PredAU := {
    closed_iso := fun iso h => ⟨ClassA.2.closed_iso iso h.1, U.2.closed_iso iso h.2⟩
    closed_prod := fun I F hF =>
      ⟨ClassA.2.closed_prod I F (fun i => (hF i).1), U.2.closed_prod I F (fun i => (hF i).2)⟩
    closed_dlim := fun D Sys hSys =>
      ⟨ClassA.2.closed_dlim D Sys (fun i => (hSys i).1), U.2.closed_dlim D Sys (fun i => (hSys i).2)⟩
    closed_uspure := fun f hf h =>
      ⟨ClassA.2.closed_uspure f hf h.1, U.2.closed_uspure f hf h.2⟩
  }
  let ClassAU : USDefClass ZPoly2 S_x := ⟨PredAU, hAU_def⟩
  have hAU_le_FA : ClosedLe (e.invFun ClassAU) FA := by
    rw [← e.map_le_iff, e.right_inv, e.right_inv]
    exact fun _ h => h.1
  have hAU_le_FBC : ClosedLe (e.invFun ClassAU) (closedUnion FB FC) := by
    rw [hle']
    exact fun _ h => h.2
  have hAU_le_FK : ClosedLe (e.invFun ClassAU) FK :=
    fun x hx => hdist x ⟨hAU_le_FA x hx, hAU_le_FBC x hx⟩
  have hAU_le_K : USDefLe ClassAU ClassK := by
    rw [← e.map_le_iff, e.right_inv, e.right_inv] at hAU_le_FK
    exact hAU_le_FK
  have hM0_in_AU : ClassAU.1 M0 := ⟨M0_in_A, M0_in_every_upper_bound U hBU hCU⟩
  exact M0_not_in_K (hAU_le_K M0 hM0_in_AU)

/--
  Main Theorem 3 (Order-Reversing / Open-Set Variant):
  Nor does there exist any topological space `X` (in any universe) whose poset of closed subsets
  is order-anti-isomorphic to `(USDefClass R S, ⊆)` (equivalently, whose poset of open subsets is
  order-isomorphic to `(USDefClass R S, ⊆)`).
-/
theorem no_anti_topological_spectrum_for_uS_purity.{u} :
    ¬ ∃ (X : Type u) (T : TopSpace X),
        Nonempty (OrderAntiIso (ClosedSet T) (USDefClass ZPoly2 S_x) ClosedLe USDefLe) := by
  rintro ⟨X, T, ⟨e⟩⟩
  let FA := e.invFun ClassA
  let FB := e.invFun ClassB
  let FC := e.invFun ClassC
  let FK := e.invFun ClassK
  have hle_left : ∀ (F : ClosedSet T) (K : USDefClass ZPoly2 S_x),
      ClosedLe (e.invFun K) F ↔ USDefLe (e.toFun F) K := by
    intro F K
    rw [← e.map_le_iff, e.right_inv]
  have hle_right : ∀ (K : USDefClass ZPoly2 S_x) (F : ClosedSet T),
      ClosedLe F (e.invFun K) ↔ USDefLe K (e.toFun F) := by
    intro K F
    rw [← e.map_le_iff, e.right_inv]
  -- Under anti-isomorphism:
  -- meets in `USDefClass` correspond to joins (`closedUnion`) in `ClosedSet T`,
  -- joins in `USDefClass` correspond to meets (`closedInter`) in `ClosedSet T`.
  have hK_le_AB : ClosedLe FK (closedUnion FA FB) := by
    rw [hle_left]
    apply lower_bound_AB_le_K
    · rw [← hle_left]; exact fun _ hx => Or.inl hx
    · rw [← hle_left]; exact fun _ hx => Or.inr hx
  have hK_le_AC : ClosedLe FK (closedUnion FA FC) := by
    rw [hle_left]
    apply lower_bound_AC_le_K
    · rw [← hle_left]; exact fun _ hx => Or.inl hx
    · rw [← hle_left]; exact fun _ hx => Or.inr hx
  -- By distributivity in `ClosedSet T`: `FK ⊆ (FA ∪ FB) ∩ (FA ∪ FC) = FA ∪ (FB ∩ FC)`.
  have hdist : ClosedLe FK (closedUnion FA (closedInter FB FC)) := by
    intro x hxK
    have h1 := hK_le_AB x hxK
    have h2 := hK_le_AC x hxK
    cases h1 with
    | inl hxA => exact Or.inl hxA
    | inr hxB =>
      cases h2 with
      | inl hxA => exact Or.inl hxA
      | inr hxC => exact Or.inr ⟨hxB, hxC⟩
  let U := e.toFun (closedInter FB FC)
  have hBU : USDefLe ClassB U := by
    rw [← hle_right]; exact fun _ hx => hx.1
  have hCU : USDefLe ClassC U := by
    rw [← hle_right]; exact fun _ hx => hx.2
  let PredAU : ModClass ZPoly2 := fun M => ClassA.1 M ∧ U.1 M
  have hAU_def : IsUSDefinable ZPoly2 S_x PredAU := {
    closed_iso := fun iso h => ⟨ClassA.2.closed_iso iso h.1, U.2.closed_iso iso h.2⟩
    closed_prod := fun I F hF =>
      ⟨ClassA.2.closed_prod I F (fun i => (hF i).1), U.2.closed_prod I F (fun i => (hF i).2)⟩
    closed_dlim := fun D Sys hSys =>
      ⟨ClassA.2.closed_dlim D Sys (fun i => (hSys i).1), U.2.closed_dlim D Sys (fun i => (hSys i).2)⟩
    closed_uspure := fun f hf h =>
      ⟨ClassA.2.closed_uspure f hf h.1, U.2.closed_uspure f hf h.2⟩
  }
  let ClassAU : USDefClass ZPoly2 S_x := ⟨PredAU, hAU_def⟩
  have hFA_le_AU : ClosedLe FA (e.invFun ClassAU) := by
    rw [← e.map_le_iff, e.right_inv, e.right_inv]
    exact fun _ h => h.1
  have hFBC_le_AU : ClosedLe (closedInter FB FC) (e.invFun ClassAU) := by
    rw [← e.map_le_iff, e.right_inv]
    exact fun _ h => h.2
  have hFK_le_AU : ClosedLe FK (e.invFun ClassAU) := by
    intro x hxK
    cases hdist x hxK with
    | inl hxA => exact hFA_le_AU x hxA
    | inr hxBC => exact hFBC_le_AU x hxBC
  have hAU_le_K : USDefLe ClassAU ClassK := by
    rw [← e.map_le_iff, e.right_inv, e.right_inv] at hFK_le_AU
    exact hFK_le_AU
  have hM0_in_AU : ClassAU.1 M0 := ⟨M0_in_A, M0_in_every_upper_bound U hBU hCU⟩
  exact M0_not_in_K (hAU_le_K M0 hM0_in_AU)

end USPuritySpectrum

#print axioms USPuritySpectrum.S_x_nonZeroDivisors
#print axioms USPuritySpectrum.zero_not_mem_S_x
#print axioms USPuritySpectrum.iota_isUSPure
#print axioms USPuritySpectrum.iota_not_equationally_pure
#print axioms USPuritySpectrum.not_distributive_USDefClass
#print axioms USPuritySpectrum.no_topological_spectrum_for_uS_purity
#print axioms USPuritySpectrum.no_anti_topological_spectrum_for_uS_purity
