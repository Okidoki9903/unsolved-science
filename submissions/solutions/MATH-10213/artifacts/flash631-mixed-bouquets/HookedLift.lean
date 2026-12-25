import Std

namespace HookedLift

universe u

structure ExactEnumeration {A : Type u} (f : A → Int) (wanted : Int → Prop) : Prop where
  mem : ∀ a, wanted (f a)
  injective : ∀ a b, f a = f b → a = b
  surjective : ∀ z, wanted z → ∃ a, f a = z

theorem ExactEnumeration.ofFn {n : Nat} {f : Fin n → Int} {wanted : List Int}
    (hnd : wanted.Nodup) (hp : (List.ofFn f).Perm wanted) :
    ExactEnumeration f (· ∈ wanted) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun z hz => ?_⟩
  · exact hp.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · have hnodup := hp.symm.nodup hnd
    apply Fin.ext
    have hi : i.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using i.isLt
    have hj : j.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using j.isLt
    exact hnodup.eq_of_getElem_eq hi hj (by simpa only [List.getElem_ofFn] using h)
  · exact List.mem_ofFn.mp (hp.mem_iff.mpr hz)

def strictLabel (top w : Int) : Prop := 0 ≤ w ∧ w ≤ top + 1 ∧ w ≠ top

def strictDifference (top w : Int) : Prop := 1 ≤ w ∧ w ≤ top + 1 ∧ w ≠ top

def swappedDigit (r z : Int) : Prop :=
  -r - 1 ≤ z ∧ z ≤ r + 1 ∧ z ≠ -r ∧ z ≠ r

def radix (r : Nat) : Int := 2 * (r : Int) + 1

def total (q r : Nat) : Int := radix r * (q : Int) + r

theorem radix_pos (r : Nat) : 0 < radix r := by
  unfold radix
  omega

/-- The swapped representatives differ by a multiple of the radix only if
they are identical. This also makes every edge or vertex band disjoint. -/
theorem band_eq {r : Nat} {a b x y : Int} (hr : 1 ≤ r)
    (hx : swappedDigit r x) (hy : swappedDigit r y)
    (he : radix r * a + x = radix r * b + y) : a = b ∧ x = y := by
  have hrad : radix r = 2 * (r : Int) + 1 := rfl
  have separated {a b x y : Int} (hab : a < b)
      (hx : swappedDigit r x) (hy : swappedDigit r y) :
      radix r * a + x ≠ radix r * b + y := by
    intro he
    unfold swappedDigit at hx hy
    have hb : b = a + 1 := by
      by_cases h : b = a + 1
      · exact h
      · have hab2 : a + 1 + 1 ≤ b := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hab2 (Int.le_of_lt (radix_pos r))
        simp only [Int.mul_add, Int.mul_one] at hm
        omega
    rw [hb, Int.mul_add, Int.mul_one] at he
    omega
  have hab : a = b := by
    rcases Int.lt_trichotomy a b with h | h | h
    · exact False.elim (separated h hx hy he)
    · exact h
    · exact False.elim (separated h hy hx he.symm)
  subst b
  exact ⟨rfl, by omega⟩

/-- In combination with `band_eq`, every integer has a unique quotient
and digit in the swapped representatives modulo `radix r`. -/
theorem swapped_representatives (r : Nat) (hr : 1 ≤ r) (w : Int) :
    ∃ a z : Int, swappedDigit r z ∧ w = radix r * a + z := by
  let k := radix r
  let m := w + (r : Int)
  let a := m / k
  let z := m % k - (r : Int)
  have hk : 0 < k := radix_pos r
  have hm0 := Int.emod_nonneg m (Int.ne_of_gt hk)
  have hm1 := Int.emod_lt_of_pos m hk
  have hrad : k = 2 * (r : Int) + 1 := rfl
  have hz : -(r : Int) ≤ z ∧ z ≤ r := by
    dsimp [z]
    omega
  have hm := Int.emod_add_ediv_mul m k
  rw [Int.mul_comm (m / k) k] at hm
  have hw : w = k * a + z := by
    dsimp [a, z, m] at *
    omega
  change ∃ b x : Int, swappedDigit r x ∧ w = k * b + x
  by_cases hl : z = -(r : Int)
  · refine ⟨a - 1, (r : Int) + 1, ?_, ?_⟩
    · unfold swappedDigit
      omega
    · rw [Int.mul_sub, Int.mul_one]
      omega
  · by_cases hu : z = (r : Int)
    · refine ⟨a + 1, -(r : Int) - 1, ?_, ?_⟩
      · unfold swappedDigit
        omega
      · rw [Int.mul_add, Int.mul_one]
        omega
    · exact ⟨a, z, by unfold swappedDigit; omega, hw⟩

theorem total_ge_cap (q r : Nat) : (r : Int) ≤ total q r := by
  have hm := Int.mul_nonneg (Int.le_of_lt (radix_pos r)) (Int.natCast_nonneg q)
  unfold total
  omega

theorem next_band_center (q r : Nat) :
    radix r * ((q + 1 : Nat) : Int) = total q r + (r : Int) + 1 := by
  simp only [total, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one, radix]
  omega

theorem total_succ (q r : Nat) : total (q + 1) r = total q r + radix r := by
  have h := next_band_center q r
  unfold total at *
  have hrad : radix r = 2 * (r : Int) + 1 := rfl
  omega

/-- A new band fills the previous terminal hole, skips its existing top
label, and supplies the next strict hooked top. -/
theorem band_step {r top w : Int} (hr : 1 ≤ r) (ht : r ≤ top) :
    strictDifference (top + (2 * r + 1)) w ↔
      strictDifference top w ∨ swappedDigit r (w - (top + r + 1)) := by
  unfold strictDifference swappedDigit
  omega

theorem bands_exact (q r : Nat) (hr : 1 ≤ r) (w : Int) :
    strictDifference (total q r) w ↔
      strictDifference r w ∨
        ∃ d : Nat, 1 ≤ d ∧ d ≤ q ∧ swappedDigit r (w - radix r * (d : Int)) := by
  induction q with
  | zero =>
    simp only [total, Int.natCast_zero, Int.mul_zero, Int.zero_add]
    constructor
    · exact Or.inl
    · rintro (h | ⟨d, hd, hq, _⟩)
      · exact h
      · omega
  | succ q ih =>
    rw [total_succ]
    change strictDifference (total q r + (2 * (r : Int) + 1)) w ↔ _
    rw [band_step (by omega) (total_ge_cap q r), ih, ← next_band_center]
    constructor
    · rintro ((hc | ⟨d, hd, hq, hz⟩) | hn)
      · exact Or.inl hc
      · exact Or.inr ⟨d, hd, by omega, hz⟩
      · exact Or.inr ⟨q+1, by omega, Nat.le_refl _, hn⟩
    · rintro (hc | ⟨d, hd, hq, hz⟩)
      · exact Or.inl (Or.inl hc)
      · by_cases he : d = q+1
        · subst d
          exact Or.inr hz
        · exact Or.inl (Or.inr ⟨d, hd, by omega, hz⟩)

theorem band_avoids_cap {r d : Nat} {z : Int} (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hz : swappedDigit r z) : ¬ strictLabel r (radix r * (d : Int) + z) := by
  have hrad : radix r = 2 * (r : Int) + 1 := rfl
  unfold strictLabel swappedDigit at *
  by_cases he : d = 1
  · subst d
    simp only [Int.natCast_one, Int.mul_one]
    omega
  · have hd2 : (2 : Int) ≤ (d : Int) := by omega
    have hge := Int.mul_le_mul_of_nonneg_left hd2 (Int.le_of_lt (radix_pos r))
    rw [Int.mul_comm _ (2 : Int)] at hge
    omega

theorem band_mem {q r d : Nat} {z : Int} (hr : 1 ≤ r)
    (hd : 1 ≤ d) (hq : d ≤ q) (hz : swappedDigit r z) :
    strictDifference (total q r) (radix r * (d : Int) + z) := by
  have he : radix r * (d : Int) + z - radix r * (d : Int) = z := by omega
  exact (bands_exact q r hr _).mpr (Or.inr ⟨d, hd, hq, by rwa [he]⟩)

theorem cap_mem {q r : Nat} (hr : 1 ≤ r) {w : Int} (hw : strictDifference r w) :
    strictDifference (total q r) w :=
  (bands_exact q r hr _).mpr (Or.inl hw)

/-- An ordinary graceful seed rooted at its vertex of label zero. Edges
are oriented by increasing marks and indexed by their old differences. -/
structure ColoredSeed (q : Nat) where
  Vertex : Type u
  root : Vertex
  mark : Vertex → Nat
  bounded : ∀ v, mark v ≤ q
  injective : ∀ v w, mark v = mark w → v = w
  rootZero : mark root = 0
  low : Fin q → Vertex
  high : Fin q → Vertex
  gap : ∀ e : Fin q, (mark (high e) : Int) - mark (low e) = (e.val : Int) + 1
  color : Vertex → Fin 4
  rootColor : color root = 0
  nonrootColor : ∀ v, v ≠ root → color v ≠ 0
  edgeColor : ∀ e, color (low e) ≠ color (high e)

theorem ColoredSeed.nonroot_pos {q : Nat} (g : ColoredSeed.{u} q)
    (v : g.Vertex) (hv : v ≠ g.root) : 1 ≤ g.mark v := by
  have hn : g.mark v ≠ 0 := fun he => hv (g.injective v g.root (he.trans g.rootZero.symm))
  omega

/-- The cap has a strict hooked labeling and the same zero root orientation. -/
structure Cap (r : Nat) where
  Vertex : Type u
  Edge : Type u
  root : Vertex
  mark : Vertex → Nat
  valid : ∀ v, strictLabel r (mark v)
  injective : ∀ v w, mark v = mark w → v = w
  rootZero : mark root = 0
  low : Edge → Vertex
  high : Edge → Vertex
  exact : ExactEnumeration (fun e => (mark (high e) : Int) - mark (low e)) (strictDifference r)

structure Layer (q : Nat) where
  seed : ColoredSeed.{u} q
  Column : Type u
  support : Int → Prop
  digit : Fin 4 → Column → Int
  zeroDigit : ∀ i, digit 0 i = 0
  rowDifference : ∀ a b : Fin 4, a ≠ b →
    ExactEnumeration (fun i => digit b i - digit a i) support

theorem Layer.row {q : Nat} (layer : Layer.{u} q) (c : Fin 4) (hc : c ≠ 0) :
    ExactEnumeration (layer.digit c) layer.support := by
  simpa only [layer.zeroDigit, Int.sub_zero] using layer.rowDifference 0 c (Ne.symm hc)

def singletonLayer {q : Nat} (g : ColoredSeed.{u} q) : Layer.{u} q where
  seed := g
  Column := PUnit
  support z := z = 0
  digit _ _ := 0
  zeroDigit _ := rfl
  rowDifference _ _ _ :=
    ⟨fun _ => rfl, fun i j _ => Subsingleton.elim i j, fun _ hz => ⟨PUnit.unit, hz.symm⟩⟩

structure Partition (J : Type u) (q r : Nat) where
  positive : 1 ≤ r
  layer : J → Layer.{u} q
  bounded : ∀ j z, (layer j).support z → swappedDigit r z
  cover : ∀ z, swappedDigit r z → ∃ j, (layer j).support z
  disjoint : ∀ i j z, (layer i).support z → (layer j).support z → i = j

variable {J : Type u} {q r : Nat}

inductive Vertex (p : Partition J q r) (cap : Cap.{u} r) where
  | capVertex (v : cap.Vertex)
  | copyVertex (j : J) (i : (p.layer j).Column)
      (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root})

inductive Edge (p : Partition J q r) (cap : Cap.{u} r) where
  | capEdge (e : cap.Edge)
  | copyEdge (j : J) (i : (p.layer j).Column) (e : Fin q)

noncomputable def copyVertexOf (p : Partition J q r) (cap : Cap.{u} r)
    (j : J) (i : (p.layer j).Column) (v : (p.layer j).seed.Vertex) : Vertex p cap := by
  classical
  exact if h : v = (p.layer j).seed.root then .capVertex cap.root else .copyVertex j i ⟨v,h⟩

theorem copyVertexOf_eq_root_iff (p : Partition J q r) (cap : Cap.{u} r)
    (j : J) (i : (p.layer j).Column) (v : (p.layer j).seed.Vertex) :
    copyVertexOf p cap j i v = .capVertex cap.root ↔ v = (p.layer j).seed.root := by
  classical
  unfold copyVertexOf
  split <;> simp_all

def label {p : Partition J q r} {cap : Cap.{u} r} : Vertex p cap → Int
  | .capVertex v => cap.mark v
  | .copyVertex j i v =>
      radix r * ((p.layer j).seed.mark v.val : Int) + (p.layer j).digit ((p.layer j).seed.color v.val) i

theorem label_copyVertexOf (p : Partition J q r) (cap : Cap.{u} r)
    (j : J) (i : (p.layer j).Column) (v : (p.layer j).seed.Vertex) :
    label (copyVertexOf p cap j i v) =
      radix r * ((p.layer j).seed.mark v : Int) + (p.layer j).digit ((p.layer j).seed.color v) i := by
  classical
  unfold copyVertexOf
  split <;> rename_i hv
  · subst v
    simp [label, cap.rootZero, (p.layer j).seed.rootZero, (p.layer j).seed.rootColor, (p.layer j).zeroDigit]
  · rfl

def copyOffset (p : Partition J q r) (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) (i : (p.layer j).Column) : Int :=
  (p.layer j).digit ((p.layer j).seed.color v.val) i

theorem copyOffset_mem (p : Partition J q r) (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) (i : (p.layer j).Column) :
    (p.layer j).support (copyOffset p j v i) :=
  ((p.layer j).row _ ((p.layer j).seed.nonrootColor _ v.property)).mem i

theorem label_valid {p : Partition J q r} {cap : Cap.{u} r} (v : Vertex p cap) :
    strictLabel (total q r) (label v) := by
  cases v with
  | capVertex v =>
    have hv := cap.valid v
    change strictLabel (total q r) (cap.mark v)
    by_cases hz : cap.mark v = 0
    · rw [hz]
      have h := total_ge_cap q r
      have hp := p.positive
      unfold strictLabel
      omega
    · have hc : strictDifference r (cap.mark v) := by
        unfold strictDifference strictLabel at *
        omega
      have h := cap_mem (q := q) p.positive hc
      unfold strictDifference strictLabel at *
      omega
  | copyVertex j i v =>
    have h := band_mem p.positive ((p.layer j).seed.nonroot_pos _ v.property)
      ((p.layer j).seed.bounded _) (p.bounded j _ (copyOffset_mem p j v i))
    change strictLabel (total q r) (radix r * ((p.layer j).seed.mark v.val : Int) + copyOffset p j v i)
    unfold strictLabel strictDifference at *
    omega

theorem copy_label_not_cap {p : Partition J q r} {cap : Cap.{u} r} (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) (i : (p.layer j).Column) :
    ¬ strictLabel r (label (Vertex.copyVertex (cap := cap) j i v)) :=
  band_avoids_cap p.positive ((p.layer j).seed.nonroot_pos _ v.property)
    (p.bounded j _ (copyOffset_mem p j v i))

theorem label_injective {p : Partition J q r} {cap : Cap.{u} r}
    (v w : Vertex p cap) (he : label v = label w) : v = w := by
  cases v with
  | capVertex v =>
    cases w with
    | capVertex w =>
      simp only [label] at he
      have h : cap.mark v = cap.mark w := by omega
      rw [cap.injective v w h]
    | copyVertex k l w =>
      exact False.elim (copy_label_not_cap (cap := cap) k w l (he ▸ cap.valid v))
  | copyVertex j i v =>
    cases w with
    | capVertex w =>
      exact False.elim (copy_label_not_cap (cap := cap) j v i (he.symm ▸ cap.valid w))
    | copyVertex k l w =>
      have hv := copyOffset_mem p j v i
      have hw := copyOffset_mem p k w l
      obtain ⟨hmark, hdigit⟩ := band_eq p.positive (p.bounded j _ hv) (p.bounded k _ hw) he
      have hjk := p.disjoint j k _ hv (hdigit.symm ▸ hw)
      subst k
      have hvw : v = w := Subtype.ext ((p.layer j).seed.injective _ _ (by omega))
      subst w
      have hil := ((p.layer j).row _ ((p.layer j).seed.nonrootColor _ v.property)).injective i l hdigit
      subst l
      rfl

noncomputable def endpoints {p : Partition J q r} {cap : Cap.{u} r} :
    Edge p cap → Vertex p cap × Vertex p cap
  | .capEdge e => (.capVertex (cap.low e), .capVertex (cap.high e))
  | .copyEdge j i e =>
      (copyVertexOf p cap j i ((p.layer j).seed.low e), copyVertexOf p cap j i ((p.layer j).seed.high e))

noncomputable def signedLength {p : Partition J q r} {cap : Cap.{u} r} (e : Edge p cap) : Int :=
  label (endpoints e).2 - label (endpoints e).1

def edgeOffset (p : Partition J q r) (j : J) (e : Fin q) (i : (p.layer j).Column) : Int :=
  (p.layer j).digit ((p.layer j).seed.color ((p.layer j).seed.high e)) i -
    (p.layer j).digit ((p.layer j).seed.color ((p.layer j).seed.low e)) i

theorem edgeOffset_exact (p : Partition J q r) (j : J) (e : Fin q) :
    ExactEnumeration (edgeOffset p j e) (p.layer j).support :=
  (p.layer j).rowDifference _ _ ((p.layer j).seed.edgeColor e)

theorem signedLength_copy {p : Partition J q r} {cap : Cap.{u} r}
    (j : J) (e : Fin q) (i : (p.layer j).Column) :
    signedLength (Edge.copyEdge (cap := cap) j i e) =
      radix r * ((e.val : Int) + 1) + edgeOffset p j e i := by
  have h := congrArg (fun x => radix r * x) ((p.layer j).seed.gap e)
  simp only [Int.mul_sub] at h
  simp only [signedLength, endpoints, label_copyVertexOf, edgeOffset]
  omega

theorem signedLength_valid {p : Partition J q r} {cap : Cap.{u} r} (edge : Edge p cap) :
    strictDifference (total q r) (signedLength edge) := by
  cases edge with
  | capEdge e => exact cap_mem p.positive (cap.exact.mem e)
  | copyEdge j i e =>
    rw [signedLength_copy]
    have h := e.isLt
    have hb := band_mem p.positive (q := q) (d := e.val + 1) (by omega) (by omega)
      (p.bounded j _ ((edgeOffset_exact p j e).mem i))
    simpa only [Int.natCast_add, Int.natCast_one] using hb

theorem copy_length_not_cap {p : Partition J q r} {cap : Cap.{u} r}
    (j : J) (e : Fin q) (i : (p.layer j).Column) :
    ¬ strictDifference r (signedLength (Edge.copyEdge (cap := cap) j i e)) := by
  rw [signedLength_copy]
  have h := band_avoids_cap p.positive (d := e.val + 1) (by omega)
    (p.bounded j _ ((edgeOffset_exact p j e).mem i))
  simp only [Int.natCast_add, Int.natCast_one] at h
  unfold strictLabel strictDifference at *
  omega

theorem signedLength_injective {p : Partition J q r} {cap : Cap.{u} r}
    (a b : Edge p cap) (he : signedLength a = signedLength b) : a = b := by
  cases a with
  | capEdge a =>
    cases b with
    | capEdge b =>
      rw [cap.exact.injective a b he]
    | copyEdge j i e =>
      have ha : strictDifference r (signedLength (Edge.capEdge (p := p) a)) := cap.exact.mem a
      exact False.elim (copy_length_not_cap (cap := cap) j e i (he ▸ ha))
  | copyEdge j i e =>
    cases b with
    | capEdge b =>
      have hb : strictDifference r (signedLength (Edge.capEdge (p := p) b)) := cap.exact.mem b
      exact False.elim (copy_length_not_cap (cap := cap) j e i (he.symm ▸ hb))
    | copyEdge k l f =>
      rw [signedLength_copy, signedLength_copy] at he
      have hx := (edgeOffset_exact p j e).mem i
      have hy := (edgeOffset_exact p k f).mem l
      obtain ⟨hn, hd⟩ := band_eq p.positive (p.bounded j _ hx) (p.bounded k _ hy) he
      have hjk := p.disjoint j k _ hx (hd.symm ▸ hy)
      subst k
      have hef : e = f := Fin.ext (by omega)
      subst f
      have hil := (edgeOffset_exact p j e).injective i l hd
      subst l
      rfl

theorem signedLength_surjective {p : Partition J q r} {cap : Cap.{u} r}
    (w : Int) (hw : strictDifference (total q r) w) :
    ∃ edge : Edge p cap, signedLength edge = w := by
  rcases (bands_exact q r p.positive w).mp hw with hc | ⟨d, hd, hq, hz⟩
  · obtain ⟨e, he⟩ := cap.exact.surjective w hc
    exact ⟨.capEdge e, he⟩
  · let e : Fin q := ⟨d-1, by omega⟩
    obtain ⟨j, hj⟩ := p.cover _ hz
    obtain ⟨i, hi⟩ := (edgeOffset_exact p j e).surjective _ hj
    refine ⟨.copyEdge j i e, ?_⟩
    rw [signedLength_copy, hi]
    have he : (e.val : Int) + 1 = (d : Int) := by
      dsimp [e]
      omega
    rw [he]
    omega

theorem noLoops {p : Partition J q r} {cap : Cap.{u} r} (e : Edge p cap) :
    (endpoints e).1 ≠ (endpoints e).2 := by
  intro h
  have hl := (signedLength_valid e).1
  simp [signedLength, h] at hl

theorem noParallelEdges {p : Partition J q r} {cap : Cap.{u} r} {a b : Edge p cap}
    (h : endpoints a = endpoints b ∨ endpoints a = ((endpoints b).2, (endpoints b).1)) : a = b := by
  rcases h with h | h
  · exact signedLength_injective a b (by simp [signedLength, h])
  · have ha := (signedLength_valid a).1
    have hb := (signedLength_valid b).1
    simp [signedLength, h] at ha
    unfold signedLength at hb
    omega

def naturalLabel {p : Partition J q r} {cap : Cap.{u} r} (v : Vertex p cap) : Nat := (label v).toNat

noncomputable def naturalLength {p : Partition J q r} {cap : Cap.{u} r} (e : Edge p cap) : Nat :=
  ((naturalLabel (endpoints e).2 : Int) - (naturalLabel (endpoints e).1 : Int)).natAbs

theorem naturalLabel_cast {p : Partition J q r} {cap : Cap.{u} r} (v : Vertex p cap) :
    (naturalLabel v : Int) = label v :=
  Int.toNat_of_nonneg (label_valid v).1

theorem naturalLength_cast {p : Partition J q r} {cap : Cap.{u} r} (e : Edge p cap) :
    (naturalLength e : Int) = signedLength e := by
  simp only [naturalLength, naturalLabel_cast]
  exact Int.natAbs_of_nonneg (Int.le_trans (by decide) (signedLength_valid e).1)

theorem copy_edge_band (p : Partition J q r) (cap : Cap.{u} r) (j : J) (e : Fin q) :
    ExactEnumeration (fun i => (naturalLength (Edge.copyEdge (p := p) (cap := cap) j i e) : Int))
      (fun w => ∃ z, (p.layer j).support z ∧ w = radix r * ((e.val : Int) + 1) + z) := by
  have hf := edgeOffset_exact p j e
  refine ⟨fun i => ⟨edgeOffset p j e i, hf.mem i, ?_⟩, ?_, ?_⟩
  · rw [naturalLength_cast, signedLength_copy]
  · intro i l h
    simp only [naturalLength_cast, signedLength_copy] at h
    exact hf.injective i l (by omega)
  · rintro w ⟨z, hz, hw⟩
    obtain ⟨i, hi⟩ := hf.surjective z hz
    exact ⟨i, by rw [naturalLength_cast, signedLength_copy, hi, hw]⟩

/-- The actual glued graph has a rooted strict hooked labeling with exact
absolute edge-difference multiplicities. -/
theorem hooked_amalgamation (p : Partition J q r) (cap : Cap.{u} r) :
    naturalLabel (Vertex.capVertex (p := p) cap.root) = 0 ∧
    (∀ v : Vertex p cap, strictLabel (total q r) (naturalLabel v)) ∧
    (∀ v w : Vertex p cap, naturalLabel v = naturalLabel w → v = w) ∧
    ExactEnumeration (fun e : Edge p cap => (naturalLength e : Int)) (strictDifference (total q r)) := by
  refine ⟨by simp [naturalLabel, label, cap.rootZero], ?_, ?_, ?_⟩
  · intro v
    simpa only [naturalLabel_cast] using label_valid v
  · intro v w he
    apply label_injective
    rw [← naturalLabel_cast v, ← naturalLabel_cast w, he]
  · refine ⟨fun e => ?_, fun a b he => ?_, fun w hw => ?_⟩
    · simpa only [naturalLength_cast] using signedLength_valid e
    · exact signedLength_injective a b (by simpa only [naturalLength_cast] using he)
    · obtain ⟨e, he⟩ := signedLength_surjective (p := p) (cap := cap) w hw
      exact ⟨e, (naturalLength_cast e).trans he⟩

#print axioms bands_exact
#print axioms band_eq
#print axioms swapped_representatives
#print axioms copy_edge_band
#print axioms hooked_amalgamation
#print axioms noParallelEdges

end HookedLift
