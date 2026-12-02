import Std

namespace HeterogeneousLift

universe u

/-- A bijection onto the specified subset, with no requirement to enumerate its complement. -/
structure ExactEnumeration {A : Type u} (f : A → Int) (wanted : Int → Prop) : Prop where
  mem : ∀ a, wanted (f a)
  injective : ∀ a b, f a = f b → a = b
  surjective : ∀ z, wanted z → ∃ a, f a = z

/-- Turn a finite list permutation check into the exact-enumeration premise. -/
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

/-- The edge with index e has length e+1, oriented toward the larger label. -/
structure RootedGraceful (q : Nat) where
  Vertex : Type u
  root : Vertex
  mark : Vertex → Nat
  bounded : ∀ v, mark v ≤ q
  injective : ∀ v w, mark v = mark w → v = w
  rootMax : mark root = q
  low : Fin q → Vertex
  high : Fin q → Vertex
  gap : ∀ e : Fin q, (mark (high e) : Int) - mark (low e) = (e.val : Int) + 1

theorem RootedGraceful.nonroot_lt {q : Nat} (g : RootedGraceful.{u} q)
    (v : g.Vertex) (hv : v ≠ g.root) : g.mark v < q := by
  have h := g.bounded v
  have hn : g.mark v ≠ q := fun he => hv (g.injective v g.root (he.trans g.rootMax.symm))
  omega

/-- Color zero is reserved for the shared root. The other colors index matrix rows. -/
structure ColoredSeed (q : Nat) extends RootedGraceful.{u} q where
  color : Vertex → Fin 4
  rootColor : color root = 0
  nonrootColor : ∀ v, v ≠ root → color v ≠ 0
  edgeColor : ∀ e : Fin q, color (low e) ≠ color (high e)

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

theorem Layer.neg_mem {q : Nat} (layer : Layer.{u} q) {z : Int} (h : layer.support z) :
    layer.support (-z) := by
  have hn : (0 : Fin 4) ≠ 1 := by decide
  obtain ⟨i, hi⟩ := (layer.rowDifference 0 1 hn).surjective z h
  have hm := (layer.rowDifference 1 0 hn.symm).mem i
  have he : layer.digit 0 i - layer.digit 1 i = -z := by omega
  rwa [he] at hm

/-- The zero-only layer realizes the separate singleton graceful seed. -/
def singletonLayer {q : Nat} (g : ColoredSeed.{u} q) : Layer.{u} q where
  seed := g
  Column := PUnit
  support z := z = 0
  digit _ _ := 0
  zeroDigit _ := rfl
  rowDifference _ _ _ :=
    ⟨fun _ => rfl, fun i j _ => Subsingleton.elim i j,
     fun _ hz => ⟨PUnit.unit, hz.symm⟩⟩

def digitRange (r : Nat) (z : Int) : Prop := -(r : Int) ≤ z ∧ z ≤ (r : Int)

/-- A family of independent digit sets that partition the balanced interval. -/
structure Partition (J : Type u) (q r : Nat) where
  layer : J → Layer.{u} q
  bounded : ∀ j z, (layer j).support z → digitRange r z
  cover : ∀ z, digitRange r z → ∃ j, (layer j).support z
  disjoint : ∀ i j z, (layer i).support z → (layer j).support z → i = j

def radix (r : Nat) : Int := 2 * (r : Int) + 1

def total (q r : Nat) : Int := radix r * (q : Int) + r

theorem radix_pos (r : Nat) : 0 < radix r := by
  unfold radix
  omega

theorem band_eq {r : Nat} {a b : Int} {x y : Int}
    (hx : digitRange r x) (hy : digitRange r y)
    (h : radix r * a + x = radix r * b + y) : a = b ∧ x = y := by
  have hmono : ∀ {m n : Int}, m < n → radix r * m + radix r ≤ radix r * n := by
    intro m n hmn
    have hl : m + 1 ≤ n := by omega
    have hp := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt (radix_pos r))
    simpa only [Int.mul_add, Int.mul_one] using hp
  unfold digitRange at hx hy
  have hab : a = b := by
    rcases Int.lt_trichotomy a b with hlt | heq | hgt
    · have hh := hmono hlt
      have hrad : radix r = 2 * (r : Int) + 1 := rfl
      omega
    · exact heq
    · have hh := hmono hgt
      have hrad : radix r = 2 * (r : Int) + 1 := rfl
      omega
  subst b
  exact ⟨rfl, by omega⟩

theorem copy_mark_range {q r : Nat} {a : Nat} {z : Int}
    (ha : a < q) (hz : digitRange r z) :
    0 ≤ radix r * (a : Int) + r + z ∧ radix r * (a : Int) + r + z < radix r * q := by
  have hm := Int.mul_nonneg (Int.le_of_lt (radix_pos r)) (Int.natCast_nonneg a)
  have ha' : (a : Int) + 1 ≤ q := by omega
  have hp := Int.mul_le_mul_of_nonneg_left ha' (Int.le_of_lt (radix_pos r))
  rw [Int.mul_add, Int.mul_one] at hp
  have hrad : radix r = 2 * (r : Int) + 1 := rfl
  unfold digitRange at hz
  omega

theorem copy_edge_range {q r : Nat} (e : Fin q) {z : Int} (hz : digitRange r z) :
    (r : Int) < radix r * ((e.val : Int) + 1) + z ∧
    radix r * ((e.val : Int) + 1) + z ≤ total q r := by
  have hr := Int.le_of_lt (radix_pos r)
  have hl : (1 : Int) ≤ (e.val : Int) + 1 := by omega
  have hu : (e.val : Int) + 1 ≤ q := by have := e.isLt; omega
  have h1 := Int.mul_le_mul_of_nonneg_left hl hr
  have h2 := Int.mul_le_mul_of_nonneg_left hu hr
  rw [Int.mul_one] at h1
  have hrad : radix r = 2 * (r : Int) + 1 := rfl
  unfold total digitRange at *
  omega

theorem band_cover {q r : Nat} {w : Int} (hl : (r : Int) < w) (hu : w ≤ total q r) :
    ∃ e : Fin q, ∃ z, digitRange r z ∧ w = radix r * ((e.val : Int) + 1) + z := by
  let k := radix r
  let m := w - (r : Int) - 1
  have hk : 0 < k := radix_pos r
  have hm : 0 ≤ m := by dsimp [m]; omega
  have hdiv : 0 ≤ m / k := Int.ediv_nonneg hm (Int.le_of_lt hk)
  have hm' : m < (q : Int) * k := by
    unfold total at hu
    have hmul : (q : Int) * k = radix r * (q : Int) := Int.mul_comm _ _
    dsimp [m]
    omega
  have hq := (Int.ediv_lt_iff_lt_mul hk).mpr hm'
  let e : Fin q := ⟨(m / k).toNat, by omega⟩
  let z := m % k - (r : Int)
  have hmod0 := Int.emod_nonneg m (Int.ne_of_gt hk)
  have hmod1 := Int.emod_lt_of_pos m hk
  have hdecomp := Int.emod_add_ediv_mul m k
  rw [Int.mul_comm (m / k) k] at hdecomp
  have hrad : k = 2 * (r : Int) + 1 := rfl
  refine ⟨e, z, ?_, ?_⟩
  · dsimp [digitRange, z]
    omega
  · have he : (e.val : Int) = m / k := Int.toNat_of_nonneg hdiv
    rw [he, Int.mul_add, Int.mul_one]
    change w = k * (m / k) + k + z
    dsimp [z, m] at *
    omega

variable {J : Type u} {q r : Nat}

/-- There is one cap vertex per original cap vertex. The root of every copy
is identified with the cap root. Each other copied vertex retains its layer
and column index. -/
inductive Vertex (p : Partition J q r) (cap : RootedGraceful.{u} r) where
  | capVertex (v : cap.Vertex)
  | copyVertex (j : J) (i : (p.layer j).Column)
      (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root})

/-- Edge occurrences are those of the cap and all disjoint seed copies. -/
inductive Edge (p : Partition J q r) (cap : RootedGraceful.{u} r) where
  | capEdge (e : Fin r)
  | copyEdge (j : J) (i : (p.layer j).Column) (e : Fin q)

noncomputable def copyVertexOf (p : Partition J q r) (cap : RootedGraceful.{u} r)
    (j : J) (i : (p.layer j).Column) (v : (p.layer j).seed.Vertex) : Vertex p cap := by
  classical
  exact if h : v = (p.layer j).seed.root then .capVertex cap.root else .copyVertex j i ⟨v,h⟩

theorem copyVertexOf_eq_root_iff (p : Partition J q r) (cap : RootedGraceful.{u} r)
    (j : J) (i : (p.layer j).Column) (v : (p.layer j).seed.Vertex) :
    copyVertexOf p cap j i v = .capVertex cap.root ↔ v = (p.layer j).seed.root := by
  classical
  unfold copyVertexOf
  split <;> simp_all

def label {p : Partition J q r} {cap : RootedGraceful.{u} r} : Vertex p cap → Int
  | .capVertex v => radix r * q + cap.mark v
  | .copyVertex j i v =>
      radix r * ((p.layer j).seed.mark v.val : Int) + r +
        (p.layer j).digit ((p.layer j).seed.color v.val) i

theorem label_copyVertexOf (p : Partition J q r) (cap : RootedGraceful.{u} r)
    (j : J) (i : (p.layer j).Column) (v : (p.layer j).seed.Vertex) :
    label (copyVertexOf p cap j i v) =
      radix r * ((p.layer j).seed.mark v : Int) + r + (p.layer j).digit ((p.layer j).seed.color v) i := by
  classical
  unfold copyVertexOf
  split <;> rename_i hv
  · subst v
    simp [label, cap.rootMax, (p.layer j).seed.rootMax, (p.layer j).seed.rootColor, (p.layer j).zeroDigit]
  · rfl

def copyOffset (p : Partition J q r) (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) (i : (p.layer j).Column) : Int :=
  (p.layer j).digit ((p.layer j).seed.color v.val) i

theorem copyOffset_mem (p : Partition J q r) (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) (i : (p.layer j).Column) :
    (p.layer j).support (copyOffset p j v i) :=
  ((p.layer j).row _ ((p.layer j).seed.nonrootColor _ v.property)).mem i

theorem copy_vertex_band (p : Partition J q r) (cap : RootedGraceful.{u} r) (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) :
    ExactEnumeration (fun i => label (Vertex.copyVertex (cap := cap) j i v))
      (fun w => ∃ z, (p.layer j).support z ∧
        w = radix r * ((p.layer j).seed.mark v.val : Int) + r + z) := by
  have hr := (p.layer j).row _ ((p.layer j).seed.nonrootColor _ v.property)
  refine ⟨fun i => ⟨copyOffset p j v i, copyOffset_mem p j v i, rfl⟩, ?_, ?_⟩
  · intro i l h
    apply hr.injective
    simp only [label] at h
    omega
  · rintro w ⟨z, hz, hw⟩
    obtain ⟨i, hi⟩ := hr.surjective z hz
    refine ⟨i, ?_⟩
    simp only [label, hi, hw]

theorem vertex_copy_range {p : Partition J q r} {cap : RootedGraceful.{u} r} (j : J)
    (v : {v : (p.layer j).seed.Vertex // v ≠ (p.layer j).seed.root}) (i : (p.layer j).Column) :
    0 ≤ label (Vertex.copyVertex (cap := cap) j i v) ∧
      label (Vertex.copyVertex (cap := cap) j i v) < radix r * q :=
  copy_mark_range ((p.layer j).seed.toRootedGraceful.nonroot_lt _ v.property)
    (p.bounded j _ (copyOffset_mem p j v i))

theorem label_bounds {p : Partition J q r} {cap : RootedGraceful.{u} r} (v : Vertex p cap) :
    0 ≤ label v ∧ label v ≤ total q r := by
  cases v with
  | capVertex v =>
    have h := cap.bounded v
    have hn := Int.mul_nonneg (Int.le_of_lt (radix_pos r)) (Int.natCast_nonneg q)
    simp only [label, total]
    omega
  | copyVertex j i v =>
    have hc := vertex_copy_range (cap := cap) j v i
    unfold total
    omega

theorem label_injective {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (v w : Vertex p cap) (he : label v = label w) : v = w := by
  cases v with
  | capVertex v =>
    cases w with
    | capVertex w =>
      simp only [label] at he
      have h : cap.mark v = cap.mark w := by omega
      rw [cap.injective v w h]
    | copyVertex k l w =>
      have hc := (vertex_copy_range (cap := cap) k w l).2
      simp only [label] at he hc
      omega
  | copyVertex j i v =>
    cases w with
    | capVertex w =>
      have hc := (vertex_copy_range (cap := cap) j v i).2
      simp only [label] at he hc
      omega
    | copyVertex k l w =>
      have hv := copyOffset_mem p j v i
      have hw := copyOffset_mem p k w l
      have h : radix r * ((p.layer j).seed.mark v.val : Int) + copyOffset p j v i =
          radix r * ((p.layer k).seed.mark w.val : Int) + copyOffset p k w l := by
        change radix r * _ + r + copyOffset p j v i =
          radix r * _ + r + copyOffset p k w l at he
        omega
      obtain ⟨hmark, hdigit⟩ := band_eq (p.bounded j _ hv) (p.bounded k _ hw) h
      have hjk := p.disjoint j k _ hv (hdigit.symm ▸ hw)
      subst k
      have hvw : v = w := Subtype.ext ((p.layer j).seed.injective _ _ (by omega))
      subst w
      have hil := ((p.layer j).row _ ((p.layer j).seed.nonrootColor _ v.property)).injective i l hdigit
      subst l
      rfl

noncomputable def endpoints {p : Partition J q r} {cap : RootedGraceful.{u} r} :
    Edge p cap → Vertex p cap × Vertex p cap
  | .capEdge e => (.capVertex (cap.low e), .capVertex (cap.high e))
  | .copyEdge j i e =>
      (copyVertexOf p cap j i ((p.layer j).seed.low e), copyVertexOf p cap j i ((p.layer j).seed.high e))

noncomputable def signedLength {p : Partition J q r} {cap : RootedGraceful.{u} r} (e : Edge p cap) : Int :=
  label (endpoints e).2 - label (endpoints e).1

def edgeOffset (p : Partition J q r) (j : J) (e : Fin q) (i : (p.layer j).Column) : Int :=
  (p.layer j).digit ((p.layer j).seed.color ((p.layer j).seed.high e)) i -
    (p.layer j).digit ((p.layer j).seed.color ((p.layer j).seed.low e)) i

theorem edgeOffset_exact (p : Partition J q r) (j : J) (e : Fin q) :
    ExactEnumeration (edgeOffset p j e) (p.layer j).support :=
  (p.layer j).rowDifference _ _ ((p.layer j).seed.edgeColor e)

theorem signedLength_cap {p : Partition J q r} {cap : RootedGraceful.{u} r} (e : Fin r) :
    signedLength (Edge.capEdge (p := p) (cap := cap) e) = (e.val : Int) + 1 := by
  have h := cap.gap e
  simp only [signedLength, endpoints, label]
  omega

theorem signedLength_copy {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (j : J) (e : Fin q) (i : (p.layer j).Column) :
    signedLength (Edge.copyEdge (cap := cap) j i e) =
      radix r * ((e.val : Int) + 1) + edgeOffset p j e i := by
  have h := congrArg (fun x => radix r * x) ((p.layer j).seed.gap e)
  simp only [Int.mul_sub] at h
  simp only [signedLength, endpoints, label_copyVertexOf, edgeOffset]
  omega

theorem signedLength_bounds {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (edge : Edge p cap) : 1 ≤ signedLength edge ∧ signedLength edge ≤ total q r := by
  cases edge with
  | capEdge e =>
    have he := e.isLt
    have hn := Int.mul_nonneg (Int.le_of_lt (radix_pos r)) (Int.natCast_nonneg q)
    rw [signedLength_cap]
    unfold total
    omega
  | copyEdge j i e =>
    have he := copy_edge_range e (p.bounded j _ ((edgeOffset_exact p j e).mem i))
    rw [signedLength_copy]
    omega

theorem signedLength_injective {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (a b : Edge p cap) (he : signedLength a = signedLength b) : a = b := by
  cases a with
  | capEdge a =>
    cases b with
    | capEdge b =>
      simp only [signedLength_cap] at he
      have hab : a = b := Fin.ext (by omega)
      rw [hab]
    | copyEdge j i e =>
      rw [signedLength_cap, signedLength_copy] at he
      have h := (copy_edge_range e (p.bounded j _ ((edgeOffset_exact p j e).mem i))).1
      have hab := a.isLt
      omega
  | copyEdge j i e =>
    cases b with
    | capEdge b =>
      rw [signedLength_cap, signedLength_copy] at he
      have h := (copy_edge_range e (p.bounded j _ ((edgeOffset_exact p j e).mem i))).1
      have hab := b.isLt
      omega
    | copyEdge k l f =>
      rw [signedLength_copy, signedLength_copy] at he
      have hx := (edgeOffset_exact p j e).mem i
      have hy := (edgeOffset_exact p k f).mem l
      obtain ⟨hn, hd⟩ := band_eq (p.bounded j _ hx) (p.bounded k _ hy) he
      have hjk := p.disjoint j k _ hx (hd.symm ▸ hy)
      subst k
      have hef : e = f := Fin.ext (by omega)
      subst f
      have hil := (edgeOffset_exact p j e).injective i l hd
      subst l
      rfl

theorem signedLength_surjective {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (w : Int) (h : 1 ≤ w ∧ w ≤ total q r) : ∃ edge : Edge p cap, signedLength edge = w := by
  by_cases hr : w ≤ (r : Int)
  · let e : Fin r := ⟨(w - 1).toNat, by omega⟩
    refine ⟨.capEdge e, ?_⟩
    rw [signedLength_cap]
    change (((w - 1).toNat : Nat) : Int) + 1 = w
    omega
  · obtain ⟨e, z, hz, hw⟩ := band_cover (show (r : Int) < w by omega) h.2
    obtain ⟨j, hj⟩ := p.cover z hz
    obtain ⟨i, hi⟩ := (edgeOffset_exact p j e).surjective z hj
    refine ⟨.copyEdge j i e, ?_⟩
    rw [signedLength_copy, hi]
    exact hw.symm

noncomputable def absoluteLength {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (e : Edge p cap) : Int := (signedLength e).natAbs

theorem absoluteLength_eq {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (e : Edge p cap) : absoluteLength e = signedLength e :=
  Int.natAbs_of_nonneg (Int.le_trans (by decide) (signedLength_bounds e).1)

theorem copy_edge_band (p : Partition J q r) (cap : RootedGraceful.{u} r)
    (j : J) (e : Fin q) :
    ExactEnumeration (fun i => absoluteLength (Edge.copyEdge (p := p) (cap := cap) j i e))
      (fun w => ∃ z, (p.layer j).support z ∧ w = radix r * ((e.val : Int) + 1) + z) := by
  have hf := edgeOffset_exact p j e
  refine ⟨fun i => ⟨edgeOffset p j e i, hf.mem i, ?_⟩, ?_, ?_⟩
  · rw [absoluteLength_eq, signedLength_copy]
  · intro i l h
    simp only [absoluteLength_eq, signedLength_copy] at h
    exact hf.injective i l (by omega)
  · rintro w ⟨z, hz, hw⟩
    obtain ⟨i, hi⟩ := hf.surjective z hz
    exact ⟨i, by rw [absoluteLength_eq, signedLength_copy, hi, hw]⟩

theorem exact_edge_spectrum {p : Partition J q r} {cap : RootedGraceful.{u} r} :
    ExactEnumeration (absoluteLength (p := p) (cap := cap)) (fun w => 1 ≤ w ∧ w ≤ total q r) := by
  refine ⟨fun e => ?_, fun a b he => ?_, fun w hw => ?_⟩
  · rw [absoluteLength_eq]
    exact signedLength_bounds e
  · simp only [absoluteLength_eq] at he
    exact signedLength_injective a b he
  · obtain ⟨edge, he⟩ := signedLength_surjective (p := p) (cap := cap) w hw
    exact ⟨edge, (absoluteLength_eq edge).trans he⟩

theorem heterogeneous_lift (p : Partition J q r) (cap : RootedGraceful.{u} r) :
    label (Vertex.capVertex (p := p) cap.root) = total q r ∧
    (∀ v : Vertex p cap, 0 ≤ label v ∧ label v ≤ total q r) ∧
    (∀ v w : Vertex p cap, label v = label w → v = w) ∧
    ExactEnumeration (absoluteLength (p := p) (cap := cap)) (fun w => 1 ≤ w ∧ w ≤ total q r) := by
  refine ⟨?_, label_bounds, label_injective, exact_edge_spectrum⟩
  simp [label, total, cap.rootMax]

theorem noLoops {p : Partition J q r} {cap : RootedGraceful.{u} r} (e : Edge p cap) :
    (endpoints e).1 ≠ (endpoints e).2 := by
  intro h
  have hl := (signedLength_bounds e).1
  simp [signedLength, h] at hl

theorem noParallelEdges {p : Partition J q r} {cap : RootedGraceful.{u} r}
    {a b : Edge p cap}
    (h : endpoints a = endpoints b ∨ endpoints a = ((endpoints b).2, (endpoints b).1)) :
    a = b := by
  rcases h with h | h
  · exact signedLength_injective a b (by simp [signedLength, h])
  · have ha := (signedLength_bounds a).1
    have hb := (signedLength_bounds b).1
    simp [signedLength, h] at ha
    unfold signedLength at hb
    omega

def edgeCount (q r : Nat) : Nat := (2 * r + 1) * q + r

theorem edgeCount_cast (q r : Nat) : (edgeCount q r : Int) = total q r := by
  simp [edgeCount, total, radix]

def naturalLabel {p : Partition J q r} {cap : RootedGraceful.{u} r} (v : Vertex p cap) : Nat :=
  (label v).toNat

noncomputable def naturalLength {p : Partition J q r} {cap : RootedGraceful.{u} r}
    (e : Edge p cap) : Nat :=
  ((naturalLabel (endpoints e).2 : Int) - (naturalLabel (endpoints e).1 : Int)).natAbs

theorem naturalLabel_cast {p : Partition J q r} {cap : RootedGraceful.{u} r} (v : Vertex p cap) :
    (naturalLabel v : Int) = label v :=
  Int.toNat_of_nonneg (label_bounds v).1

theorem naturalLength_cast {p : Partition J q r} {cap : RootedGraceful.{u} r} (e : Edge p cap) :
    (naturalLength e : Int) = absoluteLength e := by
  simp [naturalLength, absoluteLength, signedLength, naturalLabel_cast]

/-- Natural-number formulation of the result, including exact edge multiplicities. -/
theorem graceful_amalgamation (p : Partition J q r) (cap : RootedGraceful.{u} r) :
    naturalLabel (Vertex.capVertex (p := p) cap.root) = edgeCount q r ∧
    (∀ v : Vertex p cap, naturalLabel v ≤ edgeCount q r) ∧
    (∀ v w : Vertex p cap, naturalLabel v = naturalLabel w → v = w) ∧
    (∀ e : Edge p cap, 1 ≤ naturalLength e ∧ naturalLength e ≤ edgeCount q r) ∧
    (∀ e f : Edge p cap, naturalLength e = naturalLength f → e = f) ∧
    (∀ d : Nat, 1 ≤ d → d ≤ edgeCount q r → ∃ e : Edge p cap, naturalLength e = d) := by
  obtain ⟨hroot, hbound, hinj, hedge⟩ := heterogeneous_lift p cap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := (naturalLabel_cast (Vertex.capVertex (p := p) cap.root)).trans hroot
    rw [← edgeCount_cast] at hc
    omega
  · intro v
    have hh := (hbound v).2
    rw [← naturalLabel_cast v, ← edgeCount_cast] at hh
    omega
  · intro v w he
    apply hinj
    rw [← naturalLabel_cast v, ← naturalLabel_cast w, he]
  · intro e
    have hh := hedge.mem e
    change 1 ≤ absoluteLength e ∧ absoluteLength e ≤ total q r at hh
    rw [← naturalLength_cast e, ← edgeCount_cast] at hh
    omega
  · intro e f he
    apply hedge.injective
    rw [← naturalLength_cast e, ← naturalLength_cast f, he]
  · intro d hlow hhigh
    have hh : (1 : Int) ≤ d ∧ (d : Int) ≤ total q r := by
      rw [← edgeCount_cast]
      omega
    obtain ⟨e, he⟩ := hedge.surjective d hh
    rw [← naturalLength_cast e] at he
    exact ⟨e, by omega⟩

#print axioms heterogeneous_lift
#print axioms graceful_amalgamation
#print axioms copy_edge_band
#print axioms copy_vertex_band
#print axioms noParallelEdges
#print axioms ExactEnumeration.ofFn
#print axioms Layer.neg_mem

end HeterogeneousLift
