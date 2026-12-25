/-
  Disproof of Problem 1.47 from V. V. Bludov, A. M. W. Glass, V. M. Kopytov,
  and N. Ya. Medvedev, "Unsolved Problems in Ordered and Orderable Groups"
  (arXiv:0906.2621, originally posed by V. I. Pshenichnov).

  Problem 1.47:
    "Let a tl-group contain two closed normal tl-subgroups and be l-isomorphic
    to their direct sum. Is the group topologically isomorphic to their direct sum?"

  Answer: NO.

  Counterexample:
    Let F = \bigoplus_{n \in N} Z be the abelian l-group of finitely supported
    integer sequences with pointwise addition and pointwise lattice order.
    Let G = F \oplus F with coordinatewise operations and order.
    Equip G with the linear (ultrametric, Hausdorff) group topology whose
    neighborhood basis at 0 is given by the decreasing chain of l-subgroups
      U_k = { (a, b) \in G | (\forall n < k, a(n) = 0 \land b(n) = 0)
                             \land (\forall n \ge k, a(n) = b(n)) }.
    Then:
      1. G is a Hausdorff tl-group (multiplication, inversion, join, and meet
         are all jointly continuous) with closed partial order.
      2. A = F \times {0} and B = {0} \times F are closed normal tl-subgroups
         (in fact l-ideals) of G, and G is l-isomorphic to A \oplus B.
      3. Both A and B carry the discrete subspace topology, so A \oplus B
         carries the discrete product topology.
      4. G is not discrete (since (e_k, e_k) \in U_k \setminus {(0,0)} for all k).
      5. Therefore G is not homeomorphic—and in particular not topologically
         isomorphic—to A \oplus B.
-/

namespace Problem147

/-! ## 1. General Definitions: l-Groups, Topologies, and tl-Groups -/

/-- A lattice-ordered group (l-group), written multiplicatively. -/
structure LGroup (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  le : G → G → Prop
  sup : G → G → G
  inf : G → G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_sup_left : ∀ a b, le a (sup a b)
  le_sup_right : ∀ a b, le b (sup a b)
  sup_le : ∀ a b c, le a c → le b c → le (sup a b) c
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ a b c, le c a → le c b → le c (inf a b)
  mul_le_mul_left : ∀ c a b, le a b → le (mul c a) (mul c b)
  mul_le_mul_right : ∀ c a b, le a b → le (mul a c) (mul b c)

/-- A topological space specified by its open sets. -/
structure Topology (X : Type u) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (X → Prop) → Prop),
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

def IsClosed (T : Topology X) (S : X → Prop) : Prop :=
  T.IsOpen (fun x => ¬ S x)

def Continuous (TX : Topology X) (TY : Topology Y) (f : X → Y) : Prop :=
  ∀ U, TY.IsOpen U → TX.IsOpen (fun x => U (f x))

def IsHausdorff (T : Topology X) : Prop :=
  ∀ x y, x ≠ y → ∃ U V, T.IsOpen U ∧ T.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

/-- Standard product topology on `X × Y`. -/
def ProdTopology (TX : Topology X) (TY : Topology Y) : Topology (X × Y) where
  IsOpen W := ∀ p, W p → ∃ U V, TX.IsOpen U ∧ TY.IsOpen V ∧ U p.1 ∧ V p.2 ∧
    ∀ q, U q.1 → V q.2 → W q
  isOpen_univ p _ := ⟨fun _ => True, fun _ => True, TX.isOpen_univ, TY.isOpen_univ,
    trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter W1 W2 h1 h2 p hp := by
    obtain ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩ := h1 p hp.1
    obtain ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩ := h2 p hp.2
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
      TX.isOpen_inter U1 U2 hU1 hU2, TY.isOpen_inter V1 V2 hV1 hV2,
      ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
      fun q hq1 hq2 => ⟨hsub1 q hq1.1 hq2.1, hsub2 q hq1.2 hq2.2⟩⟩
  isOpen_sUnion F hF p hp := by
    obtain ⟨W, hFW, hpW⟩ := hp
    obtain ⟨U, V, hU, hV, hpU, hpV, hsub⟩ := hF W hFW p hpW
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hq1 hq2 => ⟨W, hFW, hsub q hq1 hq2⟩⟩

/-- Standard subspace topology on `{ x : X // P x }`. -/
def SubspaceTopology (TX : Topology X) (P : X → Prop) : Topology { x : X // P x } where
  IsOpen U := ∃ V, TX.IsOpen V ∧ ∀ x : { x : X // P x }, U x ↔ V x.val
  isOpen_univ := ⟨fun _ => True, TX.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter U1 U2 h1 h2 := by
    obtain ⟨V1, hV1, hiff1⟩ := h1
    obtain ⟨V2, hV2, hiff2⟩ := h2
    refine ⟨fun x => V1 x ∧ V2 x, TX.isOpen_inter V1 V2 hV1 hV2, fun x => ?_⟩
    exact ⟨fun ⟨a, b⟩ => ⟨(hiff1 x).mp a, (hiff2 x).mp b⟩,
           fun ⟨a, b⟩ => ⟨(hiff1 x).mpr a, (hiff2 x).mpr b⟩⟩
  isOpen_sUnion F hF := by
    let F' : (X → Prop) → Prop := fun V => TX.IsOpen V ∧ ∃ U, F U ∧ ∀ x : { x : X // P x }, U x ↔ V x.val
    refine ⟨fun x => ∃ V, F' V ∧ V x, TX.isOpen_sUnion F' (fun V hV => hV.1), fun x => ?_⟩
    constructor
    · rintro ⟨U, hFU, hUx⟩
      obtain ⟨V, hV, hiff⟩ := hF U hFU
      exact ⟨V, ⟨hV, U, hFU, hiff⟩, (hiff x).mp hUx⟩
    · rintro ⟨V, ⟨_, U, hFU, hiff⟩, hVx⟩
      exact ⟨U, hFU, (hiff x).mpr hVx⟩

/-- A topological lattice-ordered group (tl-group): an l-group with a topology
    making both group operations and lattice operations continuous. -/
structure TLGroup (G : Type u) extends LGroup G where
  top : Topology G
  continuous_mul : Continuous (ProdTopology top top) top (fun p => mul p.1 p.2)
  continuous_inv : Continuous top top inv
  continuous_sup : Continuous (ProdTopology top top) top (fun p => sup p.1 p.2)
  continuous_inf : Continuous (ProdTopology top top) top (fun p => inf p.1 p.2)

/-- A closed normal tl-subgroup of a tl-group `TG`. -/
structure ClosedNormalTLSubgroup (G : Type u) (TG : TLGroup G) where
  mem : G → Prop
  one_mem : mem TG.one
  mul_mem : ∀ a b, mem a → mem b → mem (TG.mul a b)
  inv_mem : ∀ a, mem a → mem (TG.inv a)
  sup_mem : ∀ a b, mem a → mem b → mem (TG.sup a b)
  inf_mem : ∀ a b, mem a → mem b → mem (TG.inf a b)
  normal : ∀ g h, mem h → mem (TG.mul (TG.mul g h) (TG.inv g))
  closed : IsClosed TG.top mem

/-- Induced tl-group structure on a closed normal tl-subgroup. -/
def SubTLGroup {G : Type u} {TG : TLGroup G} (H : ClosedNormalTLSubgroup G TG) :
    TLGroup { x : G // H.mem x } where
  mul a b := ⟨TG.mul a.val b.val, H.mul_mem a.val b.val a.property b.property⟩
  one := ⟨TG.one, H.one_mem⟩
  inv a := ⟨TG.inv a.val, H.inv_mem a.val a.property⟩
  le a b := TG.le a.val b.val
  sup a b := ⟨TG.sup a.val b.val, H.sup_mem a.val b.val a.property b.property⟩
  inf a b := ⟨TG.inf a.val b.val, H.inf_mem a.val b.val a.property b.property⟩
  mul_assoc a b c := Subtype.ext (TG.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (TG.one_mul a.val)
  mul_one a := Subtype.ext (TG.mul_one a.val)
  inv_mul_cancel a := Subtype.ext (TG.inv_mul_cancel a.val)
  mul_inv_cancel a := Subtype.ext (TG.mul_inv_cancel a.val)
  le_refl a := TG.le_refl a.val
  le_trans a b c := TG.le_trans a.val b.val c.val
  le_antisymm a b h1 h2 := Subtype.ext (TG.le_antisymm a.val b.val h1 h2)
  le_sup_left a b := TG.le_sup_left a.val b.val
  le_sup_right a b := TG.le_sup_right a.val b.val
  sup_le a b c := TG.sup_le a.val b.val c.val
  inf_le_left a b := TG.inf_le_left a.val b.val
  inf_le_right a b := TG.inf_le_right a.val b.val
  le_inf a b c := TG.le_inf a.val b.val c.val
  mul_le_mul_left c a b := TG.mul_le_mul_left c.val a.val b.val
  mul_le_mul_right c a b := TG.mul_le_mul_right c.val a.val b.val
  top := SubspaceTopology TG.top H.mem
  continuous_mul U hU := by
    obtain ⟨V, hV, hiff⟩ := hU
    intro p hp
    have hVmul : (ProdTopology TG.top TG.top).IsOpen (fun q => V (TG.mul q.1 q.2)) :=
      TG.continuous_mul V hV
    have hmul_p : V (TG.mul p.1.val p.2.val) := (hiff ⟨TG.mul p.1.val p.2.val, _⟩).mp hp
    obtain ⟨W1, W2, hW1, hW2, hp1, hp2, hsub⟩ := hVmul (p.1.val, p.2.val) hmul_p
    refine ⟨fun a => W1 a.val, fun b => W2 b.val,
      ⟨W1, hW1, fun _ => Iff.rfl⟩, ⟨W2, hW2, fun _ => Iff.rfl⟩,
      hp1, hp2, fun q hq1 hq2 => ?_⟩
    exact (hiff ⟨TG.mul q.1.val q.2.val, _⟩).mpr (hsub (q.1.val, q.2.val) hq1 hq2)
  continuous_inv U hU := by
    obtain ⟨V, hV, hiff⟩ := hU
    refine ⟨fun x => V (TG.inv x), TG.continuous_inv V hV, fun a => ?_⟩
    exact hiff ⟨TG.inv a.val, _⟩
  continuous_sup U hU := by
    obtain ⟨V, hV, hiff⟩ := hU
    intro p hp
    have hVsup : (ProdTopology TG.top TG.top).IsOpen (fun q => V (TG.sup q.1 q.2)) :=
      TG.continuous_sup V hV
    have hsup_p : V (TG.sup p.1.val p.2.val) := (hiff ⟨TG.sup p.1.val p.2.val, _⟩).mp hp
    obtain ⟨W1, W2, hW1, hW2, hp1, hp2, hsub⟩ := hVsup (p.1.val, p.2.val) hsup_p
    refine ⟨fun a => W1 a.val, fun b => W2 b.val,
      ⟨W1, hW1, fun _ => Iff.rfl⟩, ⟨W2, hW2, fun _ => Iff.rfl⟩,
      hp1, hp2, fun q hq1 hq2 => ?_⟩
    exact (hiff ⟨TG.sup q.1.val q.2.val, _⟩).mpr (hsub (q.1.val, q.2.val) hq1 hq2)
  continuous_inf U hU := by
    obtain ⟨V, hV, hiff⟩ := hU
    intro p hp
    have hVinf : (ProdTopology TG.top TG.top).IsOpen (fun q => V (TG.inf q.1 q.2)) :=
      TG.continuous_inf V hV
    have hinf_p : V (TG.inf p.1.val p.2.val) := (hiff ⟨TG.inf p.1.val p.2.val, _⟩).mp hp
    obtain ⟨W1, W2, hW1, hW2, hp1, hp2, hsub⟩ := hVinf (p.1.val, p.2.val) hinf_p
    refine ⟨fun a => W1 a.val, fun b => W2 b.val,
      ⟨W1, hW1, fun _ => Iff.rfl⟩, ⟨W2, hW2, fun _ => Iff.rfl⟩,
      hp1, hp2, fun q hq1 hq2 => ?_⟩
    exact (hiff ⟨TG.inf q.1.val q.2.val, _⟩).mpr (hsub (q.1.val, q.2.val) hq1 hq2)

/-- Direct sum of two l-groups (coordinatewise group and lattice operations). -/
def DirectSumLGroup (LA : LGroup A) (LB : LGroup B) : LGroup (A × B) where
  mul p q := (LA.mul p.1 q.1, LB.mul p.2 q.2)
  one := (LA.one, LB.one)
  inv p := (LA.inv p.1, LB.inv p.2)
  le p q := LA.le p.1 q.1 ∧ LB.le p.2 q.2
  sup p q := (LA.sup p.1 q.1, LB.sup p.2 q.2)
  inf p q := (LA.inf p.1 q.1, LB.inf p.2 q.2)
  mul_assoc p q r := Prod.ext (LA.mul_assoc p.1 q.1 r.1) (LB.mul_assoc p.2 q.2 r.2)
  one_mul p := Prod.ext (LA.one_mul p.1) (LB.one_mul p.2)
  mul_one p := Prod.ext (LA.mul_one p.1) (LB.mul_one p.2)
  inv_mul_cancel p := Prod.ext (LA.inv_mul_cancel p.1) (LB.inv_mul_cancel p.2)
  mul_inv_cancel p := Prod.ext (LA.mul_inv_cancel p.1) (LB.mul_inv_cancel p.2)
  le_refl p := ⟨LA.le_refl p.1, LB.le_refl p.2⟩
  le_trans p q r h1 h2 := ⟨LA.le_trans p.1 q.1 r.1 h1.1 h2.1, LB.le_trans p.2 q.2 r.2 h1.2 h2.2⟩
  le_antisymm p q h1 h2 := Prod.ext (LA.le_antisymm p.1 q.1 h1.1 h2.1) (LB.le_antisymm p.2 q.2 h1.2 h2.2)
  le_sup_left p q := ⟨LA.le_sup_left p.1 q.1, LB.le_sup_left p.2 q.2⟩
  le_sup_right p q := ⟨LA.le_sup_right p.1 q.1, LB.le_sup_right p.2 q.2⟩
  sup_le p q r h1 h2 := ⟨LA.sup_le p.1 q.1 r.1 h1.1 h2.1, LB.sup_le p.2 q.2 r.2 h1.2 h2.2⟩
  inf_le_left p q := ⟨LA.inf_le_left p.1 q.1, LB.inf_le_left p.2 q.2⟩
  inf_le_right p q := ⟨LA.inf_le_right p.1 q.1, LB.inf_le_right p.2 q.2⟩
  le_inf p q r h1 h2 := ⟨LA.le_inf p.1 q.1 r.1 h1.1 h2.1, LB.le_inf p.2 q.2 r.2 h1.2 h2.2⟩
  mul_le_mul_left c p q h := ⟨LA.mul_le_mul_left c.1 p.1 q.1 h.1, LB.mul_le_mul_left c.2 p.2 q.2 h.2⟩
  mul_le_mul_right c p q h := ⟨LA.mul_le_mul_right c.1 p.1 q.1 h.1, LB.mul_le_mul_right c.2 p.2 q.2 h.2⟩

/-- An l-group isomorphism between two l-groups. -/
structure LGroupIso (LA : LGroup A) (LB : LGroup B) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_mul : ∀ a1 a2, toFun (LA.mul a1 a2) = LB.mul (toFun a1) (toFun a2)
  map_sup : ∀ a1 a2, toFun (LA.sup a1 a2) = LB.sup (toFun a1) (toFun a2)
  map_inf : ∀ a1 a2, toFun (LA.inf a1 a2) = LB.inf (toFun a1) (toFun a2)

/-- A homeomorphism between two topological spaces. -/
structure Homeomorphism (TX : Topology X) (TY : Topology Y) where
  toFun : X → Y
  invFun : Y → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  continuous_toFun : Continuous TX TY toFun
  continuous_invFun : Continuous TY TX invFun

/-- A topological l-group isomorphism is simultaneously an l-group isomorphism
    and a homeomorphism. -/
structure TopLGroupIso (TA : TLGroup A) (TB : TLGroup B) where
  liso : LGroupIso TA.toLGroup TB.toLGroup
  homeo : Homeomorphism TA.top TB.top
  same_fun : liso.toFun = homeo.toFun


/-! ## 2. Concrete Counterexample: `G = F ⊕ F` with `F = ⊕_{n ∈ N} Z` -/

/-- Finitely supported functions `Nat → Int`. -/
abbrev F : Type := { f : Nat → Int // ∃ N : Nat, ∀ n, N ≤ n → f n = 0 }

theorem F.ext {a b : F} (h : ∀ n, a.val n = b.val n) : a = b :=
  Subtype.ext (funext h)

def F.zero : F := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def F.add (a b : F) : F :=
  ⟨fun n => a.val n + b.val n, by
    obtain ⟨Na, hNa⟩ := a.property
    obtain ⟨Nb, hNb⟩ := b.property
    refine ⟨max Na Nb, fun n hn => ?_⟩
    dsimp only
    have ha : a.val n = 0 := hNa n (Nat.le_trans (Nat.le_max_left Na Nb) hn)
    have hb : b.val n = 0 := hNb n (Nat.le_trans (Nat.le_max_right Na Nb) hn)
    rw [ha, hb]; rfl⟩

def F.neg (a : F) : F :=
  ⟨fun n => -a.val n, by
    obtain ⟨Na, hNa⟩ := a.property
    refine ⟨Na, fun n hn => ?_⟩
    dsimp only
    rw [hNa n hn]; rfl⟩

def F.sup (a b : F) : F :=
  ⟨fun n => max (a.val n) (b.val n), by
    obtain ⟨Na, hNa⟩ := a.property
    obtain ⟨Nb, hNb⟩ := b.property
    refine ⟨max Na Nb, fun n hn => ?_⟩
    dsimp only
    have ha : a.val n = 0 := hNa n (Nat.le_trans (Nat.le_max_left Na Nb) hn)
    have hb : b.val n = 0 := hNb n (Nat.le_trans (Nat.le_max_right Na Nb) hn)
    rw [ha, hb]; rfl⟩

def F.inf (a b : F) : F :=
  ⟨fun n => min (a.val n) (b.val n), by
    obtain ⟨Na, hNa⟩ := a.property
    obtain ⟨Nb, hNb⟩ := b.property
    refine ⟨max Na Nb, fun n hn => ?_⟩
    dsimp only
    have ha : a.val n = 0 := hNa n (Nat.le_trans (Nat.le_max_left Na Nb) hn)
    have hb : b.val n = 0 := hNb n (Nat.le_trans (Nat.le_max_right Na Nb) hn)
    rw [ha, hb]; rfl⟩

def F.le (a b : F) : Prop := ∀ n, a.val n ≤ b.val n

/-- Standard basis element `e_k` in `F`. -/
def F.basis (k : Nat) : F :=
  ⟨fun n => if n = k then 1 else 0, ⟨k + 1, fun n hn => by
    have hne : n ≠ k := by omega
    simp [hne]⟩⟩

/-- `F` is an l-group under pointwise addition and pointwise order. -/
def F_LGroup : LGroup F where
  mul := F.add
  one := F.zero
  inv := F.neg
  le := F.le
  sup := F.sup
  inf := F.inf
  mul_assoc a b c := F.ext fun n => Int.add_assoc (a.val n) (b.val n) (c.val n)
  one_mul a := F.ext fun n => Int.zero_add (a.val n)
  mul_one a := F.ext fun n => Int.add_zero (a.val n)
  inv_mul_cancel a := F.ext fun n => Int.add_left_neg (a.val n)
  mul_inv_cancel a := F.ext fun n => Int.add_right_neg (a.val n)
  le_refl a n := Int.le_refl (a.val n)
  le_trans a b c h1 h2 n := Int.le_trans (h1 n) (h2 n)
  le_antisymm a b h1 h2 := F.ext fun n => Int.le_antisymm (h1 n) (h2 n)
  le_sup_left a b n := by
    change a.val n ≤ max (a.val n) (b.val n)
    omega
  le_sup_right a b n := by
    change b.val n ≤ max (a.val n) (b.val n)
    omega
  sup_le a b c h1 h2 n := by
    change max (a.val n) (b.val n) ≤ c.val n
    have h1n := h1 n
    have h2n := h2 n
    omega
  inf_le_left a b n := by
    change min (a.val n) (b.val n) ≤ a.val n
    omega
  inf_le_right a b n := by
    change min (a.val n) (b.val n) ≤ b.val n
    omega
  le_inf a b c h1 h2 n := by
    change c.val n ≤ min (a.val n) (b.val n)
    have h1n := h1 n
    have h2n := h2 n
    omega
  mul_le_mul_left c a b h n := by
    change c.val n + a.val n ≤ c.val n + b.val n
    have hn := h n
    omega
  mul_le_mul_right c a b h n := by
    change a.val n + c.val n ≤ b.val n + c.val n
    have hn := h n
    omega

/-- The ambient group `G = F × F`. -/
def G : Type := F × F

def G_LGroup : LGroup G := DirectSumLGroup F_LGroup F_LGroup

/-- Basic neighborhood `U k` of `(0, 0)` in `G`:
    vanishes on coordinates `< k`, and is diagonal (`a(n) = b(n)`) on coordinates `≥ k`. -/
def U (k : Nat) (x : G) : Prop :=
  (∀ n, n < k → x.1.val n = 0 ∧ x.2.val n = 0) ∧
  (∀ n, k ≤ n → x.1.val n = x.2.val n)

theorem U_zero (k : Nat) : U k G_LGroup.one :=
  ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem U_mono {k1 k2 : Nat} (hk : k1 ≤ k2) {x : G} (hx : U k2 x) : U k1 x := by
  refine ⟨fun n hn => hx.1 n (Nat.lt_of_lt_of_le hn hk), fun n hn => ?_⟩
  by_cases hlt : n < k2
  · have h := hx.1 n hlt
    rw [h.1, h.2]
  · exact hx.2 n (Nat.le_of_not_lt hlt)

theorem U_add {k : Nat} {x y : G} (hx : U k x) (hy : U k y) :
    U k (G_LGroup.mul x y) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hxn := hx.1 n hn
    have hyn := hy.1 n hn
    change x.1.val n + y.1.val n = 0 ∧ x.2.val n + y.2.val n = 0
    rw [hxn.1, hxn.2, hyn.1, hyn.2]
    exact ⟨rfl, rfl⟩
  · change x.1.val n + y.1.val n = x.2.val n + y.2.val n
    rw [hx.2 n hn, hy.2 n hn]

theorem U_neg {k : Nat} {x : G} (hx : U k x) : U k (G_LGroup.inv x) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hxn := hx.1 n hn
    change -x.1.val n = 0 ∧ -x.2.val n = 0
    rw [hxn.1, hxn.2]
    exact ⟨rfl, rfl⟩
  · change -x.1.val n = -x.2.val n
    rw [hx.2 n hn]

/-- Difference `y - x` in `G`. -/
def G_diff (y x : G) : G := G_LGroup.mul y (G_LGroup.inv x)

theorem G_diff_self (x : G) : G_diff x x = G_LGroup.one :=
  G_LGroup.mul_inv_cancel x

theorem G_diff_val (y x : G) (n : Nat) :
    (G_diff y x).1.val n = y.1.val n + -x.1.val n ∧
    (G_diff y x).2.val n = y.2.val n + -x.2.val n :=
  ⟨rfl, rfl⟩

/-- The topology on `G` generated by the filter base `{ U_k }`. -/
def GTop : Topology G where
  IsOpen S := ∀ x, S x → ∃ k, ∀ y, U k (G_diff y x) → S y
  isOpen_univ _ _ := ⟨0, fun _ _ => trivial⟩
  isOpen_inter S1 S2 h1 h2 x hx := by
    obtain ⟨k1, hk1⟩ := h1 x hx.1
    obtain ⟨k2, hk2⟩ := h2 x hx.2
    refine ⟨max k1 k2, fun y hy => ⟨hk1 y (U_mono (Nat.le_max_left k1 k2) hy),
                                    hk2 y (U_mono (Nat.le_max_right k1 k2) hy)⟩⟩
  isOpen_sUnion F hF x hx := by
    obtain ⟨S, hFS, hSx⟩ := hx
    obtain ⟨k, hk⟩ := hF S hFS x hSx
    exact ⟨k, fun y hy => ⟨S, hFS, hk y hy⟩⟩

theorem U_diff_self (k : Nat) (x : G) : U k (G_diff x x) := by
  rw [G_diff_self]
  exact U_zero k

/-- Each coset `x + U k` is open in `GTop`. -/
theorem isOpen_coset (x : G) (k : Nat) : GTop.IsOpen (fun y => U k (G_diff y x)) := by
  intro y hy
  refine ⟨k, fun z hz => ?_⟩
  dsimp only
  have hsum : G_LGroup.mul (G_diff z y) (G_diff y x) = G_diff z x := by
    apply Prod.ext
    · apply F.ext; intro n
      change (z.1.val n + -y.1.val n) + (y.1.val n + -x.1.val n) = z.1.val n + -x.1.val n
      omega
    · apply F.ext; intro n
      change (z.2.val n + -y.2.val n) + (y.2.val n + -x.2.val n) = z.2.val n + -x.2.val n
      omega
  rw [← hsum]
  exact U_add hz hy

/-! ## 3. Verification that `G` is a Hausdorff tl-Group with Closed Order -/

theorem G_continuous_mul :
    Continuous (ProdTopology GTop GTop) GTop (fun p => G_LGroup.mul p.1 p.2) := by
  intro W hW p hp
  obtain ⟨k, hk⟩ := hW (G_LGroup.mul p.1 p.2) hp
  refine ⟨fun x => U k (G_diff x p.1), fun y => U k (G_diff y p.2),
    isOpen_coset p.1 k, isOpen_coset p.2 k,
    U_diff_self k p.1, U_diff_self k p.2,
    fun q hq1 hq2 => ?_⟩
  apply hk
  have hdiff : G_diff (G_LGroup.mul q.1 q.2) (G_LGroup.mul p.1 p.2) =
      G_LGroup.mul (G_diff q.1 p.1) (G_diff q.2 p.2) := by
    apply Prod.ext
    · apply F.ext; intro n
      change (q.1.1.val n + q.2.1.val n) + -(p.1.1.val n + p.2.1.val n) =
        (q.1.1.val n + -p.1.1.val n) + (q.2.1.val n + -p.2.1.val n)
      omega
    · apply F.ext; intro n
      change (q.1.2.val n + q.2.2.val n) + -(p.1.2.val n + p.2.2.val n) =
        (q.1.2.val n + -p.1.2.val n) + (q.2.2.val n + -p.2.2.val n)
      omega
  rw [hdiff]
  exact U_add hq1 hq2

theorem G_continuous_inv :
    Continuous GTop GTop G_LGroup.inv := by
  intro W hW x hx
  obtain ⟨k, hk⟩ := hW (G_LGroup.inv x) hx
  refine ⟨k, fun y hy => ?_⟩
  apply hk
  have hdiff : G_diff (G_LGroup.inv y) (G_LGroup.inv x) = G_LGroup.inv (G_diff y x) := by
    apply Prod.ext
    · apply F.ext; intro n
      change -y.1.val n + -(-x.1.val n) = -(y.1.val n + -x.1.val n)
      omega
    · apply F.ext; intro n
      change -y.2.val n + -(-x.2.val n) = -(y.2.val n + -x.2.val n)
      omega
  rw [hdiff]
  exact U_neg hy

/-- Joint continuity of `sup` on `G`: for `p = (x, y)`, choose `m ≥ k` above the
    supports of `x` and `y`. For `q.1 ∈ x + U_m` and `q.2 ∈ y + U_m`:
    - on `n < m`, `q.1` agrees with `x` and `q.2` agrees with `y`, so `sup` agrees;
    - on `n ≥ m`, `x = y = 0` and `q.1`, `q.2` are diagonal, so `sup` is diagonal. -/
theorem G_continuous_sup :
    Continuous (ProdTopology GTop GTop) GTop (fun p => G_LGroup.sup p.1 p.2) := by
  intro W hW p hp
  obtain ⟨k, hk⟩ := hW (G_LGroup.sup p.1 p.2) hp
  obtain ⟨N1, hN1⟩ := p.1.1.property
  obtain ⟨N2, hN2⟩ := p.1.2.property
  obtain ⟨N3, hN3⟩ := p.2.1.property
  obtain ⟨N4, hN4⟩ := p.2.2.property
  let m := max k (max (max N1 N2) (max N3 N4))
  have hkm : k ≤ m := Nat.le_max_left _ _
  have hN1m : N1 ≤ m := by omega
  have hN2m : N2 ≤ m := by omega
  have hN3m : N3 ≤ m := by omega
  have hN4m : N4 ≤ m := by omega
  refine ⟨fun x => U m (G_diff x p.1), fun y => U m (G_diff y p.2),
    isOpen_coset p.1 m, isOpen_coset p.2 m,
    U_diff_self m p.1, U_diff_self m p.2,
    fun q hq1 hq2 => ?_⟩
  apply hk
  apply U_mono hkm
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 := hq1.1 n hn
    have h2 := hq2.1 n hn
    change max (q.1.1.val n) (q.2.1.val n) + -max (p.1.1.val n) (p.2.1.val n) = 0 ∧
           max (q.1.2.val n) (q.2.2.val n) + -max (p.1.2.val n) (p.2.2.val n) = 0
    have hq11 : q.1.1.val n + -p.1.1.val n = 0 := h1.1
    have hq12 : q.1.2.val n + -p.1.2.val n = 0 := h1.2
    have hq21 : q.2.1.val n + -p.2.1.val n = 0 := h2.1
    have hq22 : q.2.2.val n + -p.2.2.val n = 0 := h2.2
    omega
  · have hp11 : p.1.1.val n = 0 := hN1 n (Nat.le_trans hN1m hn)
    have hp12 : p.1.2.val n = 0 := hN2 n (Nat.le_trans hN2m hn)
    have hp21 : p.2.1.val n = 0 := hN3 n (Nat.le_trans hN3m hn)
    have hp22 : p.2.2.val n = 0 := hN4 n (Nat.le_trans hN4m hn)
    have h1 := hq1.2 n hn
    have h2 := hq2.2 n hn
    change max (q.1.1.val n) (q.2.1.val n) + -max (p.1.1.val n) (p.2.1.val n) =
           max (q.1.2.val n) (q.2.2.val n) + -max (p.1.2.val n) (p.2.2.val n)
    have hq1d : q.1.1.val n + -p.1.1.val n = q.1.2.val n + -p.1.2.val n := h1
    have hq2d : q.2.1.val n + -p.2.1.val n = q.2.2.val n + -p.2.2.val n := h2
    omega

/-- Joint continuity of `inf` on `G`, by the same finite-support argument. -/
theorem G_continuous_inf :
    Continuous (ProdTopology GTop GTop) GTop (fun p => G_LGroup.inf p.1 p.2) := by
  intro W hW p hp
  obtain ⟨k, hk⟩ := hW (G_LGroup.inf p.1 p.2) hp
  obtain ⟨N1, hN1⟩ := p.1.1.property
  obtain ⟨N2, hN2⟩ := p.1.2.property
  obtain ⟨N3, hN3⟩ := p.2.1.property
  obtain ⟨N4, hN4⟩ := p.2.2.property
  let m := max k (max (max N1 N2) (max N3 N4))
  have hkm : k ≤ m := Nat.le_max_left _ _
  have hN1m : N1 ≤ m := by omega
  have hN2m : N2 ≤ m := by omega
  have hN3m : N3 ≤ m := by omega
  have hN4m : N4 ≤ m := by omega
  refine ⟨fun x => U m (G_diff x p.1), fun y => U m (G_diff y p.2),
    isOpen_coset p.1 m, isOpen_coset p.2 m,
    U_diff_self m p.1, U_diff_self m p.2,
    fun q hq1 hq2 => ?_⟩
  apply hk
  apply U_mono hkm
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h1 := hq1.1 n hn
    have h2 := hq2.1 n hn
    change min (q.1.1.val n) (q.2.1.val n) + -min (p.1.1.val n) (p.2.1.val n) = 0 ∧
           min (q.1.2.val n) (q.2.2.val n) + -min (p.1.2.val n) (p.2.2.val n) = 0
    have hq11 : q.1.1.val n + -p.1.1.val n = 0 := h1.1
    have hq12 : q.1.2.val n + -p.1.2.val n = 0 := h1.2
    have hq21 : q.2.1.val n + -p.2.1.val n = 0 := h2.1
    have hq22 : q.2.2.val n + -p.2.2.val n = 0 := h2.2
    omega
  · have hp11 : p.1.1.val n = 0 := hN1 n (Nat.le_trans hN1m hn)
    have hp12 : p.1.2.val n = 0 := hN2 n (Nat.le_trans hN2m hn)
    have hp21 : p.2.1.val n = 0 := hN3 n (Nat.le_trans hN3m hn)
    have hp22 : p.2.2.val n = 0 := hN4 n (Nat.le_trans hN4m hn)
    have h1 := hq1.2 n hn
    have h2 := hq2.2 n hn
    change min (q.1.1.val n) (q.2.1.val n) + -min (p.1.1.val n) (p.2.1.val n) =
           min (q.1.2.val n) (q.2.2.val n) + -min (p.1.2.val n) (p.2.2.val n)
    have hq1d : q.1.1.val n + -p.1.1.val n = q.1.2.val n + -p.1.2.val n := h1
    have hq2d : q.2.1.val n + -p.2.1.val n = q.2.2.val n + -p.2.2.val n := h2
    omega

/-- The complete tl-group structure on `G`. -/
def G_TLGroup : TLGroup G :=
  { G_LGroup with
    top := GTop
    continuous_mul := G_continuous_mul
    continuous_inv := G_continuous_inv
    continuous_sup := G_continuous_sup
    continuous_inf := G_continuous_inf }

/-- `GTop` is Hausdorff. -/
theorem G_hausdorff : IsHausdorff GTop := by
  intro x y hxy
  have hdiff_ne : ∃ n, x.1.val n ≠ y.1.val n ∨ x.2.val n ≠ y.2.val n := by
    apply Classical.byContradiction
    intro hall
    apply hxy
    apply Prod.ext
    · apply F.ext; intro n
      apply Classical.byContradiction
      intro hne
      exact hall ⟨n, Or.inl hne⟩
    · apply F.ext; intro n
      apply Classical.byContradiction
      intro hne
      exact hall ⟨n, Or.inr hne⟩
  obtain ⟨n, hn⟩ := hdiff_ne
  refine ⟨fun z => U (n + 1) (G_diff z x), fun z => U (n + 1) (G_diff z y),
    isOpen_coset x (n + 1), isOpen_coset y (n + 1),
    U_diff_self (n + 1) x, U_diff_self (n + 1) y,
    fun z ⟨hzx, hzy⟩ => ?_⟩
  have hzxn := hzx.1 n (Nat.lt_succ_self n)
  have hzyn := hzy.1 n (Nat.lt_succ_self n)
  have h1 : z.1.val n + -x.1.val n = 0 := hzxn.1
  have h2 : z.2.val n + -x.2.val n = 0 := hzxn.2
  have h3 : z.1.val n + -y.1.val n = 0 := hzyn.1
  have h4 : z.2.val n + -y.2.val n = 0 := hzyn.2
  cases hn with
  | inl h => omega
  | inr h => omega

/-- The partial order relation `{(x, y) | x ≤ y}` is closed in `G × G`. -/
theorem G_closed_order :
    IsClosed (ProdTopology GTop GTop) (fun p => G_TLGroup.le p.1 p.2) := by
  intro p hp
  have hnotle : ∃ n, ¬ (p.1.1.val n ≤ p.2.1.val n) ∨ ¬ (p.1.2.val n ≤ p.2.2.val n) := by
    apply Classical.byContradiction
    intro hall
    apply hp
    constructor
    · intro n
      apply Classical.byContradiction
      intro hne
      exact hall ⟨n, Or.inl hne⟩
    · intro n
      apply Classical.byContradiction
      intro hne
      exact hall ⟨n, Or.inr hne⟩
  obtain ⟨n, hn⟩ := hnotle
  refine ⟨fun x => U (n + 1) (G_diff x p.1), fun y => U (n + 1) (G_diff y p.2),
    isOpen_coset p.1 (n + 1), isOpen_coset p.2 (n + 1),
    U_diff_self (n + 1) p.1, U_diff_self (n + 1) p.2,
    fun q hq1 hq2 hle => ?_⟩
  have h1 := hq1.1 n (Nat.lt_succ_self n)
  have h2 := hq2.1 n (Nat.lt_succ_self n)
  have hq11 : q.1.1.val n + -p.1.1.val n = 0 := h1.1
  have hq12 : q.1.2.val n + -p.1.2.val n = 0 := h1.2
  have hq21 : q.2.1.val n + -p.2.1.val n = 0 := h2.1
  have hq22 : q.2.2.val n + -p.2.2.val n = 0 := h2.2
  have hle1 : q.1.1.val n ≤ q.2.1.val n := hle.1 n
  have hle2 : q.1.2.val n ≤ q.2.2.val n := hle.2 n
  cases hn with
  | inl h => omega
  | inr h => omega


/-! ## 4. The Two Closed Normal tl-Subgroups `A = F × {0}` and `B = {0} × F` -/

def A_sub : ClosedNormalTLSubgroup G G_TLGroup where
  mem x := x.2 = F.zero
  one_mem := rfl
  mul_mem a b ha hb := by
    change F.add a.2 b.2 = F.zero
    rw [ha, hb]
    exact F_LGroup.one_mul F.zero
  inv_mem a ha := by
    change F.neg a.2 = F.zero
    rw [ha]
    exact F.ext fun _ => rfl
  sup_mem a b ha hb := by
    change F.sup a.2 b.2 = F.zero
    rw [ha, hb]
    exact F.ext fun _ => rfl
  inf_mem a b ha hb := by
    change F.inf a.2 b.2 = F.zero
    rw [ha, hb]
    exact F.ext fun _ => rfl
  normal g h hh := by
    change F.add (F.add g.2 h.2) (F.neg g.2) = F.zero
    rw [hh]
    apply F.ext; intro n
    change (g.2.val n + 0) + -g.2.val n = 0
    omega
  closed x hx := by
    have hne : ∃ n, x.2.val n ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hx
      apply F.ext; intro n
      apply Classical.byContradiction
      intro h0
      exact hall ⟨n, h0⟩
    obtain ⟨n, hn⟩ := hne
    refine ⟨n + 1, fun y hy hyA => ?_⟩
    have hyn := hy.1 n (Nat.lt_succ_self n)
    have hy2 : y.2.val n + -x.2.val n = 0 := hyn.2
    have hy0 : y.2.val n = 0 := by rw [hyA]; rfl
    omega

def B_sub : ClosedNormalTLSubgroup G G_TLGroup where
  mem x := x.1 = F.zero
  one_mem := rfl
  mul_mem a b ha hb := by
    change F.add a.1 b.1 = F.zero
    rw [ha, hb]
    exact F_LGroup.one_mul F.zero
  inv_mem a ha := by
    change F.neg a.1 = F.zero
    rw [ha]
    exact F.ext fun _ => rfl
  sup_mem a b ha hb := by
    change F.sup a.1 b.1 = F.zero
    rw [ha, hb]
    exact F.ext fun _ => rfl
  inf_mem a b ha hb := by
    change F.inf a.1 b.1 = F.zero
    rw [ha, hb]
    exact F.ext fun _ => rfl
  normal g h hh := by
    change F.add (F.add g.1 h.1) (F.neg g.1) = F.zero
    rw [hh]
    apply F.ext; intro n
    change (g.1.val n + 0) + -g.1.val n = 0
    omega
  closed x hx := by
    have hne : ∃ n, x.1.val n ≠ 0 := by
      apply Classical.byContradiction
      intro hall
      apply hx
      apply F.ext; intro n
      apply Classical.byContradiction
      intro h0
      exact hall ⟨n, h0⟩
    obtain ⟨n, hn⟩ := hne
    refine ⟨n + 1, fun y hy hyB => ?_⟩
    have hyn := hy.1 n (Nat.lt_succ_self n)
    have hy1 : y.1.val n + -x.1.val n = 0 := hyn.1
    have hy0 : y.1.val n = 0 := by rw [hyB]; rfl
    omega

/-- `G` is l-isomorphic to the direct sum `A ⊕ B`. -/
def G_lgroup_iso_direct_sum :
    LGroupIso (DirectSumLGroup (SubTLGroup A_sub).toLGroup (SubTLGroup B_sub).toLGroup)
              G_TLGroup.toLGroup where
  toFun p := (p.1.val.1, p.2.val.2)
  invFun g := (⟨(g.1, F.zero), rfl⟩, ⟨(F.zero, g.2), rfl⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      exact Prod.ext rfl p.1.property.symm
    · apply Subtype.ext
      dsimp only
      exact Prod.ext p.2.property.symm rfl
  right_inv _ := rfl
  map_mul _ _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl


/-! ## 5. Topological Obstruction: `A × B` is Discrete, `G` is Not Discrete -/

/-- Every singleton in `A` is open in the subspace topology. -/
theorem A_discrete (a : { x : G // A_sub.mem x }) :
    (SubTLGroup A_sub).top.IsOpen (fun y => y = a) := by
  refine ⟨fun z => U 0 (G_diff z a.val), isOpen_coset a.val 0, fun y => ?_⟩
  constructor
  · intro hy
    dsimp only at hy ⊢
    rw [hy]
    exact U_diff_self 0 a.val
  · intro hy
    apply Subtype.ext
    apply Prod.ext
    · apply F.ext; intro n
      have hd := hy.2 n (Nat.zero_le n)
      have ha2 : a.val.2.val n = 0 := by rw [a.property]; rfl
      have hy2 : y.val.2.val n = 0 := by rw [y.property]; rfl
      have hdiff : y.val.1.val n + -a.val.1.val n = y.val.2.val n + -a.val.2.val n := hd
      omega
    · rw [y.property, a.property]

/-- Every singleton in `B` is open in the subspace topology. -/
theorem B_discrete (b : { x : G // B_sub.mem x }) :
    (SubTLGroup B_sub).top.IsOpen (fun y => y = b) := by
  refine ⟨fun z => U 0 (G_diff z b.val), isOpen_coset b.val 0, fun y => ?_⟩
  constructor
  · intro hy
    dsimp only at hy ⊢
    rw [hy]
    exact U_diff_self 0 b.val
  · intro hy
    apply Subtype.ext
    apply Prod.ext
    · rw [y.property, b.property]
    · apply F.ext; intro n
      have hd := hy.2 n (Nat.zero_le n)
      have hb1 : b.val.1.val n = 0 := by rw [b.property]; rfl
      have hy1 : y.val.1.val n = 0 := by rw [y.property]; rfl
      have hdiff : y.val.1.val n + -b.val.1.val n = y.val.2.val n + -b.val.2.val n := hd
      omega

/-- Every singleton in `A × B` is open in the product topology. -/
theorem prod_discrete (p : { x : G // A_sub.mem x } × { x : G // B_sub.mem x }) :
    (ProdTopology (SubTLGroup A_sub).top (SubTLGroup B_sub).top).IsOpen (fun q => q = p) := by
  intro q hq
  refine ⟨fun a => a = p.1, fun b => b = p.2, A_discrete p.1, B_discrete p.2,
    by rw [hq], by rw [hq], fun r hr1 hr2 => Prod.ext hr1 hr2⟩

/-- `G` is NOT discrete: the singleton `{(0, 0)}` is not open in `GTop`. -/
theorem G_not_discrete : ¬ GTop.IsOpen (fun x => x = G_TLGroup.one) := by
  intro hopen
  obtain ⟨k, hk⟩ := hopen G_TLGroup.one rfl
  let delta : G := (F.basis k, F.basis k)
  have hU : U k (G_diff delta G_TLGroup.one) := by
    refine ⟨fun n hn => ?_, fun n _ => ?_⟩
    · have hne : n ≠ k := by omega
      change (if n = k then (1 : Int) else 0) + -(0 : Int) = 0 ∧
             (if n = k then (1 : Int) else 0) + -(0 : Int) = 0
      simp [hne]
    · rfl
  have heq : delta = G_TLGroup.one := hk delta hU
  have h1 : (delta.1.val k) = (G_TLGroup.one.1.val k) := by rw [heq]
  change (if k = k then (1 : Int) else 0) = 0 at h1
  simp at h1

/-- There is NO homeomorphism between `A × B` (with the product topology) and `G`. -/
theorem no_homeomorphism :
    ¬ Nonempty (Homeomorphism
        (ProdTopology (SubTLGroup A_sub).top (SubTLGroup B_sub).top)
        G_TLGroup.top) := by
  rintro ⟨h⟩
  let p0 := h.invFun G_TLGroup.one
  have hopen_p0 :
      (ProdTopology (SubTLGroup A_sub).top (SubTLGroup B_sub).top).IsOpen (fun q => q = p0) :=
    prod_discrete p0
  have hpre : G_TLGroup.top.IsOpen (fun x => h.invFun x = p0) :=
    h.continuous_invFun (fun q => q = p0) hopen_p0
  apply G_not_discrete
  have heq_pred : (fun x => x = G_TLGroup.one) = (fun x => h.invFun x = p0) := by
    funext x
    apply propext
    constructor
    · intro hx; rw [hx]
    · intro hx
      have := congrArg h.toFun hx
      rw [h.right_inv x, h.right_inv G_TLGroup.one] at this
      exact this
  rw [heq_pred]
  exact hpre


/-! ## 6. Main Theorem: Disproof of Problem 1.47 -/

/-- Disproof of Problem 1.47 (arXiv:0906.2621, V. I. Pshenichnov):
    There exists a Hausdorff tl-group `G` (with closed partial order) containing
    two closed normal tl-subgroups `A` and `B` such that `G` is l-isomorphic to
    their direct sum `A ⊕ B`, yet `G` is not homeomorphic—and hence not
    topologically isomorphic—to their topological direct sum `A ⊕ B`. -/
theorem problem_1_47_disproved :
    ∃ (G : Type) (TG : TLGroup G) (A B : ClosedNormalTLSubgroup G TG),
      IsHausdorff TG.top ∧
      IsClosed (ProdTopology TG.top TG.top) (fun p => TG.le p.1 p.2) ∧
      Nonempty (LGroupIso (DirectSumLGroup (SubTLGroup A).toLGroup (SubTLGroup B).toLGroup)
                          TG.toLGroup) ∧
      ¬ Nonempty (Homeomorphism (ProdTopology (SubTLGroup A).top (SubTLGroup B).top)
                                TG.top) :=
  ⟨G, G_TLGroup, A_sub, B_sub,
   G_hausdorff, G_closed_order,
   ⟨G_lgroup_iso_direct_sum⟩,
   no_homeomorphism⟩

/-- Corollary: `G` is not topologically l-isomorphic to `A ⊕ B` (with product topology). -/
def DirectSumTLGroup (TA : TLGroup A) (TB : TLGroup B) : TLGroup (A × B) :=
  { DirectSumLGroup TA.toLGroup TB.toLGroup with
    top := ProdTopology TA.top TB.top
    continuous_mul := by
      intro W hW p hp
      obtain ⟨U1, U2, hU1, hU2, hp1, hp2, hsub⟩ := hW (TA.mul p.1.1 p.2.1, TB.mul p.1.2 p.2.2) hp
      have hm1 := TA.continuous_mul U1 hU1 (p.1.1, p.2.1) hp1
      have hm2 := TB.continuous_mul U2 hU2 (p.1.2, p.2.2) hp2
      obtain ⟨A1, A2, hA1, hA2, hpA1, hpA2, hsubA⟩ := hm1
      obtain ⟨B1, B2, hB1, hB2, hpB1, hpB2, hsubB⟩ := hm2
      refine ⟨fun x => A1 x.1 ∧ B1 x.2, fun y => A2 y.1 ∧ B2 y.2, ?_, ?_,
        ⟨hpA1, hpB1⟩, ⟨hpA2, hpB2⟩, fun q hq1 hq2 => ?_⟩
      · intro x hx
        exact ⟨A1, B1, hA1, hB1, hx.1, hx.2, fun r hr1 hr2 => ⟨hr1, hr2⟩⟩
      · intro y hy
        exact ⟨A2, B2, hA2, hB2, hy.1, hy.2, fun r hr1 hr2 => ⟨hr1, hr2⟩⟩
      · exact hsub _ (hsubA (q.1.1, q.2.1) hq1.1 hq2.1) (hsubB (q.1.2, q.2.2) hq1.2 hq2.2)
    continuous_inv := by
      intro W hW p hp
      obtain ⟨U1, U2, hU1, hU2, hp1, hp2, hsub⟩ := hW (TA.inv p.1, TB.inv p.2) hp
      exact ⟨fun x => U1 (TA.inv x), fun y => U2 (TB.inv y),
        TA.continuous_inv U1 hU1, TB.continuous_inv U2 hU2,
        hp1, hp2, fun q hq1 hq2 => hsub (TA.inv q.1, TB.inv q.2) hq1 hq2⟩
    continuous_sup := by
      intro W hW p hp
      obtain ⟨U1, U2, hU1, hU2, hp1, hp2, hsub⟩ := hW (TA.sup p.1.1 p.2.1, TB.sup p.1.2 p.2.2) hp
      have hm1 := TA.continuous_sup U1 hU1 (p.1.1, p.2.1) hp1
      have hm2 := TB.continuous_sup U2 hU2 (p.1.2, p.2.2) hp2
      obtain ⟨A1, A2, hA1, hA2, hpA1, hpA2, hsubA⟩ := hm1
      obtain ⟨B1, B2, hB1, hB2, hpB1, hpB2, hsubB⟩ := hm2
      refine ⟨fun x => A1 x.1 ∧ B1 x.2, fun y => A2 y.1 ∧ B2 y.2, ?_, ?_,
        ⟨hpA1, hpB1⟩, ⟨hpA2, hpB2⟩, fun q hq1 hq2 => ?_⟩
      · intro x hx
        exact ⟨A1, B1, hA1, hB1, hx.1, hx.2, fun r hr1 hr2 => ⟨hr1, hr2⟩⟩
      · intro y hy
        exact ⟨A2, B2, hA2, hB2, hy.1, hy.2, fun r hr1 hr2 => ⟨hr1, hr2⟩⟩
      · exact hsub _ (hsubA (q.1.1, q.2.1) hq1.1 hq2.1) (hsubB (q.1.2, q.2.2) hq1.2 hq2.2)
    continuous_inf := by
      intro W hW p hp
      obtain ⟨U1, U2, hU1, hU2, hp1, hp2, hsub⟩ := hW (TA.inf p.1.1 p.2.1, TB.inf p.1.2 p.2.2) hp
      have hm1 := TA.continuous_inf U1 hU1 (p.1.1, p.2.1) hp1
      have hm2 := TB.continuous_inf U2 hU2 (p.1.2, p.2.2) hp2
      obtain ⟨A1, A2, hA1, hA2, hpA1, hpA2, hsubA⟩ := hm1
      obtain ⟨B1, B2, hB1, hB2, hpB1, hpB2, hsubB⟩ := hm2
      refine ⟨fun x => A1 x.1 ∧ B1 x.2, fun y => A2 y.1 ∧ B2 y.2, ?_, ?_,
        ⟨hpA1, hpB1⟩, ⟨hpA2, hpB2⟩, fun q hq1 hq2 => ?_⟩
      · intro x hx
        exact ⟨A1, B1, hA1, hB1, hx.1, hx.2, fun r hr1 hr2 => ⟨hr1, hr2⟩⟩
      · intro y hy
        exact ⟨A2, B2, hA2, hB2, hy.1, hy.2, fun r hr1 hr2 => ⟨hr1, hr2⟩⟩
      · exact hsub _ (hsubA (q.1.1, q.2.1) hq1.1 hq2.1) (hsubB (q.1.2, q.2.2) hq1.2 hq2.2) }

theorem no_top_lgroup_iso :
    ¬ Nonempty (TopLGroupIso (DirectSumTLGroup (SubTLGroup A_sub) (SubTLGroup B_sub)) G_TLGroup) := by
  rintro ⟨iso⟩
  exact no_homeomorphism ⟨iso.homeo⟩

end Problem147

#print axioms Problem147.problem_1_47_disproved
#print axioms Problem147.no_top_lgroup_iso
