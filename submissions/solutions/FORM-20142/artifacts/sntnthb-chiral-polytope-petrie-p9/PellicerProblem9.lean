/-!
# Resolution of Pellicer (2012) Problem 9

We resolve **Problem 9** of Daniel Pellicer, *"Developments and open problems on chiral
polytopes"*, *Ars Mathematica Contemporanea* **5** (2012), no. 2, pp. 333–354 (p. 341):

> **Problem 9.** *Is there a chiral polytope whose left Petrie paths are polygons,
> but whose right Petrie paths are not?*

We answer **YES** unconditionally by constructing an explicit finite abstract chiral
4-polytope `K` of Schläfli type `{4, 4, 3}` (48 faces: 1 minimum face, 5 vertices,
20 edges, 15 2-faces, 6 facets, 1 maximum face; 240 flags; full automorphism group
isomorphic to `S_5` of order 120) and proving from first principles in standalone
`Init`-only Lean 4:

1. `K` is an abstract 4-polytope (partial order, bounded with rank `-1..4`, every
   maximal chain has length 6, exact diamond condition for all rank-difference-2
   intervals, and full strong flag-connectivity).
2. `K` is chiral: its full poset automorphism group `PosetAut` partitions the 240 flags
   into two orbits of size 120 such that every pair of adjacent flags lies in opposite
   orbits (proved for ALL order-preserving bijections of `K`).
3. Every left Petrie path of `K` (induced by `r₃ r₂ r₁ r₀` on the base flag orbit)
   is a 4-gon (an abstract 2-polytope / simple 4-cycle: 4 distinct vertices, 4 distinct
   edges, every vertex incident to exactly 2 edges of the path, every edge incident to
   exactly 2 vertices of the path, connected; moreover the left Petrie scheme is acoptic).
4. No right Petrie path of `K` (induced by `r₃ r₂ r₀ r₁` on the base flag orbit)
   is a polygon: every right Petrie path has 3 distinct vertices and 6 distinct edges,
   and every vertex in the path is incident to 4 pairwise distinct edges of the path,
   violating the polygon degree-2 condition (and `|V| = 3 ≠ 6 = |E|`).
-/

namespace PellicerProblem9

/-! ## Section 0: Structurally Recursive Depth-8 Kernel Quantifiers over `Fin n` -/

/-- Structurally recursive binary-splitting universal checker on `[lo, lo + 2^k)`. -/
def allPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | k + 1, lo => allPow2 p k lo && allPow2 p k (lo + 2 ^ k)

theorem allPow2_sound (p : Nat → Bool) :
    ∀ (k lo : Nat), allPow2 p k lo = true → ∀ x, lo ≤ x → x < lo + 2 ^ k → p x = true := by
  intro k
  induction k with
  | zero =>
    intro lo h x hx1 hx2
    have hx : x = lo := by omega
    subst hx
    exact h
  | succ k ih =>
    intro lo h x hx1 hx2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x hx1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

/-- Structurally recursive binary-splitting existential checker on `[lo, lo + 2^k)`. -/
def anyPow2 (p : Nat → Bool) : Nat → Nat → Bool
  | 0, lo => p lo
  | k + 1, lo => anyPow2 p k lo || anyPow2 p k (lo + 2 ^ k)

theorem anyPow2_sound (p : Nat → Bool) :
    ∀ (k lo : Nat), anyPow2 p k lo = true → ∃ x, lo ≤ x ∧ x < lo + 2 ^ k ∧ p x = true := by
  intro k
  induction k with
  | zero =>
    intro lo h
    exact ⟨lo, Nat.le_refl _, by omega, h⟩
  | succ k ih =>
    intro lo h
    simp only [anyPow2, Bool.or_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    rcases h with hl | hr
    · rcases ih lo hl with ⟨x, hx1, hx2, hpx⟩
      exact ⟨x, hx1, by omega, hpx⟩
    · rcases ih (lo + 2 ^ k) hr with ⟨x, hx1, hx2, hpx⟩
      exact ⟨x, by omega, by omega, hpx⟩

theorem forall_fin240 (p : Fin 240 → Bool)
    (h : allPow2 (fun k => if hk : k < 240 then p ⟨k, hk⟩ else true) 8 0 = true) :
    ∀ x : Fin 240, p x = true := by
  intro x
  have hx := allPow2_sound _ 8 0 h x.val (Nat.zero_le _) (by have := x.isLt; omega)
  simpa [x.isLt] using hx

theorem exists_fin240 (p : Fin 240 → Bool)
    (h : anyPow2 (fun k => if hk : k < 240 then p ⟨k, hk⟩ else false) 8 0 = true) :
    ∃ x : Fin 240, p x = true := by
  rcases anyPow2_sound _ 8 0 h with ⟨k, _, _, hpk⟩
  by_cases hk : k < 240
  · simp [hk] at hpk
    exact ⟨⟨k, hk⟩, hpk⟩
  · simp [hk] at hpk

/-! ## Section 1: Explicit Incidence Structure of the 48-Face Poset `K` -/

def veBits (x : Fin 5) : Nat :=
  match x.val with
  | 0 => 255
  | 1 => 16320
  | 2 => 256040
  | 3 => 954898
  | _ => 869637

def efBits (x : Fin 20) : Nat :=
  match x.val with
  | 0 => 97
  | 1 => 546
  | 2 => 268
  | 3 => 1282
  | 4 => 2068
  | 5 => 2177
  | 6 => 1104
  | 7 => 648
  | 8 => 4256
  | 9 => 9248
  | 10 => 16656
  | 11 => 8960
  | 12 => 18440
  | 13 => 6208
  | 14 => 8324
  | 15 => 5124
  | 16 => 16450
  | 17 => 16897
  | 18 => 8209
  | _ => 4106

def fcBits (x : Fin 15) : Nat :=
  match x.val with
  | 0 => 33
  | 1 => 10
  | 2 => 20
  | 3 => 24
  | 4 => 36
  | 5 => 3
  | 6 => 34
  | 7 => 17
  | 8 => 12
  | 9 => 9
  | 10 => 6
  | 11 => 48
  | 12 => 18
  | 13 => 5
  | _ => 40

def vfBits (x : Fin 5) : Nat :=
  match x.val with
  | 0 => 4095
  | 1 => 32760
  | 2 => 32711
  | 3 => 32319
  | _ => 29183

def ecBits (x : Fin 20) : Nat :=
  match x.val with
  | 0 => 35
  | 1 => 11
  | 2 => 28
  | 3 => 14
  | 4 => 52
  | 5 => 49
  | 6 => 38
  | 7 => 25
  | 8 => 19
  | 9 => 7
  | 10 => 44
  | 11 => 13
  | 12 => 56
  | 13 => 50
  | 14 => 21
  | 15 => 22
  | 16 => 42
  | 17 => 41
  | 18 => 37
  | _ => 26

def ve (v : Fin 5) (e : Fin 20) : Bool := (veBits v).testBit e.val
def ef (e : Fin 20) (f : Fin 15) : Bool := (efBits e).testBit f.val
def fc (f : Fin 15) (c : Fin 6) : Bool := (fcBits f).testBit c.val
def vf (v : Fin 5) (f : Fin 15) : Bool := (vfBits v).testBit f.val
def ec (e : Fin 20) (c : Fin 6) : Bool := (ecBits e).testBit c.val
def vc (_ : Fin 5) (_ : Fin 6) : Bool := true

/-- The 48 faces of the abstract 4-polytope `K`. -/
inductive Face where
  | bot : Face
  | v   : Fin 5  → Face
  | e   : Fin 20 → Face
  | f   : Fin 15 → Face
  | c   : Fin 6  → Face
  | top : Face
  deriving DecidableEq

/-- Rank function `rank : Face → Int` with values in `{-1, 0, 1, 2, 3, 4}`. -/
def Face.rank : Face → Int
  | .bot => -1
  | .v _ => 0
  | .e _ => 1
  | .f _ => 2
  | .c _ => 3
  | .top => 4

/-- Partial order `≤` on `Face`. -/
def Face.leq : Face → Face → Bool
  | .bot, _      => true
  | _,    .top   => true
  | .v a, .v b   => a == b
  | .e a, .e b   => a == b
  | .f a, .f b   => a == b
  | .c a, .c b   => a == b
  | .v a, .e b   => ve a b
  | .v a, .f b   => vf a b
  | .v a, .c b   => vc a b
  | .e a, .f b   => ef a b
  | .e a, .c b   => ec a b
  | .f a, .c b   => fc a b
  | _,    _      => false

/-- Strict order `<` on `Face`. -/
def Face.lt (x y : Face) : Bool := x.leq y && (x != y)

/-! ## Section 2: Poset Axioms and Diamond Condition -/

theorem leq_refl (x : Face) : x.leq x = true := by
  cases x <;> simp [Face.leq]

theorem leq_antisymm {x y : Face} (hxy : x.leq y = true) (hyx : y.leq x = true) : x = y := by
  cases x <;> cases y <;> simp [Face.leq] at hxy hyx ⊢
  all_goals first | rfl | exact hxy

private theorem trans_vef : ∀ (a : Fin 5) (b : Fin 20) (c : Fin 15),
    ve a b = true → ef b c = true → vf a c = true := by decide

private theorem trans_vec : ∀ (a : Fin 5) (b : Fin 20) (c : Fin 6),
    ve a b = true → ec b c = true → vc a c = true := by decide

private theorem trans_vfc : ∀ (a : Fin 5) (b : Fin 15) (c : Fin 6),
    vf a b = true → fc b c = true → vc a c = true := by decide

private theorem trans_efc : ∀ (a : Fin 20) (b : Fin 15) (c : Fin 6),
    ef a b = true → fc b c = true → ec a c = true := by decide

theorem leq_trans {x y z : Face} (hxy : x.leq y = true) (hyz : y.leq z = true) :
    x.leq z = true := by
  cases x <;> cases y <;> cases z <;> simp [Face.leq] at hxy hyz ⊢
  all_goals first
    | (subst hxy; exact hyz)
    | (subst hyz; exact hxy)
    | exact trans_vef _ _ _ hxy hyz
    | exact trans_vec _ _ _ hxy hyz
    | exact trans_vfc _ _ _ hxy hyz
    | exact trans_efc _ _ _ hxy hyz

theorem leq_rank {x y : Face} (h : x.leq y = true) : x.rank ≤ y.rank := by
  cases x <;> cases y <;> simp [Face.leq, Face.rank] at h ⊢

theorem lt_rank {x y : Face} (h : x.lt y = true) : x.rank < y.rank := by
  cases x <;> cases y <;> simp [Face.lt, Face.leq, Face.rank] at h ⊢

theorem bot_leq (x : Face) : Face.bot.leq x = true := by
  cases x <;> rfl

theorem leq_top (x : Face) : x.leq Face.top = true := by
  cases x <;> rfl

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finList n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

def allFaces : List Face :=
  [.bot] ++ (finList 5).map Face.v ++ (finList 20).map Face.e ++
  (finList 15).map Face.f ++ (finList 6).map Face.c ++ [.top]

theorem mem_finList {n : Nat} (x : Fin n) : x ∈ finList n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    simp [finList]
    by_cases h : x.val < n
    · left
      exact ⟨⟨x.val, h⟩, ih ⟨x.val, h⟩, Fin.ext rfl⟩
    · right
      have hx : x.val = n := Nat.le_antisymm (Nat.lt_succ_iff.mp x.isLt) (Nat.not_lt.mp h)
      exact Fin.ext hx

/-- Every face lies in `allFaces`. -/
theorem mem_allFaces (x : Face) : x ∈ allFaces := by
  cases x <;> simp [allFaces]
  all_goals exact mem_finList _

def betweenList (x z : Face) : List Face :=
  allFaces.filter (fun y => x.lt y && y.lt z)

private theorem betweenList_bot_e (e : Fin 20) :
    (betweenList .bot (.e e)).length = 2 := by
  have : ∀ e : Fin 20, (betweenList .bot (.e e)).length = 2 := by decide
  exact this e

private theorem betweenList_v_f (v : Fin 5) (f : Fin 15) (h : vf v f = true) :
    (betweenList (.v v) (.f f)).length = 2 := by
  have : ∀ (v : Fin 5) (f : Fin 15), vf v f = true → (betweenList (.v v) (.f f)).length = 2 := by
    decide
  exact this v f h

private theorem betweenList_e_c (e : Fin 20) (c : Fin 6) (h : ec e c = true) :
    (betweenList (.e e) (.c c)).length = 2 := by
  have : ∀ (e : Fin 20) (c : Fin 6), ec e c = true → (betweenList (.e e) (.c c)).length = 2 := by
    decide
  exact this e c h

private theorem betweenList_f_top (f : Fin 15) :
    (betweenList (.f f) .top).length = 2 := by
  have : ∀ f : Fin 15, (betweenList (.f f) .top).length = 2 := by decide
  exact this f

/-- **Diamond Condition**: for every incident pair `x ≤ z` with `rank z - rank x = 2`,
    there exist precisely 2 faces strictly between `x` and `z`. -/
theorem diamond_condition {x z : Face} (hxz : x.leq z = true) (hr : z.rank - x.rank = 2) :
    (betweenList x z).length = 2 := by
  cases x <;> cases z <;> simp [Face.rank, Face.leq] at hxz hr
  · exact betweenList_bot_e _
  · exact betweenList_v_f _ _ hxz
  · exact betweenList_e_c _ _ hxz
  · exact betweenList_f_top _

/-! ## Section 3: Flags, Adjacency Involutions `r₀, r₁, r₂, r₃`, and Bijection with `Fin 240` -/

/-- A flag of `K` is a maximal chain `bot < v < e < f < c < top`. -/
structure Flag where
  v   : Fin 5
  e   : Fin 20
  f   : Fin 15
  c   : Fin 6
  hve : ve v e = true
  hef : ef e f = true
  hfc : fc f c = true
  deriving DecidableEq

private def flagVTable : Nat := 0x40404040404040404040404040404040404040404040404040404040404040404040404040404040404040404040404030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202020202010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def flagETable : Nat := 0x1313131313131212121212121010101010100e0e0e0e0e0e0a0a0a0a0a0a0808080808080202020202020000000000001313131313131212121212121111111111110f0f0f0f0f0f0c0c0c0c0c0c0909090909090404040404040101010101011111111111111010101010100f0f0f0f0f0f0e0e0e0e0e0e0d0d0d0d0d0d0b0b0b0b0b0b0505050505050303030303030d0d0d0d0d0d0c0c0c0c0c0c0b0b0b0b0b0b0a0a0a0a0a0a090909090909080808080808070707070707060606060606070707070707060606060606050505050505040404040404030303030303020202020202010101010101000000000000
private def flagFTable : Nat := 0xc0c030301010d0d040400000e0e060601010d0d070702020e0e080804040c0c070705050808030302020606050500000c0c030301010d0d040400000e0e090900000c0c0a0a02020e0e0b0b03030d0d0a0a05050b0b040402020909050501010e0e090900000e0e060601010c0c0a0a02020d0d070702020c0c0b0b06060d0d090908080b0b070700000a0a080801010c0c0b0b06060e0e0b0b03030d0d090908080e0e080804040d0d0a0a05050c0c070705050909070703030a0a060604040909070703030a0a060604040b0b070700000b0b040402020a0a08080101080803030202090905050101060605050000
private def flagCTable : Nat := 0x40104030301020005020500050305010301020004000402050303020502040104000100030204030402050101000500040104030301020005020500050303000500040102010402050305040403020002010100050405020402030001000301050303000500050305010301040102010402020004000402040105040501020003000302050404000500020103020301040105040501050305040403020003000302050303020502020002010100040104000100030004000403020105010502030004000403020105010502050404000500050405020402020103020301030204030402030001000301050101000500
private def adj0Table  : Nat := 0xbfbebdbcbbbab9b8b7b6b5b48988878685847d7c7b7a79784d4c4b4a494841403f3e3d3c11100f0e0d0c050403020100efeeedecebeae9e8e7e6e5e48f8e8d8c8b8a838281807f7e5958575655544746454443421d1c1b1a19180b0a09080706b3b2b1b0afaee3e2e1e0dfdeadacabaaa9a8dddcdbdad9d85f5e5d5c5b5a535251504f4e232221201f1e171615141312777675747372a7a6a5a4a3a271706f6e6d6cd7d6d5d4d3d2a1a09f9e9d9cd1d0cfcecdcc2f2e2d2c2b2a2928272625243b3a393837363534333231306b6a696867669b9a99989796656463626160cbcac9c8c7c6959493929190c5c4c3c2c1c0
private def adj1Table  : Nat := 0xd1d0c9c8dfdedddcd3d2c1c0d7d6c5c4ebeae9e8cfcec7c6e3e2cbcae7e6efeedbdac3c2d5d4edecd9d8e1e0cdcce5e4adaca3a29190a1a09998afaea7a69594b5b4bfbe9f9e9796b3b29b9abdbcb9b8abaa9392a5a4b7b6a9a8b1b09d9cbbba89886f6e67668f8e73726160777665647978717069687f7e83826b6a87867d7c8d8c636275747b7a8b8a81806d6c85844140575633324d4c5d5c373647463b3a4b4a59584f4e3130535235343d3c5f5e3938434251503f3e555445445b5a49480b0a21200f0e171605041b1a1d1c2d2c0100232225240d0c29281110070615142b2a19182f2e03021312272609081f1e
private def adj2Table  : Nat := 0xedeaefebeceee6e4e5e9e7e8e1dfe3dee2e0d8dad9dcdbddd3d5d6d2d7d4cfcdd1ccd0cec8c6c7cbc9cac1c3c4c0c5c2bdbabfbbbcbeb6b4b5b9b7b8afb1b2aeb3b0a9aaa8acadaba5a2a7a3a4a69f9ca19d9ea099979b969a989192909495938b8d8e8a8f8c8785898488867f807e828381787a797c7b7d7472737775766c6e6d706f7167696a666b686260616563645c5a5b5f5d5e5754595556584e504f525153494b4c484d4a4542474344463f3d413c403e3638373a393b3032313433352a2c2b2e2d2f2426252827291f21221e23201b191d181c1a1412131715160e0c0d110f100708060a0b09010304000502
private def adj3Table  : Nat := 0xeeefecedeaebe8e9e6e7e4e5e2e3e0e1dedfdcdddadbd8d9d6d7d4d5d2d3d0d1cecfcccdcacbc8c9c6c7c4c5c2c3c0c1bebfbcbdbabbb8b9b6b7b4b5b2b3b0b1aeafacadaaaba8a9a6a7a4a5a2a3a0a19e9f9c9d9a9b989996979495929390918e8f8c8d8a8b888986878485828380817e7f7c7d7a7b787976777475727370716e6f6c6d6a6b686966676465626360615e5f5c5d5a5b585956575455525350514e4f4c4d4a4b484946474445424340413e3f3c3d3a3b383936373435323330312e2f2c2d2a2b282926272425222320211e1f1c1d1a1b181916171415121310110e0f0c0d0a0b08090607040502030001
private def orbitTable : Nat := 0x282b312a2b24292821342419202b25222a23202121101829292c2b241c2d29222829231a2a312a232d300c1b14131d00292a302b2a25282920352518192a21221811282d2922212820292128292a2d2c2c2524231c292d2c24311a1b1d0a2312182b20231910212a24232b22292c28232029212020111928202518211d2428192b2a2a211120191814092b242328221b212419201c2521282029282b29182a2b2b20282d2a251d2c2c2d2d24252228232928221b23122221291a2c1d151c242522132320281b2d1c141d25241021181915081d282c2d25302a252229231a2b302b222c311b1a1c0b22130d1a15121c01

private def getByte (t : Nat) (i : Nat) : Nat := (t >>> (i * 8)) &&& 255

private theorem flagV_lt (i : Fin 240) : getByte flagVTable i.val < 5 := by
  have h := forall_fin240 (fun i : Fin 240 => decide (getByte flagVTable i.val < 5)) (by decide) i
  exact of_decide_eq_true h

private theorem flagE_lt (i : Fin 240) : getByte flagETable i.val < 20 := by
  have h := forall_fin240 (fun i : Fin 240 => decide (getByte flagETable i.val < 20)) (by decide) i
  exact of_decide_eq_true h

private theorem flagF_lt (i : Fin 240) : getByte flagFTable i.val < 15 := by
  have h := forall_fin240 (fun i : Fin 240 => decide (getByte flagFTable i.val < 15)) (by decide) i
  exact of_decide_eq_true h

private theorem flagC_lt (i : Fin 240) : getByte flagCTable i.val < 6 := by
  have h := forall_fin240 (fun i : Fin 240 => decide (getByte flagCTable i.val < 6)) (by decide) i
  exact of_decide_eq_true h

def flagV (i : Fin 240) : Fin 5  := ⟨getByte flagVTable i.val, flagV_lt i⟩
def flagE (i : Fin 240) : Fin 20 := ⟨getByte flagETable i.val, flagE_lt i⟩
def flagF (i : Fin 240) : Fin 15 := ⟨getByte flagFTable i.val, flagF_lt i⟩
def flagC (i : Fin 240) : Fin 6  := ⟨getByte flagCTable i.val, flagC_lt i⟩

private theorem flag_ve (i : Fin 240) : ve (flagV i) (flagE i) = true :=
  forall_fin240 (fun i : Fin 240 => ve (flagV i) (flagE i)) (by decide) i

private theorem flag_ef (i : Fin 240) : ef (flagE i) (flagF i) = true :=
  forall_fin240 (fun i : Fin 240 => ef (flagE i) (flagF i)) (by decide) i

private theorem flag_fc (i : Fin 240) : fc (flagF i) (flagC i) = true :=
  forall_fin240 (fun i : Fin 240 => fc (flagF i) (flagC i)) (by decide) i

def mkFlag (i : Fin 240) : Flag :=
  ⟨flagV i, flagE i, flagF i, flagC i, flag_ve i, flag_ef i, flag_fc i⟩

/-- Base flag `Φ₀ = (0, 0, 0, 0)`. -/
def baseIdx : Fin 240 := ⟨0, by decide⟩
def baseFlag : Flag := mkFlag baseIdx

private def findFlagPow2 (v : Fin 5) (e : Fin 20) (f : Fin 15) (c : Fin 6) :
    Nat → Nat → Option (Fin 240)
  | 0, lo =>
    if h : lo < 240 then
      let i : Fin 240 := ⟨lo, h⟩
      if flagV i == v && flagE i == e && flagF i == f && flagC i == c then some i else none
    else none
  | k + 1, lo =>
    match findFlagPow2 v e f c k lo with
    | some i => some i
    | none => findFlagPow2 v e f c k (lo + 2 ^ k)

private def findFlagIdx (v : Fin 5) (e : Fin 20) (f : Fin 15) (c : Fin 6) : Option (Fin 240) :=
  findFlagPow2 v e f c 8 0

private theorem findFlagIdx_left (i : Fin 240) :
    findFlagIdx (flagV i) (flagE i) (flagF i) (flagC i) = some i := by
  have h := forall_fin240 (fun i : Fin 240 =>
    findFlagIdx (flagV i) (flagE i) (flagF i) (flagC i) == some i) (by decide) i
  exact beq_iff_eq.mp h

/-- For any `(v, e, f, c)` with `ve v e && ef e f && fc f c`, there is a unique index in `Fin 240`. -/
theorem mkFlag_injective : ∀ i j : Fin 240, mkFlag i = mkFlag j → i = j := by
  intro i j h
  have hv : flagV i = flagV j := congrArg Flag.v h
  have he : flagE i = flagE j := congrArg Flag.e h
  have hf : flagF i = flagF j := congrArg Flag.f h
  have hc : flagC i = flagC j := congrArg Flag.c h
  have h1 := findFlagIdx_left i
  have h2 := findFlagIdx_left j
  rw [hv, he, hf, hc] at h1
  rw [h2] at h1
  exact (Option.some.inj h1).symm

private theorem flag_exists_idx (v : Fin 5) (e : Fin 20) (f : Fin 15) (c : Fin 6)
    (hve : ve v e = true) (hef : ef e f = true) (hfc : fc f c = true) :
    ∃ i : Fin 240, flagV i = v ∧ flagE i = e ∧ flagF i = f ∧ flagC i = c := by
  have hall : ∀ (v : Fin 5) (e : Fin 20) (f : Fin 15) (c : Fin 6),
      ve v e = true → ef e f = true → fc f c = true →
      anyPow2 (fun k => if hk : k < 240 then
        let i : Fin 240 := ⟨k, hk⟩
        flagV i == v && flagE i == e && flagF i == f && flagC i == c
      else false) 8 0 = true := by decide
  rcases exists_fin240
    (fun i : Fin 240 => flagV i == v && flagE i == e && flagF i == f && flagC i == c)
    (hall v e f c hve hef hfc) with ⟨i, hi⟩
  simp [Bool.and_eq_true] at hi
  rcases hi with ⟨⟨⟨hv, he⟩, hf⟩, hc⟩
  exact ⟨i, hv, he, hf, hc⟩

theorem mkFlag_surjective (Φ : Flag) : ∃ i : Fin 240, mkFlag i = Φ := by
  rcases flag_exists_idx Φ.v Φ.e Φ.f Φ.c Φ.hve Φ.hef Φ.hfc with ⟨i, hv, he, hf, hc⟩
  refine ⟨i, ?_⟩
  cases Φ
  simp [mkFlag] at hv he hf hc ⊢
  exact ⟨hv, he, hf, hc⟩

theorem every_v_in_flag (v : Fin 5) : ∃ i : Fin 240, flagV i = v := by
  have h : ∀ v : Fin 5, anyPow2 (fun k => if hk : k < 240 then flagV ⟨k, hk⟩ == v else false) 8 0 = true := by
    decide
  rcases exists_fin240 (fun i : Fin 240 => flagV i == v) (h v) with ⟨i, hi⟩
  exact ⟨i, beq_iff_eq.mp hi⟩

theorem every_e_in_flag (e : Fin 20) : ∃ i : Fin 240, flagE i = e := by
  have h : ∀ e : Fin 20, anyPow2 (fun k => if hk : k < 240 then flagE ⟨k, hk⟩ == e else false) 8 0 = true := by
    decide
  rcases exists_fin240 (fun i : Fin 240 => flagE i == e) (h e) with ⟨i, hi⟩
  exact ⟨i, beq_iff_eq.mp hi⟩

theorem every_f_in_flag (f : Fin 15) : ∃ i : Fin 240, flagF i = f := by
  have h : ∀ f : Fin 15, anyPow2 (fun k => if hk : k < 240 then flagF ⟨k, hk⟩ == f else false) 8 0 = true := by
    decide
  rcases exists_fin240 (fun i : Fin 240 => flagF i == f) (h f) with ⟨i, hi⟩
  exact ⟨i, beq_iff_eq.mp hi⟩

theorem every_c_in_flag (c : Fin 6) : ∃ i : Fin 240, flagC i = c := by
  have h : ∀ c : Fin 6, anyPow2 (fun k => if hk : k < 240 then flagC ⟨k, hk⟩ == c else false) 8 0 = true := by
    decide
  rcases exists_fin240 (fun i : Fin 240 => flagC i == c) (h c) with ⟨i, hi⟩
  exact ⟨i, beq_iff_eq.mp hi⟩

/-- The 4 flag-adjacency involutions `r₀, r₁, r₂, r₃` on `Fin 240`. -/
private def adjTable : Fin 4 → Nat
  | ⟨0, _⟩ => adj0Table
  | ⟨1, _⟩ => adj1Table
  | ⟨2, _⟩ => adj2Table
  | ⟨3, _⟩ => adj3Table

private theorem adj_lt (r : Fin 4) (i : Fin 240) : getByte (adjTable r) i.val < 240 := by
  have hall : ∀ r : Fin 4, allPow2 (fun k => if hk : k < 240 then
      decide (getByte (adjTable r) k < 240) else true) 8 0 = true := by decide
  have h := forall_fin240 (fun i : Fin 240 => decide (getByte (adjTable r) i.val < 240)) (hall r) i
  exact of_decide_eq_true h

def adj (r : Fin 4) (i : Fin 240) : Fin 240 :=
  ⟨getByte (adjTable r) i.val, adj_lt r i⟩

/-- Two flags are `r`-adjacent iff they differ in rank `r` and agree in all other ranks. -/
def isAdj (r : Fin 4) (Φ Ψ : Flag) : Prop :=
  match r.val with
  | 0 => Φ.v ≠ Ψ.v ∧ Φ.e = Ψ.e ∧ Φ.f = Ψ.f ∧ Φ.c = Ψ.c
  | 1 => Φ.v = Ψ.v ∧ Φ.e ≠ Ψ.e ∧ Φ.f = Ψ.f ∧ Φ.c = Ψ.c
  | 2 => Φ.v = Ψ.v ∧ Φ.e = Ψ.e ∧ Φ.f ≠ Ψ.f ∧ Φ.c = Ψ.c
  | _ => Φ.v = Ψ.v ∧ Φ.e = Ψ.e ∧ Φ.f = Ψ.f ∧ Φ.c ≠ Ψ.c

theorem adj_isAdj (r : Fin 4) (i : Fin 240) : isAdj r (mkFlag i) (mkFlag (adj r i)) := by
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 =>
    have h := forall_fin240 (fun i : Fin 240 =>
      (flagV i != flagV (adj ⟨0, by decide⟩ i)) &&
      (flagE i == flagE (adj ⟨0, by decide⟩ i)) &&
      (flagF i == flagF (adj ⟨0, by decide⟩ i)) &&
      (flagC i == flagC (adj ⟨0, by decide⟩ i))) (by decide) i
    simp [Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | 1 =>
    have h := forall_fin240 (fun i : Fin 240 =>
      (flagV i == flagV (adj ⟨1, by decide⟩ i)) &&
      (flagE i != flagE (adj ⟨1, by decide⟩ i)) &&
      (flagF i == flagF (adj ⟨1, by decide⟩ i)) &&
      (flagC i == flagC (adj ⟨1, by decide⟩ i))) (by decide) i
    simp [Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | 2 =>
    have h := forall_fin240 (fun i : Fin 240 =>
      (flagV i == flagV (adj ⟨2, by decide⟩ i)) &&
      (flagE i == flagE (adj ⟨2, by decide⟩ i)) &&
      (flagF i != flagF (adj ⟨2, by decide⟩ i)) &&
      (flagC i == flagC (adj ⟨2, by decide⟩ i))) (by decide) i
    simp [Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  | 3 =>
    have h := forall_fin240 (fun i : Fin 240 =>
      (flagV i == flagV (adj ⟨3, by decide⟩ i)) &&
      (flagE i == flagE (adj ⟨3, by decide⟩ i)) &&
      (flagF i == flagF (adj ⟨3, by decide⟩ i)) &&
      (flagC i != flagC (adj ⟨3, by decide⟩ i))) (by decide) i
    simp [Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem adj_invol (r : Fin 4) (i : Fin 240) : adj r (adj r i) = i := by
  have hall : ∀ r : Fin 4, allPow2 (fun k => if hk : k < 240 then
      adj r (adj r ⟨k, hk⟩) == ⟨k, hk⟩ else true) 8 0 = true := by decide
  have h := forall_fin240 (fun i : Fin 240 => adj r (adj r i) == i) (hall r) i
  exact beq_iff_eq.mp h

private theorem adj0_unique_v (i : Fin 240) (v : Fin 5) (hve : ve v (flagE i) = true) (hne : v ≠ flagV i) :
    v = flagV (adj ⟨0, by decide⟩ i) := by
  have h := forall_fin240 (fun a : Fin 240 =>
    (finList 5).all (fun v => !(ve v (flagE a) && (v != flagV a)) || (v == flagV (adj ⟨0, by decide⟩ a)))) (by decide) i
  rw [List.all_eq_true] at h
  have hv := h v (mem_finList v)
  simp [hve, hne] at hv
  exact hv

private theorem adj1_unique_e (i : Fin 240) (e : Fin 20)
    (hve : ve (flagV i) e = true) (hef : ef e (flagF i) = true) (hne : e ≠ flagE i) :
    e = flagE (adj ⟨1, by decide⟩ i) := by
  have h := forall_fin240 (fun a : Fin 240 =>
    (finList 20).all (fun e => !(ve (flagV a) e && ef e (flagF a) && (e != flagE a)) || (e == flagE (adj ⟨1, by decide⟩ a)))) (by decide) i
  rw [List.all_eq_true] at h
  have he := h e (mem_finList e)
  simp [hve, hef, hne] at he
  exact he

private theorem adj2_unique_f (i : Fin 240) (f : Fin 15)
    (hef : ef (flagE i) f = true) (hfc : fc f (flagC i) = true) (hne : f ≠ flagF i) :
    f = flagF (adj ⟨2, by decide⟩ i) := by
  have h := forall_fin240 (fun a : Fin 240 =>
    (finList 15).all (fun f => !(ef (flagE a) f && fc f (flagC a) && (f != flagF a)) || (f == flagF (adj ⟨2, by decide⟩ a)))) (by decide) i
  rw [List.all_eq_true] at h
  have hf := h f (mem_finList f)
  simp [hef, hfc, hne] at hf
  exact hf

private theorem adj3_unique_c (i : Fin 240) (c : Fin 6) (hfc : fc (flagF i) c = true) (hne : c ≠ flagC i) :
    c = flagC (adj ⟨3, by decide⟩ i) := by
  have h := forall_fin240 (fun a : Fin 240 =>
    (finList 6).all (fun c => !(fc (flagF a) c && (c != flagC a)) || (c == flagC (adj ⟨3, by decide⟩ a)))) (by decide) i
  rw [List.all_eq_true] at h
  have hc := h c (mem_finList c)
  simp [hfc, hne] at hc
  exact hc

/-- Uniqueness of `r`-adjacent flag: if `Ψ` is `r`-adjacent to `mkFlag i`, then `Ψ = mkFlag (adj r i)`. -/
theorem adj_unique {r : Fin 4} {i : Fin 240} {Ψ : Flag} (h : isAdj r (mkFlag i) Ψ) :
    Ψ = mkFlag (adj r i) := by
  have hadj := adj_isAdj r i
  rcases r with ⟨rv, hrv⟩
  match rv with
  | 0 =>
    rcases h with ⟨hv, he, hf, hc⟩
    rcases hadj with ⟨_, he', hf', hc'⟩
    have hv' : Ψ.v = flagV (adj ⟨0, by decide⟩ i) :=
      adj0_unique_v i Ψ.v (by change ve Ψ.v (mkFlag i).e = true; rw [he]; exact Ψ.hve) hv.symm
    cases Ψ
    simp [mkFlag] at hv' he hf hc he' hf' hc' ⊢
    exact ⟨hv', he.symm.trans he', hf.symm.trans hf', hc.symm.trans hc'⟩
  | 1 =>
    rcases h with ⟨hv, he, hf, hc⟩
    rcases hadj with ⟨hv', _, hf', hc'⟩
    have he' : Ψ.e = flagE (adj ⟨1, by decide⟩ i) :=
      adj1_unique_e i Ψ.e
        (by change ve (mkFlag i).v Ψ.e = true; rw [hv]; exact Ψ.hve)
        (by change ef Ψ.e (mkFlag i).f = true; rw [hf]; exact Ψ.hef) he.symm
    cases Ψ
    simp [mkFlag] at hv he' hf hc hv' hf' hc' ⊢
    exact ⟨hv.symm.trans hv', he', hf.symm.trans hf', hc.symm.trans hc'⟩
  | 2 =>
    rcases h with ⟨hv, he, hf, hc⟩
    rcases hadj with ⟨hv', he', _, hc'⟩
    have hf' : Ψ.f = flagF (adj ⟨2, by decide⟩ i) :=
      adj2_unique_f i Ψ.f
        (by change ef (mkFlag i).e Ψ.f = true; rw [he]; exact Ψ.hef)
        (by change fc Ψ.f (mkFlag i).c = true; rw [hc]; exact Ψ.hfc) hf.symm
    cases Ψ
    simp [mkFlag] at hv he hf' hc hv' he' hc' ⊢
    exact ⟨hv.symm.trans hv', he.symm.trans he', hf', hc.symm.trans hc'⟩
  | 3 =>
    rcases h with ⟨hv, he, hf, hc⟩
    rcases hadj with ⟨hv', he', hf', _⟩
    have hc' : Ψ.c = flagC (adj ⟨3, by decide⟩ i) :=
      adj3_unique_c i Ψ.c
        (by change fc (mkFlag i).f Ψ.c = true; rw [hf]; exact Ψ.hfc) hc.symm
    cases Ψ
    simp [mkFlag] at hv he hf hc' hv' he' hf' ⊢
    exact ⟨hv.symm.trans hv', he.symm.trans he', hf.symm.trans hf', hc'⟩

/-! ## Section 4: Full Automorphism Group `PosetAut` and Generators `σ₁, σ₂, σ₃` -/

/-- An automorphism of the abstract polytope `K` is an order-preserving bijection of `Face`. -/
structure PosetAut where
  toFun     : Face → Face
  invFun    : Face → Face
  left_inv  : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_leq   : ∀ x y, (toFun x).leq (toFun y) = x.leq y

def PosetAut.id : PosetAut where
  toFun     := fun x => x
  invFun    := fun x => x
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl
  map_leq   := fun _ _ => rfl

def PosetAut.comp (α β : PosetAut) : PosetAut where
  toFun     := fun x => α.toFun (β.toFun x)
  invFun    := fun x => β.invFun (α.invFun x)
  left_inv  := fun x => by simp [α.left_inv, β.left_inv]
  right_inv := fun x => by simp [α.right_inv, β.right_inv]
  map_leq   := fun x y => by rw [α.map_leq, β.map_leq]

def PosetAut.symm (α : PosetAut) : PosetAut where
  toFun     := α.invFun
  invFun    := α.toFun
  left_inv  := α.right_inv
  right_inv := α.left_inv
  map_leq   := fun x y => by
    have h := α.map_leq (α.invFun x) (α.invFun y)
    rw [α.right_inv, α.right_inv] at h
    exact h.symm

theorem PosetAut.inj (α : PosetAut) {x y : Face} (h : α.toFun x = α.toFun y) : x = y := by
  have := congrArg α.invFun h
  simpa [α.left_inv] using this

theorem PosetAut.map_lt (α : PosetAut) (x y : Face) :
    (α.toFun x).lt (α.toFun y) = x.lt y := by
  simp only [Face.lt, α.map_leq]
  by_cases h : x = y
  · subst h; simp
  · have h2 : α.toFun x ≠ α.toFun y := fun heq => h (α.inj heq)
    have hb1 : (x != y) = true := bne_iff_ne.mpr h
    have hb2 : (α.toFun x != α.toFun y) = true := bne_iff_ne.mpr h2
    rw [hb1, hb2]

theorem PosetAut.map_bot (α : PosetAut) : α.toFun .bot = .bot := by
  have h1 : (α.toFun .bot).leq .bot = true := by
    have := α.map_leq .bot (α.invFun .bot)
    rw [α.right_inv, bot_leq] at this
    exact this
  exact leq_antisymm h1 (bot_leq _)

theorem PosetAut.map_top (α : PosetAut) : α.toFun .top = .top := by
  have h1 : Face.top.leq (α.toFun .top) = true := by
    have := α.map_leq (α.invFun .top) .top
    rw [α.right_inv, leq_top] at this
    exact this
  exact leq_antisymm (leq_top _) h1

/-- Every poset automorphism preserves face ranks. -/
theorem PosetAut.map_rank (α : PosetAut) (x : Face) : (α.toFun x).rank = x.rank := by
  have chain_ranks : ∀ (v : Fin 5) (e : Fin 20) (f : Fin 15) (c : Fin 6),
      ve v e = true → ef e f = true → fc f c = true →
      (α.toFun (.v v)).rank = 0 ∧ (α.toFun (.e e)).rank = 1 ∧
      (α.toFun (.f f)).rank = 2 ∧ (α.toFun (.c c)).rank = 3 := by
    intro v e f c hve hef hfc
    have h0 : Face.bot.lt (.v v) = true := rfl
    have h1 : (Face.v v).lt (.e e) = true := by simp [Face.lt, Face.leq, hve]
    have h2 : (Face.e e).lt (.f f) = true := by simp [Face.lt, Face.leq, hef]
    have h3 : (Face.f f).lt (.c c) = true := by simp [Face.lt, Face.leq, hfc]
    have h4 : (Face.c c).lt .top = true := rfl
    have r0 := @lt_rank (α.toFun .bot) (α.toFun (.v v)) (by rw [α.map_lt]; exact h0)
    have r1 := @lt_rank (α.toFun (.v v)) (α.toFun (.e e)) (by rw [α.map_lt]; exact h1)
    have r2 := @lt_rank (α.toFun (.e e)) (α.toFun (.f f)) (by rw [α.map_lt]; exact h2)
    have r3 := @lt_rank (α.toFun (.f f)) (α.toFun (.c c)) (by rw [α.map_lt]; exact h3)
    have r4 := @lt_rank (α.toFun (.c c)) (α.toFun .top) (by rw [α.map_lt]; exact h4)
    rw [α.map_bot] at r0
    rw [α.map_top] at r4
    change (-1 : Int) < (α.toFun (.v v)).rank at r0
    change (α.toFun (.c c)).rank < (4 : Int) at r4
    omega
  cases x with
  | bot => rw [α.map_bot]
  | top => rw [α.map_top]
  | v v =>
    rcases every_v_in_flag v with ⟨i, hi⟩
    subst hi
    exact (chain_ranks (flagV i) (flagE i) (flagF i) (flagC i) (flag_ve i) (flag_ef i) (flag_fc i)).1
  | e e =>
    rcases every_e_in_flag e with ⟨i, hi⟩
    subst hi
    exact (chain_ranks (flagV i) (flagE i) (flagF i) (flagC i) (flag_ve i) (flag_ef i) (flag_fc i)).2.1
  | f f =>
    rcases every_f_in_flag f with ⟨i, hi⟩
    subst hi
    exact (chain_ranks (flagV i) (flagE i) (flagF i) (flagC i) (flag_ve i) (flag_ef i) (flag_fc i)).2.2.1
  | c c =>
    rcases every_c_in_flag c with ⟨i, hi⟩
    subst hi
    exact (chain_ranks (flagV i) (flagE i) (flagF i) (flagC i) (flag_ve i) (flag_ef i) (flag_fc i)).2.2.2

def PosetAut.actV (α : PosetAut) (v : Fin 5) : Fin 5 :=
  match α.toFun (.v v) with
  | .v w => w
  | _ => ⟨0, by decide⟩

def PosetAut.actE (α : PosetAut) (e : Fin 20) : Fin 20 :=
  match α.toFun (.e e) with
  | .e w => w
  | _ => ⟨0, by decide⟩

def PosetAut.actF (α : PosetAut) (f : Fin 15) : Fin 15 :=
  match α.toFun (.f f) with
  | .f w => w
  | _ => ⟨0, by decide⟩

def PosetAut.actC (α : PosetAut) (c : Fin 6) : Fin 6 :=
  match α.toFun (.c c) with
  | .c w => w
  | _ => ⟨0, by decide⟩

theorem PosetAut.toFun_v (α : PosetAut) (v : Fin 5) : α.toFun (.v v) = .v (α.actV v) := by
  unfold PosetAut.actV
  have hr := α.map_rank (.v v)
  cases h : α.toFun (.v v) <;> rw [h] at hr <;> simp [Face.rank] at hr ⊢

theorem PosetAut.toFun_e (α : PosetAut) (e : Fin 20) : α.toFun (.e e) = .e (α.actE e) := by
  unfold PosetAut.actE
  have hr := α.map_rank (.e e)
  cases h : α.toFun (.e e) <;> rw [h] at hr <;> simp [Face.rank] at hr ⊢

theorem PosetAut.toFun_f (α : PosetAut) (f : Fin 15) : α.toFun (.f f) = .f (α.actF f) := by
  unfold PosetAut.actF
  have hr := α.map_rank (.f f)
  cases h : α.toFun (.f f) <;> rw [h] at hr <;> simp [Face.rank] at hr ⊢

theorem PosetAut.toFun_c (α : PosetAut) (c : Fin 6) : α.toFun (.c c) = .c (α.actC c) := by
  unfold PosetAut.actC
  have hr := α.map_rank (.c c)
  cases h : α.toFun (.c c) <;> rw [h] at hr <;> simp [Face.rank] at hr ⊢

theorem PosetAut.map_ve (α : PosetAut) (v : Fin 5) (e : Fin 20) :
    ve (α.actV v) (α.actE e) = ve v e := by
  have h := α.map_leq (.v v) (.e e)
  rw [α.toFun_v, α.toFun_e] at h
  exact h

theorem PosetAut.map_ef (α : PosetAut) (e : Fin 20) (f : Fin 15) :
    ef (α.actE e) (α.actF f) = ef e f := by
  have h := α.map_leq (.e e) (.f f)
  rw [α.toFun_e, α.toFun_f] at h
  exact h

theorem PosetAut.map_fc (α : PosetAut) (f : Fin 15) (c : Fin 6) :
    fc (α.actF f) (α.actC c) = fc f c := by
  have h := α.map_leq (.f f) (.c c)
  rw [α.toFun_f, α.toFun_c] at h
  exact h

theorem PosetAut.actV_inj (α : PosetAut) {a b : Fin 5} (h : α.actV a = α.actV b) : a = b := by
  have h2 : α.toFun (.v a) = α.toFun (.v b) := by rw [α.toFun_v, α.toFun_v, h]
  cases α.inj h2; rfl

theorem PosetAut.actE_inj (α : PosetAut) {a b : Fin 20} (h : α.actE a = α.actE b) : a = b := by
  have h2 : α.toFun (.e a) = α.toFun (.e b) := by rw [α.toFun_e, α.toFun_e, h]
  cases α.inj h2; rfl

theorem PosetAut.actF_inj (α : PosetAut) {a b : Fin 15} (h : α.actF a = α.actF b) : a = b := by
  have h2 : α.toFun (.f a) = α.toFun (.f b) := by rw [α.toFun_f, α.toFun_f, h]
  cases α.inj h2; rfl

theorem PosetAut.actC_inj (α : PosetAut) {a b : Fin 6} (h : α.actC a = α.actC b) : a = b := by
  have h2 : α.toFun (.c a) = α.toFun (.c b) := by rw [α.toFun_c, α.toFun_c, h]
  cases α.inj h2; rfl

/-- Action of any `PosetAut` on flags. -/
def PosetAut.actFlag (α : PosetAut) (Φ : Flag) : Flag where
  v   := α.actV Φ.v
  e   := α.actE Φ.e
  f   := α.actF Φ.f
  c   := α.actC Φ.c
  hve := by rw [α.map_ve]; exact Φ.hve
  hef := by rw [α.map_ef]; exact Φ.hef
  hfc := by rw [α.map_fc]; exact Φ.hfc

theorem PosetAut.actFlag_id (Φ : Flag) : PosetAut.id.actFlag Φ = Φ := by
  cases Φ; rfl

theorem PosetAut.actFlag_comp (α β : PosetAut) (Φ : Flag) :
    (α.comp β).actFlag Φ = α.actFlag (β.actFlag Φ) := by
  have hv : (α.comp β).actV Φ.v = α.actV (β.actV Φ.v) := by
    have h := (α.comp β).toFun_v Φ.v
    simp [PosetAut.comp, β.toFun_v, α.toFun_v] at h
    exact h.symm
  have he : (α.comp β).actE Φ.e = α.actE (β.actE Φ.e) := by
    have h := (α.comp β).toFun_e Φ.e
    simp [PosetAut.comp, β.toFun_e, α.toFun_e] at h
    exact h.symm
  have hf : (α.comp β).actF Φ.f = α.actF (β.actF Φ.f) := by
    have h := (α.comp β).toFun_f Φ.f
    simp [PosetAut.comp, β.toFun_f, α.toFun_f] at h
    exact h.symm
  have hc : (α.comp β).actC Φ.c = α.actC (β.actC Φ.c) := by
    have h := (α.comp β).toFun_c Φ.c
    simp [PosetAut.comp, β.toFun_c, α.toFun_c] at h
    exact h.symm
  cases Φ
  simp [PosetAut.actFlag] at hv he hf hc ⊢
  exact ⟨hv, he, hf, hc⟩

theorem PosetAut.actFlag_symm_left (α : PosetAut) (Φ : Flag) :
    α.symm.actFlag (α.actFlag Φ) = Φ := by
  have hcomp : α.symm.comp α = PosetAut.id := by
    cases α with
    | mk f g hfg hgf hleq =>
      simp only [PosetAut.symm, PosetAut.comp, PosetAut.id]
      have h1 : (fun x => g (f x)) = fun x => x := funext hfg
      have h2 : (fun x => g (f x)) = fun x => x := funext hfg
      congr
  rw [← PosetAut.actFlag_comp, hcomp, PosetAut.actFlag_id]

theorem PosetAut.actFlag_isAdj (α : PosetAut) {r : Fin 4} {Φ Ψ : Flag} (h : isAdj r Φ Ψ) :
    isAdj r (α.actFlag Φ) (α.actFlag Ψ) := by
  match r with
  | ⟨0, _⟩ =>
    rcases h with ⟨hv, he, hf, hc⟩
    exact ⟨fun h => hv (α.actV_inj h), congrArg α.actE he, congrArg α.actF hf, congrArg α.actC hc⟩
  | ⟨1, _⟩ =>
    rcases h with ⟨hv, he, hf, hc⟩
    exact ⟨congrArg α.actV hv, fun h => he (α.actE_inj h), congrArg α.actF hf, congrArg α.actC hc⟩
  | ⟨2, _⟩ =>
    rcases h with ⟨hv, he, hf, hc⟩
    exact ⟨congrArg α.actV hv, congrArg α.actE he, fun h => hf (α.actF_inj h), congrArg α.actC hc⟩
  | ⟨3, _⟩ =>
    rcases h with ⟨hv, he, hf, hc⟩
    exact ⟨congrArg α.actV hv, congrArg α.actE he, congrArg α.actF hf, fun h => hc (α.actC_inj h)⟩

/-- **Fundamental Commutation Lemma**: EVERY poset automorphism commutes with `adj r`. -/
theorem PosetAut.actFlag_adj (α : PosetAut) (r : Fin 4) {i j : Fin 240}
    (h : α.actFlag (mkFlag i) = mkFlag j) :
    α.actFlag (mkFlag (adj r i)) = mkFlag (adj r j) := by
  have hadj := α.actFlag_isAdj (adj_isAdj r i)
  rw [h] at hadj
  exact adj_unique hadj

def mkPosetAut
    (fv : Fin 5 → Fin 5) (iv : Fin 5 → Fin 5)
    (fe : Fin 20 → Fin 20) (ie : Fin 20 → Fin 20)
    (ff : Fin 15 → Fin 15) (if_ : Fin 15 → Fin 15)
    (fc_ : Fin 6 → Fin 6) (ic : Fin 6 → Fin 6)
    (hlv : ∀ x, iv (fv x) = x) (hrv : ∀ x, fv (iv x) = x)
    (hle : ∀ x, ie (fe x) = x) (hre : ∀ x, fe (ie x) = x)
    (hlf : ∀ x, if_ (ff x) = x) (hrf : ∀ x, ff (if_ x) = x)
    (hlc : ∀ x, ic (fc_ x) = x) (hrc : ∀ x, fc_ (ic x) = x)
    (hve : ∀ a b, ve (fv a) (fe b) = ve a b)
    (hvf : ∀ a b, vf (fv a) (ff b) = vf a b)
    (hef : ∀ a b, ef (fe a) (ff b) = ef a b)
    (hec : ∀ a b, ec (fe a) (fc_ b) = ec a b)
    (hfc : ∀ a b, fc (ff a) (fc_ b) = fc a b) : PosetAut where
  toFun
    | .bot => .bot
    | .v x => .v (fv x)
    | .e x => .e (fe x)
    | .f x => .f (ff x)
    | .c x => .c (fc_ x)
    | .top => .top
  invFun
    | .bot => .bot
    | .v x => .v (iv x)
    | .e x => .e (ie x)
    | .f x => .f (if_ x)
    | .c x => .c (ic x)
    | .top => .top
  left_inv := fun x => by cases x <;> simp [hlv, hle, hlf, hlc]
  right_inv := fun x => by cases x <;> simp [hrv, hre, hrf, hrc]
  map_leq := fun x y => by
    cases x with
    | bot => cases y <;> rfl
    | top => cases y <;> rfl
    | v a =>
      cases y with
      | v b =>
        simp only [Face.leq]
        by_cases h : a = b
        · subst h; simp
        · have h2 : fv a ≠ fv b := fun heq => h (by have := congrArg iv heq; simpa [hlv] using this)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
      | e b => exact hve a b
      | f b => exact hvf a b
      | c b => rfl
      | bot => rfl
      | top => rfl
    | e a =>
      cases y with
      | e b =>
        simp only [Face.leq]
        by_cases h : a = b
        · subst h; simp
        · have h2 : fe a ≠ fe b := fun heq => h (by have := congrArg ie heq; simpa [hle] using this)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
      | f b => exact hef a b
      | c b => exact hec a b
      | bot => rfl
      | v _ => rfl
      | top => rfl
    | f a =>
      cases y with
      | f b =>
        simp only [Face.leq]
        by_cases h : a = b
        · subst h; simp
        · have h2 : ff a ≠ ff b := fun heq => h (by have := congrArg if_ heq; simpa [hlf] using this)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
      | c b => exact hfc a b
      | bot => rfl
      | v _ => rfl
      | e _ => rfl
      | top => rfl
    | c a =>
      cases y with
      | c b =>
        simp only [Face.leq]
        by_cases h : a = b
        · subst h; simp
        · have h2 : fc_ a ≠ fc_ b := fun heq => h (by have := congrArg ic heq; simpa [hlc] using this)
          rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h2]
      | bot => rfl
      | v _ => rfl
      | e _ => rfl
      | f _ => rfl
      | top => rfl

def s1V (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨4, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨0, by decide⟩
  | 3 => ⟨2, by decide⟩
  | _ => ⟨3, by decide⟩
def s1Vi (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | _ => ⟨0, by decide⟩
def s1E (x : Fin 20) : Fin 20 :=
  match x.val with
  | 0 => ⟨18, by decide⟩
  | 1 => ⟨14, by decide⟩
  | 2 => ⟨19, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨16, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨10, by decide⟩
  | 7 => ⟨8, by decide⟩
  | 8 => ⟨9, by decide⟩
  | 9 => ⟨11, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨7, by decide⟩
  | 12 => ⟨13, by decide⟩
  | 13 => ⟨6, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨3, by decide⟩
  | 16 => ⟨4, by decide⟩
  | 17 => ⟨5, by decide⟩
  | 18 => ⟨17, by decide⟩
  | _ => ⟨15, by decide⟩
def s1Ei (x : Fin 20) : Fin 20 :=
  match x.val with
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨14, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨15, by decide⟩
  | 4 => ⟨16, by decide⟩
  | 5 => ⟨17, by decide⟩
  | 6 => ⟨13, by decide⟩
  | 7 => ⟨11, by decide⟩
  | 8 => ⟨7, by decide⟩
  | 9 => ⟨8, by decide⟩
  | 10 => ⟨6, by decide⟩
  | 11 => ⟨9, by decide⟩
  | 12 => ⟨10, by decide⟩
  | 13 => ⟨12, by decide⟩
  | 14 => ⟨1, by decide⟩
  | 15 => ⟨19, by decide⟩
  | 16 => ⟨4, by decide⟩
  | 17 => ⟨18, by decide⟩
  | 18 => ⟨0, by decide⟩
  | _ => ⟨2, by decide⟩
def s1F (x : Fin 15) : Fin 15 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨12, by decide⟩
  | 4 => ⟨14, by decide⟩
  | 5 => ⟨13, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨3, by decide⟩
  | 9 => ⟨7, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨6, by decide⟩
  | 12 => ⟨10, by decide⟩
  | 13 => ⟨9, by decide⟩
  | _ => ⟨11, by decide⟩
def s1Fi (x : Fin 15) : Fin 15 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨11, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨12, by decide⟩
  | 11 => ⟨14, by decide⟩
  | 12 => ⟨3, by decide⟩
  | 13 => ⟨5, by decide⟩
  | _ => ⟨4, by decide⟩
def s1C (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨1, by decide⟩
  | _ => ⟨5, by decide⟩
def s1Ci (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => ⟨5, by decide⟩

def sigma1 : PosetAut :=
  mkPosetAut s1V s1Vi s1E s1Ei s1F s1Fi s1C s1Ci
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def s2V (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨4, by decide⟩
  | _ => ⟨2, by decide⟩
def s2Vi (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨1, by decide⟩
  | _ => ⟨3, by decide⟩
def s2E (x : Fin 20) : Fin 20 :=
  match x.val with
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨6, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨7, by decide⟩
  | 6 => ⟨4, by decide⟩
  | 7 => ⟨1, by decide⟩
  | 8 => ⟨17, by decide⟩
  | 9 => ⟨18, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨9, by decide⟩
  | 12 => ⟨19, by decide⟩
  | 13 => ⟨12, by decide⟩
  | 14 => ⟨11, by decide⟩
  | 15 => ⟨10, by decide⟩
  | 16 => ⟨13, by decide⟩
  | 17 => ⟨8, by decide⟩
  | 18 => ⟨14, by decide⟩
  | _ => ⟨16, by decide⟩
def s2Ei (x : Fin 20) : Fin 20 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨7, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨6, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨3, by decide⟩
  | 7 => ⟨5, by decide⟩
  | 8 => ⟨17, by decide⟩
  | 9 => ⟨11, by decide⟩
  | 10 => ⟨15, by decide⟩
  | 11 => ⟨14, by decide⟩
  | 12 => ⟨13, by decide⟩
  | 13 => ⟨16, by decide⟩
  | 14 => ⟨18, by decide⟩
  | 15 => ⟨10, by decide⟩
  | 16 => ⟨19, by decide⟩
  | 17 => ⟨8, by decide⟩
  | 18 => ⟨9, by decide⟩
  | _ => ⟨12, by decide⟩
def s2F (x : Fin 15) : Fin 15 :=
  match x.val with
  | 0 => ⟨7, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨8, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨2, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨11, by decide⟩
  | 7 => ⟨9, by decide⟩
  | 8 => ⟨10, by decide⟩
  | 9 => ⟨5, by decide⟩
  | 10 => ⟨4, by decide⟩
  | 11 => ⟨3, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨13, by decide⟩
  | _ => ⟨12, by decide⟩
def s2Fi (x : Fin 15) : Fin 15 :=
  match x.val with
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨11, by decide⟩
  | 4 => ⟨10, by decide⟩
  | 5 => ⟨9, by decide⟩
  | 6 => ⟨1, by decide⟩
  | 7 => ⟨0, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨7, by decide⟩
  | 10 => ⟨8, by decide⟩
  | 11 => ⟨6, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨13, by decide⟩
  | _ => ⟨12, by decide⟩
def s2C (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨1, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => ⟨4, by decide⟩
def s2Ci (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨5, by decide⟩
  | _ => ⟨1, by decide⟩

def sigma2 : PosetAut :=
  mkPosetAut s2V s2Vi s2E s2Ei s2F s2Fi s2C s2Ci
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

def s3V (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨1, by decide⟩
  | _ => ⟨4, by decide⟩
def s3Vi (x : Fin 5) : Fin 5 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨3, by decide⟩
  | 2 => ⟨1, by decide⟩
  | 3 => ⟨2, by decide⟩
  | _ => ⟨4, by decide⟩
def s3E (x : Fin 20) : Fin 20 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨6, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨5, by decide⟩
  | 7 => ⟨3, by decide⟩
  | 8 => ⟨16, by decide⟩
  | 9 => ⟨13, by decide⟩
  | 10 => ⟨14, by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨11, by decide⟩
  | 13 => ⟨17, by decide⟩
  | 14 => ⟨19, by decide⟩
  | 15 => ⟨12, by decide⟩
  | 16 => ⟨18, by decide⟩
  | 17 => ⟨9, by decide⟩
  | 18 => ⟨8, by decide⟩
  | _ => ⟨10, by decide⟩
def s3Ei (x : Fin 20) : Fin 20 :=
  match x.val with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨2, by decide⟩
  | 3 => ⟨7, by decide⟩
  | 4 => ⟨3, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨1, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨18, by decide⟩
  | 9 => ⟨17, by decide⟩
  | 10 => ⟨19, by decide⟩
  | 11 => ⟨12, by decide⟩
  | 12 => ⟨15, by decide⟩
  | 13 => ⟨9, by decide⟩
  | 14 => ⟨10, by decide⟩
  | 15 => ⟨11, by decide⟩
  | 16 => ⟨8, by decide⟩
  | 17 => ⟨13, by decide⟩
  | 18 => ⟨16, by decide⟩
  | _ => ⟨14, by decide⟩
def s3F (x : Fin 15) : Fin 15 :=
  match x.val with
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨4, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨8, by decide⟩
  | 4 => ⟨7, by decide⟩
  | 5 => ⟨6, by decide⟩
  | 6 => ⟨0, by decide⟩
  | 7 => ⟨1, by decide⟩
  | 8 => ⟨2, by decide⟩
  | 9 => ⟨10, by decide⟩
  | 10 => ⟨11, by decide⟩
  | 11 => ⟨9, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨12, by decide⟩
  | _ => ⟨13, by decide⟩
def s3Fi (x : Fin 15) : Fin 15 :=
  match x.val with
  | 0 => ⟨6, by decide⟩
  | 1 => ⟨7, by decide⟩
  | 2 => ⟨8, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨1, by decide⟩
  | 5 => ⟨0, by decide⟩
  | 6 => ⟨5, by decide⟩
  | 7 => ⟨4, by decide⟩
  | 8 => ⟨3, by decide⟩
  | 9 => ⟨11, by decide⟩
  | 10 => ⟨9, by decide⟩
  | 11 => ⟨10, by decide⟩
  | 12 => ⟨13, by decide⟩
  | 13 => ⟨14, by decide⟩
  | _ => ⟨12, by decide⟩
def s3C (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨5, by decide⟩
  | 2 => ⟨4, by decide⟩
  | 3 => ⟨2, by decide⟩
  | 4 => ⟨3, by decide⟩
  | _ => ⟨0, by decide⟩
def s3Ci (x : Fin 6) : Fin 6 :=
  match x.val with
  | 0 => ⟨5, by decide⟩
  | 1 => ⟨0, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨4, by decide⟩
  | 4 => ⟨2, by decide⟩
  | _ => ⟨1, by decide⟩

def sigma3 : PosetAut :=
  mkPosetAut s3V s3Vi s3E s3Ei s3F s3Fi s3C s3Ci
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private def s1FlTable : Nat := 0xaaabacada9a8b1b0b3b2afae9b9a99989796959493929091a5a4a3a2a7a69e9f9d9ca1a0bdbcbebfbabbb7b6b9b8b5b4808182837f7e8d8c8f8e8b8a6b6a696867666465636260617574737276776f6e6d6c71708786898884857b7a7d7c7978232221201f1e1d1c1b1a19181617151412130b0a090806072829272625242f2e2d2c2b2a05040302010011100f0e0d0c3435333231305d5c5b5a5e5f3b3a3938373657565554595851504f4e53524445434247463f3e3d3c40414b4a49484d4ccfcecdccd0d1d5d4d3d2d7d6c5c4c3c2c1c0e1e0e3e2dedfcbcac9c8c7c6edeceeefeaebdbdadddcd9d8e7e6e9e8e5e4
private def s2FlTable : Nat := 0x8889858486877d7c79787b7a77767475727371706f6e6d6c838280817f7e8e8f8d8c8b8a6465616063626a6b67666968e2e3dfdee0e1dddcd9d8dbdad1d0cdcccfced6d7d2d3d5d4efeeedecebeae9e8e6e7e5e4c9c8c7c6cbcac3c2c1c0c4c541403d3c3f3e5f5e5c5d5a5b4c4d48494b4a535251504f4e58595554565747464342444537363b3a3938303134353233a6a7a3a2a4a5bfbebdbcbbbaa1a09d9c9e9fadacaaaba9a8b9b8b6b7b5b4b2b3b1b0afae93929594919098999a9b979609080b0a07061a1b1c1d19182b2a2f2e2d2c0f0e0d0c111024252829262716171312151403020100040522231f1e2120
private def s3FlTable : Nat := 0xd6d7d5d4d2d3d1d0cecfcccde8e9e4e5e6e7efeeebeaeceddcddd8d9dadbe2e3dfdee1e0c6c7cbcac8c9c0c1c5c4c2c34c4d4b4a484941403e3f3c3d464745444243585956575455525350514f4e5f5e5c5d5b5a3a3b38393637353433323031a0a19f9e9c9db8b9b4b5b6b7a6a7a4a5a2a3bfbebbbabcbdb2b3b0b1aeafadacabaaa8a99495919092939a9b969798998e8f8c8d8a8b70716e6f6d6c838281807e7f7c7d78797a7b7776747573728889858487866564616063626a6b6667686917161312151422231e1f20210a0b070608092e2f2c2d2a2b1c1d18191a1b0c0d11100e0f292827262425000105040203

private def genAut : Fin 3 → PosetAut
  | ⟨0, _⟩ => sigma1
  | ⟨1, _⟩ => sigma2
  | ⟨2, _⟩ => sigma3

private def genFlTable : Fin 3 → Nat
  | ⟨0, _⟩ => s1FlTable
  | ⟨1, _⟩ => s2FlTable
  | ⟨2, _⟩ => s3FlTable

private theorem genFl_lt (k : Fin 3) (i : Fin 240) : getByte (genFlTable k) i.val < 240 := by
  have hall : ∀ k : Fin 3, allPow2 (fun m => if hm : m < 240 then
      decide (getByte (genFlTable k) m < 240) else true) 8 0 = true := by decide
  have h := forall_fin240 (fun i : Fin 240 => decide (getByte (genFlTable k) i.val < 240)) (hall k) i
  exact of_decide_eq_true h

private def genFl (k : Fin 3) (i : Fin 240) : Fin 240 :=
  ⟨getByte (genFlTable k) i.val, genFl_lt k i⟩

private theorem genAut_actFlag (k : Fin 3) (i : Fin 240) :
    (genAut k).actFlag (mkFlag i) = mkFlag (genFl k i) := by
  rcases k with ⟨kv, hkv⟩
  match kv with
  | 0 =>
    have hv := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s1V (flagV i) == flagV (genFl ⟨0, by decide⟩ i)) (by decide) i)
    have he := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s1E (flagE i) == flagE (genFl ⟨0, by decide⟩ i)) (by decide) i)
    have hf := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s1F (flagF i) == flagF (genFl ⟨0, by decide⟩ i)) (by decide) i)
    have hc := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s1C (flagC i) == flagC (genFl ⟨0, by decide⟩ i)) (by decide) i)
    show (⟨s1V (flagV i), s1E (flagE i), s1F (flagF i), s1C (flagC i), _, _, _⟩ : Flag) =
         ⟨flagV (genFl ⟨0, by decide⟩ i), flagE (genFl ⟨0, by decide⟩ i),
          flagF (genFl ⟨0, by decide⟩ i), flagC (genFl ⟨0, by decide⟩ i), _, _, _⟩
    simp only [hv, he, hf, hc]
  | 1 =>
    have hv := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s2V (flagV i) == flagV (genFl ⟨1, by decide⟩ i)) (by decide) i)
    have he := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s2E (flagE i) == flagE (genFl ⟨1, by decide⟩ i)) (by decide) i)
    have hf := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s2F (flagF i) == flagF (genFl ⟨1, by decide⟩ i)) (by decide) i)
    have hc := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s2C (flagC i) == flagC (genFl ⟨1, by decide⟩ i)) (by decide) i)
    show (⟨s2V (flagV i), s2E (flagE i), s2F (flagF i), s2C (flagC i), _, _, _⟩ : Flag) =
         ⟨flagV (genFl ⟨1, by decide⟩ i), flagE (genFl ⟨1, by decide⟩ i),
          flagF (genFl ⟨1, by decide⟩ i), flagC (genFl ⟨1, by decide⟩ i), _, _, _⟩
    simp only [hv, he, hf, hc]
  | 2 =>
    have hv := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s3V (flagV i) == flagV (genFl ⟨2, by decide⟩ i)) (by decide) i)
    have he := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s3E (flagE i) == flagE (genFl ⟨2, by decide⟩ i)) (by decide) i)
    have hf := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s3F (flagF i) == flagF (genFl ⟨2, by decide⟩ i)) (by decide) i)
    have hc := beq_iff_eq.mp (forall_fin240 (fun i : Fin 240 => s3C (flagC i) == flagC (genFl ⟨2, by decide⟩ i)) (by decide) i)
    show (⟨s3V (flagV i), s3E (flagE i), s3F (flagF i), s3C (flagC i), _, _, _⟩ : Flag) =
         ⟨flagV (genFl ⟨2, by decide⟩ i), flagE (genFl ⟨2, by decide⟩ i),
          flagF (genFl ⟨2, by decide⟩ i), flagC (genFl ⟨2, by decide⟩ i), _, _, _⟩
    simp only [hv, he, hf, hc]

/-- The parity (`isEvenIdx`), orbit BFS depth, and orbit step for each of the 240 flags. -/
def isEvenIdx (i : Fin 240) : Bool := (getByte orbitTable i.val &&& 1) == 1
private def orbitDepth (i : Fin 240) : Nat := getByte orbitTable i.val >>> 3
private theorem orbitStep_lt (i : Fin 240) : ((getByte orbitTable i.val >>> 1) &&& 3) < 3 := by
  have h := forall_fin240 (fun i : Fin 240 =>
    decide (((getByte orbitTable i.val >>> 1) &&& 3) < 3)) (by decide) i
  exact of_decide_eq_true h
private def orbitStep (i : Fin 240) : Fin 3 :=
  ⟨(getByte orbitTable i.val >>> 1) &&& 3, orbitStep_lt i⟩

def oddBaseIdx : Fin 240 := adj ⟨0, by decide⟩ baseIdx

private theorem orbit_base_check (i : Fin 240) (hz : orbitDepth i = 0) :
    i = baseIdx ∨ i = oddBaseIdx := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(orbitDepth i == 0) || (i == baseIdx) || (i == oddBaseIdx)) (by decide) i
  simp [hz, Bool.or_eq_true] at h
  exact h

private theorem orbit_even_base : isEvenIdx baseIdx = true := by decide
private theorem orbit_odd_base : isEvenIdx oddBaseIdx = false := by decide

private theorem orbit_step_dec (i : Fin 240) (hpos : orbitDepth i > 0) :
    orbitDepth (genFl (orbitStep i) i) < orbitDepth i ∧
    isEvenIdx (genFl (orbitStep i) i) = isEvenIdx i := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(decide (orbitDepth i > 0)) ||
    (decide (orbitDepth (genFl (orbitStep i) i) < orbitDepth i) &&
     (isEvenIdx (genFl (orbitStep i) i) == isEvenIdx i))) (by decide) i
  simp [hpos, Bool.and_eq_true] at h
  exact h

private theorem orbit_trans_aux :
    ∀ (d : Nat) (i : Fin 240), orbitDepth i ≤ d →
      ∃ α : PosetAut, α.actFlag (mkFlag i) = mkFlag (if isEvenIdx i then baseIdx else oddBaseIdx) := by
  intro d
  induction d with
  | zero =>
    intro i hi
    have hz : orbitDepth i = 0 := Nat.le_zero.mp hi
    rcases orbit_base_check i hz with rfl | rfl
    · exact ⟨PosetAut.id, by simp [orbit_even_base, PosetAut.actFlag_id]⟩
    · exact ⟨PosetAut.id, by simp [orbit_odd_base, PosetAut.actFlag_id]⟩
  | succ d ih =>
    intro i hi
    by_cases hz : orbitDepth i = 0
    · exact ih i (by omega)
    · have hpos : orbitDepth i > 0 := Nat.pos_of_ne_zero hz
      have ⟨hdec, hpar⟩ := orbit_step_dec i hpos
      have hle : orbitDepth (genFl (orbitStep i) i) ≤ d := by omega
      rcases ih (genFl (orbitStep i) i) hle with ⟨β, hβ⟩
      refine ⟨β.comp (genAut (orbitStep i)), ?_⟩
      rw [PosetAut.actFlag_comp, genAut_actFlag, hβ, hpar]

/-- **Two-Orbit Transitivity**: every even flag is in the `PosetAut`-orbit of `baseFlag`,
    and every odd flag is in the `PosetAut`-orbit of `adj 0 baseFlag`. -/
theorem orbit_transitive (i : Fin 240) :
    ∃ α : PosetAut, α.actFlag (mkFlag i) = mkFlag (if isEvenIdx i then baseIdx else oddBaseIdx) :=
  orbit_trans_aux (orbitDepth i) i (Nat.le_refl _)

theorem adj_flips_parity (r : Fin 4) (i : Fin 240) : isEvenIdx (adj r i) = !isEvenIdx i := by
  have hall : ∀ r : Fin 4, allPow2 (fun k => if hk : k < 240 then
      isEvenIdx (adj r ⟨k, hk⟩) == !isEvenIdx ⟨k, hk⟩ else true) 8 0 = true := by decide
  have h := forall_fin240 (fun i : Fin 240 => isEvenIdx (adj r i) == !isEvenIdx i) (hall r) i
  exact beq_iff_eq.mp h

/-! ## Section 5: Strong Flag-Connectivity -/

private def sfcTable (b : Fin 2) (mask : Fin 16) : Nat :=
  match b.val, mask.val with
  | 0, 0 => 0x1d192227231e130e12160f09161b11151f1a17111b161e1a1a1f231e15191a161712130d27221c20211d0e120f0a0b04201c26221d191712161a130c1a1e1b1617112521211d20261d21191d20261b151e1a17111418191d1e221712130c1a16161a1712130d1a1f1418231e222524201d211b1417111a1e1e201519191d1f191b151e221216130e0f08231e21251c18211d181c151920241d211d21231d1f1822261e232722181c1f18221e1b151e1a1b1617101b1617101a1e1f1a1014161b1712130d161a1b160d1112170e120f0a0b051115161b1a1f1f1a1e2319152226191d1e20130e0f0916120a0e0b060700
  | 0, 1 => 0x1712130d161a1b160d1112170e120f0a0b051115161b1a1f1f1a1e2319152227191d1e23130e0f0916120a0e0b060700
  | 0, 2 => 0xe120f0a0b040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0e0b060700
  | 0, 3 => 0xa0e0b060700
  | 0, 4 => 0xf09000000000000000000000000000000000000000000000000000000000000000000000b0400000000000000000000130c00000000171100000000000000000000000000000000000000000000000000000000000000000000130d000000000000000000000000000000000000000000000000000000000000000000000f08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b05000000000000000000000000000000000000000000000000000000000700
  | 0, 5 => 0xb05000000000000000000000000000000000000000000000000000000000700
  | 0, 6 => 0xb04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700
  | 0, 7 => 0x700
  | 0, 8 => 0xe0000000900000000000000110016000000000000000000000012000d0000000000000000000a000400000000000000120000000c0000001600110000000000000000000000000015000000110000000000000012000c000000000012000d0000000000000000000000000014001100000000000000000019001500000000000e0008000000000000000000000000000000000000001d001800000000000000000018000000150000001600100016001000000000000000000012000d00000000000000000000000a0005000000000000000000000000000000000000000e00090000000000060000
  | 0, 9 => 0x12000d00000000000000000000000a0005000000000000000000000000000000000000000e00090000000000060000
  | 0, 10 => 0xa0004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000060000
  | 0, 11 => 0x60000
  | 0, 12 => 0x900000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000c00000000001100000000000000000000000000000000000000000000000000000000000000000000000d000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005000000000000000000000000000000000000000000000000000000000000
  | 0, 13 => 0x5000000000000000000000000000000000000000000000000000000000000
  | 0, 14 => 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 0, 15 => 0x0
  | 1, 0 => 0x19151e231f1a0f0a0e120b0512170d111b16130d17121a16161b1f1a11151612130e0f09231e20241d190a0e0b0607001c182226211d130e12160f08161a1712130d211d1d212422191d1d21242217111a1e1b15181c1519221e1b1617101e1a1a1e1b161711161b10141f1a26212024211d17101b151e1a221c191d15191b151f19221e161a1712130c27222521201c1d191c20191d1c20212521251f19231c26221a1f231e14181b141e1a17111a161712130c1f1a1b141e22231e14181a1f1b1617111a1e1f1a1115161b1216130e0f0915191a1f1e23231e22271d1926221d21221c1712130d1a160e120f0a0b04
  | 1, 1 => 0x19151e231f1a0f0a0e120b0512170d111b16130d17121a16161b1f1a11151612130e0f09231e22271d190a0e0b060700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 2 => 0xa0e0b0607000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e120f0a0b04
  | 1, 3 => 0xa0e0b060700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 4 => 0xb05000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000f0800000000130d00000000000000000000000000000000000000000000000000000000000000000000171100000000000000000000000000000000000000000000000000000000000000000000130c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f09000000000000000000000000000000000000000000000000000000000b04
  | 1, 5 => 0xb05000000000000000000000000000000000000000000000000000000000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 6 => 0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b04
  | 1, 7 => 0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 8 => 0xa00000005000000000000000d001200000000000000000000000e0009000000000000000000060000000000000000000e0000000800000012000d00000000000000000000000000110000001500000000000000160010000000000016001100000000000000000000000000100015000000000000000000150019000000000012000c0000000000000000000000000000000000000019001c000000000000000000140000001100000012000c001a001400000000000000000016001100000000000000000000000e00090000000000000000000000000000000000000012000d00000000000a0004
  | 1, 9 => 0xa00000005000000000000000d001200000000000000000000000e0009000000000000000000060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 10 => 0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0004
  | 1, 11 => 0x60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 12 => 0x500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000d00000000000000000000000000000000000000000000000000000000000000000000001100000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000000000000004
  | 1, 13 => 0x5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1, 14 => 0x4
  | _, _ => 0x0

private def sfcRoot (b : Fin 2) : Fin 240 :=
  if b.val == 0 then baseIdx else oddBaseIdx

private def matchesMask (b : Fin 2) (mask : Fin 16) (i : Fin 240) : Bool :=
  let r := sfcRoot b
  (!(mask.val.testBit 0) || flagV i == flagV r) &&
  (!(mask.val.testBit 1) || flagE i == flagE r) &&
  (!(mask.val.testBit 2) || flagF i == flagF r) &&
  (!(mask.val.testBit 3) || flagC i == flagC r)

private def sfcDepth (b : Fin 2) (mask : Fin 16) (i : Fin 240) : Nat :=
  getByte (sfcTable b mask) i.val / 4

private def sfcMove (b : Fin 2) (mask : Fin 16) (i : Fin 240) : Fin 4 :=
  ⟨getByte (sfcTable b mask) i.val % 4, Nat.mod_lt _ (by decide)⟩

private theorem sfc_step_ok (b : Fin 2) (mask : Fin 16) (i : Fin 240)
    (hm : matchesMask b mask i = true) (hne : i ≠ sfcRoot b) :
    let m := sfcMove b mask i
    mask.val.testBit m.val = false ∧
    matchesMask b mask (adj m i) = true ∧
    sfcDepth b mask (adj m i) < sfcDepth b mask i := by
  have hall : ∀ (b : Fin 2) (mask : Fin 16),
      allPow2 (fun k => if hk : k < 240 then
        let i : Fin 240 := ⟨k, hk⟩
        if matchesMask b mask i && (i != sfcRoot b) then
          let m := sfcMove b mask i
          !(mask.val.testBit m.val) &&
          matchesMask b mask (adj m i) &&
          decide (sfcDepth b mask (adj m i) < sfcDepth b mask i)
        else true
      else true) 8 0 = true := by decide
  have h := forall_fin240 (fun i : Fin 240 =>
    if matchesMask b mask i && (i != sfcRoot b) then
      let m := sfcMove b mask i
      !(mask.val.testBit m.val) &&
      matchesMask b mask (adj m i) &&
      decide (sfcDepth b mask (adj m i) < sfcDepth b mask i)
    else true) (hall b mask) i
  simp [hm, hne, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- A flag shares all faces of `Φ ∩ Φ'` whenever it agrees with `Φ` at every rank where `Φ = Φ'`. -/
def preservesCommon (Φ Φ' Ψ : Flag) : Prop :=
  (Φ.v = Φ'.v → Ψ.v = Φ.v) ∧
  (Φ.e = Φ'.e → Ψ.e = Φ.e) ∧
  (Φ.f = Φ'.f → Ψ.f = Φ.f) ∧
  (Φ.c = Φ'.c → Ψ.c = Φ.c)

/-- Adjacent-flag path from `Φ` to `Ψ` keeping all faces in `Φ₀ ∩ Φ₁` fixed. -/
inductive StrongChain (Φ₀ Φ₁ : Flag) : Flag → Flag → Prop where
  | refl (Φ : Flag) (h : preservesCommon Φ₀ Φ₁ Φ) : StrongChain Φ₀ Φ₁ Φ Φ
  | step {Φ Ψ Ω : Flag} (r : Fin 4) (hadj : isAdj r Φ Ψ)
      (hΦ : preservesCommon Φ₀ Φ₁ Φ) (hrest : StrongChain Φ₀ Φ₁ Ψ Ω) :
      StrongChain Φ₀ Φ₁ Φ Ω

private theorem StrongChain.symm {Φ₀ Φ₁ Φ Ψ : Flag} (h : StrongChain Φ₀ Φ₁ Φ Ψ) :
    StrongChain Φ₀ Φ₁ Ψ Φ := by
  have trans : ∀ {A B C}, StrongChain Φ₀ Φ₁ A B → StrongChain Φ₀ Φ₁ B C → StrongChain Φ₀ Φ₁ A C := by
    intro A B C h1 h2
    induction h1 with
    | refl _ _ => exact h2
    | step r hadj hA _ ih => exact StrongChain.step r hadj hA (ih h2)
  induction h with
  | refl A hA => exact StrongChain.refl A hA
  | @step A B C r hadj hA hBC ih =>
    have hadj' : isAdj r B A := by
      match r with
      | ⟨0, _⟩ => rcases hadj with ⟨hv, he, hf, hc⟩; exact ⟨hv.symm, he.symm, hf.symm, hc.symm⟩
      | ⟨1, _⟩ => rcases hadj with ⟨hv, he, hf, hc⟩; exact ⟨hv.symm, he.symm, hf.symm, hc.symm⟩
      | ⟨2, _⟩ => rcases hadj with ⟨hv, he, hf, hc⟩; exact ⟨hv.symm, he.symm, hf.symm, hc.symm⟩
      | ⟨3, _⟩ => rcases hadj with ⟨hv, he, hf, hc⟩; exact ⟨hv.symm, he.symm, hf.symm, hc.symm⟩
    have hB : preservesCommon Φ₀ Φ₁ B := by
      cases hBC with
      | refl _ hB => exact hB
      | step _ _ hB _ => exact hB
    exact trans ih (StrongChain.step r hadj' hB (StrongChain.refl A hA))

private theorem StrongChain.map_aut (α : PosetAut) {Φ₀ Φ₁ Φ Ψ : Flag}
    (h : StrongChain Φ₀ Φ₁ Φ Ψ) :
    StrongChain (α.actFlag Φ₀) (α.actFlag Φ₁) (α.actFlag Φ) (α.actFlag Ψ) := by
  have mapPres : ∀ {X}, preservesCommon Φ₀ Φ₁ X →
      preservesCommon (α.actFlag Φ₀) (α.actFlag Φ₁) (α.actFlag X) := by
    intro X ⟨hv, he, hf, hc⟩
    exact ⟨fun h => congrArg α.actV (hv (α.actV_inj h)),
           fun h => congrArg α.actE (he (α.actE_inj h)),
           fun h => congrArg α.actF (hf (α.actF_inj h)),
           fun h => congrArg α.actC (hc (α.actC_inj h))⟩
  induction h with
  | refl A hA => exact StrongChain.refl _ (mapPres hA)
  | step r hadj hA _ ih => exact StrongChain.step r (α.actFlag_isAdj hadj) (mapPres hA) ih

private def maskFromBools (b0 b1 b2 b3 : Bool) : Fin 16 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0),
   by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩

private theorem maskFromBools_testBit :
    ∀ (b0 b1 b2 b3 : Bool),
      (maskFromBools b0 b1 b2 b3).val.testBit 0 = b0 ∧
      (maskFromBools b0 b1 b2 b3).val.testBit 1 = b1 ∧
      (maskFromBools b0 b1 b2 b3).val.testBit 2 = b2 ∧
      (maskFromBools b0 b1 b2 b3).val.testBit 3 = b3 := by decide

private def commonMask (Φ Ψ : Flag) : Fin 16 :=
  maskFromBools (Φ.v == Ψ.v) (Φ.e == Ψ.e) (Φ.f == Ψ.f) (Φ.c == Ψ.c)

private theorem matchesMask_of_eq (b : Fin 2) (j : Fin 240) :
    matchesMask b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) j = true := by
  have ⟨t0, t1, t2, t3⟩ := maskFromBools_testBit
    (flagV (sfcRoot b) == flagV j) (flagE (sfcRoot b) == flagE j)
    (flagF (sfcRoot b) == flagF j) (flagC (sfcRoot b) == flagC j)
  simp only [matchesMask, commonMask, mkFlag, t0, t1, t2, t3, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases hv : flagV (sfcRoot b) = flagV j <;> simp [hv]
  · by_cases he : flagE (sfcRoot b) = flagE j <;> simp [he]
  · by_cases hf : flagF (sfcRoot b) = flagF j <;> simp [hf]
  · by_cases hc : flagC (sfcRoot b) = flagC j <;> simp [hc]

private theorem preservesCommon_of_matchesMask (b : Fin 2) (j i : Fin 240)
    (h : matchesMask b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i = true) :
    preservesCommon (mkFlag (sfcRoot b)) (mkFlag j) (mkFlag i) := by
  have ⟨t0, t1, t2, t3⟩ := maskFromBools_testBit
    (flagV (sfcRoot b) == flagV j) (flagE (sfcRoot b) == flagE j)
    (flagF (sfcRoot b) == flagF j) (flagC (sfcRoot b) == flagC j)
  simp only [matchesMask, commonMask, mkFlag, t0, t1, t2, t3, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨hv, he⟩, hf⟩, hc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; simp [mkFlag] at heq ⊢; simp [heq] at hv; rw [heq]; exact hv
  · intro heq; simp [mkFlag] at heq ⊢; simp [heq] at he; rw [heq]; exact he
  · intro heq; simp [mkFlag] at heq ⊢; simp [heq] at hf; rw [heq]; exact hf
  · intro heq; simp [mkFlag] at heq ⊢; simp [heq] at hc; rw [heq]; exact hc

private theorem sfc_to_root_aux (b : Fin 2) (j : Fin 240) :
    ∀ (d : Nat) (i : Fin 240),
      matchesMask b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i = true →
      sfcDepth b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i ≤ d →
      StrongChain (mkFlag (sfcRoot b)) (mkFlag j) (mkFlag i) (mkFlag (sfcRoot b)) := by
  intro d
  induction d with
  | zero =>
    intro i hm hd
    by_cases heq : i = sfcRoot b
    · subst heq
      exact StrongChain.refl _ (preservesCommon_of_matchesMask b j (sfcRoot b) hm)
    · have ⟨_, _, hlt⟩ := sfc_step_ok b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i hm heq
      omega
  | succ d ih =>
    intro i hm hd
    by_cases heq : i = sfcRoot b
    · subst heq
      exact StrongChain.refl _ (preservesCommon_of_matchesMask b j (sfcRoot b) hm)
    · have hstep := sfc_step_ok b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i hm heq
      have hm' : matchesMask b (commonMask (mkFlag (sfcRoot b)) (mkFlag j))
          (adj (sfcMove b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i) i) = true := hstep.2.1
      have hlt : sfcDepth b (commonMask (mkFlag (sfcRoot b)) (mkFlag j))
          (adj (sfcMove b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i) i) <
          sfcDepth b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i := hstep.2.2
      exact StrongChain.step (sfcMove b (commonMask (mkFlag (sfcRoot b)) (mkFlag j)) i)
        (adj_isAdj _ i)
        (preservesCommon_of_matchesMask b j i hm)
        (ih _ hm' (by omega))

/-- **Strong Flag-Connectivity**: any two flags `Φ, Φ'` of `K` are connected by a sequence
    of adjacent flags all containing `Φ ∩ Φ'`. -/
theorem strong_flag_connected (Φ Φ' : Flag) : StrongChain Φ Φ' Φ Φ' := by
  rcases mkFlag_surjective Φ with ⟨i, rfl⟩
  rcases orbit_transitive i with ⟨α, hα⟩
  rcases mkFlag_surjective (α.actFlag Φ') with ⟨j, hj⟩
  have hroot : ∃ b : Fin 2, α.actFlag (mkFlag i) = mkFlag (sfcRoot b) := by
    by_cases he : isEvenIdx i = true
    · exact ⟨⟨0, by decide⟩, by simp [sfcRoot, he] at hα ⊢; exact hα⟩
    · have hne : isEvenIdx i = false := Bool.eq_false_iff.mpr he
      exact ⟨⟨1, by decide⟩, by simp [sfcRoot, hne] at hα ⊢; exact hα⟩
  rcases hroot with ⟨b, hb⟩
  have hchain : StrongChain (mkFlag (sfcRoot b)) (mkFlag j) (mkFlag j) (mkFlag (sfcRoot b)) :=
    sfc_to_root_aux b j _ j (matchesMask_of_eq b j) (Nat.le_refl _)
  have hchain' := StrongChain.symm hchain
  rw [← hb, hj] at hchain'
  have hback := StrongChain.map_aut α.symm hchain'
  simpa [PosetAut.actFlag_symm_left] using hback

/-! ## Section 6: Chirality under the FULL Automorphism Group `PosetAut` -/

/-- Left Petrie map `Π_L = r₃ r₂ r₁ r₀` on flag indices (acting `r₀` first, then `r₁, r₂, r₃`). -/
def petrieL (i : Fin 240) : Fin 240 :=
  adj ⟨3, by decide⟩ (adj ⟨2, by decide⟩ (adj ⟨1, by decide⟩ (adj ⟨0, by decide⟩ i)))

/-- Right Petrie map `Π_R = r₃ r₂ r₀ r₁` on flag indices (acting `r₁` first, then `r₀, r₂, r₃`). -/
def petrieR (i : Fin 240) : Fin 240 :=
  adj ⟨3, by decide⟩ (adj ⟨2, by decide⟩ (adj ⟨0, by decide⟩ (adj ⟨1, by decide⟩ i)))

def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterFn f n x)

theorem PosetAut.actFlag_petrieL (α : PosetAut) {i j : Fin 240}
    (h : α.actFlag (mkFlag i) = mkFlag j) :
    α.actFlag (mkFlag (petrieL i)) = mkFlag (petrieL j) := by
  unfold petrieL
  exact α.actFlag_adj ⟨3, by decide⟩
    (α.actFlag_adj ⟨2, by decide⟩
      (α.actFlag_adj ⟨1, by decide⟩
        (α.actFlag_adj ⟨0, by decide⟩ h)))

theorem PosetAut.actFlag_iter_petrieL (α : PosetAut) (k : Nat) {i j : Fin 240}
    (h : α.actFlag (mkFlag i) = mkFlag j) :
    α.actFlag (mkFlag (iterFn petrieL k i)) = mkFlag (iterFn petrieL k j) := by
  induction k with
  | zero => exact h
  | succ k ih => exact α.actFlag_petrieL ih

/-- On every even flag, `Π_L⁴ = id`; on every odd flag, `Π_L⁴ ≠ id`. -/
theorem petrieL_pow4_even (i : Fin 240) (hi : isEvenIdx i = true) :
    iterFn petrieL 4 i = i := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) || (iterFn petrieL 4 i == i)) (by decide) i
  simp [hi] at h
  exact h

theorem petrieL_pow4_odd (i : Fin 240) (hi : isEvenIdx i = false) :
    iterFn petrieL 4 i ≠ i := by
  have h := forall_fin240 (fun i : Fin 240 =>
    isEvenIdx i || (iterFn petrieL 4 i != i)) (by decide) i
  simp [hi] at h
  exact h

/-- **Exact Chirality**: NO poset automorphism `α : PosetAut` maps an even flag to an odd flag. -/
theorem no_aut_even_to_odd (α : PosetAut) (i j : Fin 240)
    (hi : isEvenIdx i = true) (hj : isEvenIdx j = false) :
    α.actFlag (mkFlag i) ≠ mkFlag j := by
  intro h
  have h4 := α.actFlag_iter_petrieL 4 h
  rw [petrieL_pow4_even i hi, h] at h4
  exact petrieL_pow4_odd j hj (mkFlag_injective _ _ h4.symm)

/-- Corollary: NO poset automorphism maps any flag to an adjacent flag. -/
theorem no_aut_to_adjacent (α : PosetAut) (r : Fin 4) (i : Fin 240) :
    α.actFlag (mkFlag i) ≠ mkFlag (adj r i) := by
  by_cases hi : isEvenIdx i = true
  · have hodd : isEvenIdx (adj r i) = false := by rw [adj_flips_parity, hi]; rfl
    exact no_aut_even_to_odd α i (adj r i) hi hodd
  · have hodd : isEvenIdx i = false := Bool.eq_false_iff.mpr hi
    have hev : isEvenIdx (adj r i) = true := by rw [adj_flips_parity, hodd]; rfl
    intro h
    have hinv : α.symm.actFlag (mkFlag (adj r i)) = mkFlag i := by
      rw [← h, PosetAut.actFlag_symm_left]
    exact no_aut_even_to_odd α.symm (adj r i) i hev hodd hinv

/-! ## Section 7: Schläfli Type `{4, 4, 3}` -/

theorem schlafli_type_4_4_3 (i : Fin 240) :
    (iterFn (fun x => adj ⟨1, by decide⟩ (adj ⟨0, by decide⟩ x)) 4 i = i ∧
     iterFn (fun x => adj ⟨1, by decide⟩ (adj ⟨0, by decide⟩ x)) 2 i ≠ i) ∧
    (iterFn (fun x => adj ⟨2, by decide⟩ (adj ⟨1, by decide⟩ x)) 4 i = i ∧
     iterFn (fun x => adj ⟨2, by decide⟩ (adj ⟨1, by decide⟩ x)) 2 i ≠ i) ∧
    (iterFn (fun x => adj ⟨3, by decide⟩ (adj ⟨2, by decide⟩ x)) 3 i = i ∧
     iterFn (fun x => adj ⟨3, by decide⟩ (adj ⟨2, by decide⟩ x)) 1 i ≠ i) := by
  have h := forall_fin240 (fun i : Fin 240 =>
    (iterFn (fun x => adj ⟨1, by decide⟩ (adj ⟨0, by decide⟩ x)) 4 i == i) &&
    (iterFn (fun x => adj ⟨1, by decide⟩ (adj ⟨0, by decide⟩ x)) 2 i != i) &&
    (iterFn (fun x => adj ⟨2, by decide⟩ (adj ⟨1, by decide⟩ x)) 4 i == i) &&
    (iterFn (fun x => adj ⟨2, by decide⟩ (adj ⟨1, by decide⟩ x)) 2 i != i) &&
    (iterFn (fun x => adj ⟨3, by decide⟩ (adj ⟨2, by decide⟩ x)) 3 i == i) &&
    (iterFn (fun x => adj ⟨3, by decide⟩ (adj ⟨2, by decide⟩ x)) 1 i != i)) (by decide) i
  simp [Bool.and_eq_true] at h
  exact ⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, ⟨h.1.1.1.2, h.1.1.2⟩, ⟨h.1.2, h.2⟩⟩

/-! ## Section 8: Left Petrie Paths are Polygons (4-gons), Right Petrie Paths are Not -/

/-- A finite vertex-edge subset `(V, E)` of the underlying graph of `K` is a **polygon**
    (an abstract 2-polytope / simple cycle of length `≥ 3`) if:
    1. Every vertex in `V` is incident to **exactly 2** edges in `E`.
    2. Every edge in `E` is incident to **exactly 2** vertices in `V`.
    3. `|V| ≥ 3`.
    4. Every two vertices in `V` are connected by a path of edges in `E`. -/
structure IsPolygon (V : Fin 5 → Bool) (E : Fin 20 → Bool) : Prop where
  vert_deg_two : ∀ v : Fin 5, V v = true →
    ((finList 20).filter (fun e => E e && ve v e)).length = 2
  edge_deg_two : ∀ e : Fin 20, E e = true →
    ((finList 5).filter (fun v => V v && ve v e)).length = 2
  at_least_three : ((finList 5).filter V).length ≥ 3
  connected : ∀ u w : Fin 5, V u = true → V w = true →
    ∃ path : List (Fin 5), path.head? = some u ∧ path.getLast? = some w ∧
      (∀ x ∈ path, V x = true) ∧
      (∀ k (hk : k + 1 < path.length),
        ∃ e : Fin 20, E e = true ∧ ve path[k] e = true ∧ ve path[k + 1] e = true)

/-- Vertex set and edge set of the left Petrie scheme starting at flag `i` (length 4). -/
def leftPetrieV (i : Fin 240) (v : Fin 5) : Bool :=
  (flagV i == v) || (flagV (iterFn petrieL 1 i) == v) ||
  (flagV (iterFn petrieL 2 i) == v) || (flagV (iterFn petrieL 3 i) == v)

def leftPetrieE (i : Fin 240) (e : Fin 20) : Bool :=
  (flagE i == e) || (flagE (iterFn petrieL 1 i) == e) ||
  (flagE (iterFn petrieL 2 i) == e) || (flagE (iterFn petrieL 3 i) == e)

/-- Vertex set and edge set of the right Petrie scheme starting at flag `i` (length 6). -/
def rightPetrieV (i : Fin 240) (v : Fin 5) : Bool :=
  (flagV i == v) || (flagV (iterFn petrieR 1 i) == v) ||
  (flagV (iterFn petrieR 2 i) == v) || (flagV (iterFn petrieR 3 i) == v) ||
  (flagV (iterFn petrieR 4 i) == v) || (flagV (iterFn petrieR 5 i) == v)

def rightPetrieE (i : Fin 240) (e : Fin 20) : Bool :=
  (flagE i == e) || (flagE (iterFn petrieR 1 i) == e) ||
  (flagE (iterFn petrieR 2 i) == e) || (flagE (iterFn petrieR 3 i) == e) ||
  (flagE (iterFn petrieR 4 i) == e) || (flagE (iterFn petrieR 5 i) == e)

/-- Exact periods of the left and right Petrie schemes on every flag in the base flag orbit. -/
theorem left_petrie_period_4 (i : Fin 240) (hi : isEvenIdx i = true) :
    iterFn petrieL 4 i = i ∧
    iterFn petrieL 1 i ≠ i ∧ iterFn petrieL 2 i ≠ i ∧ iterFn petrieL 3 i ≠ i := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    ((iterFn petrieL 4 i == i) &&
     (iterFn petrieL 1 i != i) && (iterFn petrieL 2 i != i) && (iterFn petrieL 3 i != i))) (by decide) i
  simp [hi, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem right_petrie_period_6 (i : Fin 240) (hi : isEvenIdx i = true) :
    iterFn petrieR 6 i = i ∧
    iterFn petrieR 1 i ≠ i ∧ iterFn petrieR 2 i ≠ i ∧
    iterFn petrieR 3 i ≠ i ∧ iterFn petrieR 4 i ≠ i ∧ iterFn petrieR 5 i ≠ i := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    ((iterFn petrieR 6 i == i) &&
     (iterFn petrieR 1 i != i) && (iterFn petrieR 2 i != i) &&
     (iterFn petrieR 3 i != i) && (iterFn petrieR 4 i != i) && (iterFn petrieR 5 i != i))) (by decide) i
  simp [hi, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The left Petrie scheme on every even flag has 4 distinct vertices and 4 distinct edges. -/
theorem left_petrie_counts (i : Fin 240) (hi : isEvenIdx i = true) :
    ((finList 5).filter (leftPetrieV i)).length = 4 ∧
    ((finList 20).filter (leftPetrieE i)).length = 4 := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    ((((finList 5).filter (leftPetrieV i)).length == 4) &&
     (((finList 20).filter (leftPetrieE i)).length == 4))) (by decide) i
  simp [hi, Bool.and_eq_true] at h
  exact h

private theorem left_petrie_vert_deg (i : Fin 240) (v : Fin 5)
    (hi : isEvenIdx i = true) (hv : leftPetrieV i v = true) :
    ((finList 20).filter (fun e => leftPetrieE i e && ve v e)).length = 2 := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    (finList 5).all (fun v =>
      !(leftPetrieV i v) ||
      (((finList 20).filter (fun e => leftPetrieE i e && ve v e)).length == 2))) (by decide) i
  simp [hi, List.all_eq_true] at h
  have hv2 := h v (mem_finList v)
  simp [hv] at hv2
  exact hv2

private theorem left_petrie_edge_deg (i : Fin 240) (e : Fin 20)
    (hi : isEvenIdx i = true) (he : leftPetrieE i e = true) :
    ((finList 5).filter (fun v => leftPetrieV i v && ve v e)).length = 2 := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    (finList 20).all (fun e =>
      !(leftPetrieE i e) ||
      (((finList 5).filter (fun v => leftPetrieV i v && ve v e)).length == 2))) (by decide) i
  simp [hi, List.all_eq_true] at h
  have he2 := h e (mem_finList e)
  simp [he] at he2
  exact he2

private theorem left_petrie_cycle_edges (i : Fin 240) (hi : isEvenIdx i = true) :
    ve (flagV i) (flagE i) = true ∧
    ve (flagV (iterFn petrieL 1 i)) (flagE i) = true ∧
    ve (flagV (iterFn petrieL 1 i)) (flagE (iterFn petrieL 1 i)) = true ∧
    ve (flagV (iterFn petrieL 2 i)) (flagE (iterFn petrieL 1 i)) = true ∧
    ve (flagV (iterFn petrieL 2 i)) (flagE (iterFn petrieL 2 i)) = true ∧
    ve (flagV (iterFn petrieL 3 i)) (flagE (iterFn petrieL 2 i)) = true ∧
    ve (flagV (iterFn petrieL 3 i)) (flagE (iterFn petrieL 3 i)) = true ∧
    ve (flagV i) (flagE (iterFn petrieL 3 i)) = true := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    (ve (flagV i) (flagE i) &&
     ve (flagV (iterFn petrieL 1 i)) (flagE i) &&
     ve (flagV (iterFn petrieL 1 i)) (flagE (iterFn petrieL 1 i)) &&
     ve (flagV (iterFn petrieL 2 i)) (flagE (iterFn petrieL 1 i)) &&
     ve (flagV (iterFn petrieL 2 i)) (flagE (iterFn petrieL 2 i)) &&
     ve (flagV (iterFn petrieL 3 i)) (flagE (iterFn petrieL 2 i)) &&
     ve (flagV (iterFn petrieL 3 i)) (flagE (iterFn petrieL 3 i)) &&
     ve (flagV i) (flagE (iterFn petrieL 3 i)))) (by decide) i
  simp [hi, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
         h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- **Every left Petrie path of `K` is a polygon (a 4-gon).** -/
theorem left_petrie_is_polygon (i : Fin 240) (hi : isEvenIdx i = true) :
    IsPolygon (leftPetrieV i) (leftPetrieE i) := by
  refine ⟨fun v hv => left_petrie_vert_deg i v hi hv, fun e he => left_petrie_edge_deg i e hi he, ?_, ?_⟩
  · have ⟨hv, _⟩ := left_petrie_counts i hi
    omega
  · intro u w hu hw
    let v0 := flagV i
    let v1 := flagV (iterFn petrieL 1 i)
    let v2 := flagV (iterFn petrieL 2 i)
    let v3 := flagV (iterFn petrieL 3 i)
    let e0 := flagE i
    let e1 := flagE (iterFn petrieL 1 i)
    let e2 := flagE (iterFn petrieL 2 i)
    let e3 := flagE (iterFn petrieL 3 i)
    have ⟨h00, h10, h11, h21, h22, h32, h33, h03⟩ := left_petrie_cycle_edges i hi
    have hv0 : leftPetrieV i v0 = true := by simp [leftPetrieV, v0]
    have hv1 : leftPetrieV i v1 = true := by simp [leftPetrieV, v1]
    have hv2 : leftPetrieV i v2 = true := by simp [leftPetrieV, v2]
    have hv3 : leftPetrieV i v3 = true := by simp [leftPetrieV, v3]
    have he0 : leftPetrieE i e0 = true := by simp [leftPetrieE, e0]
    have he1 : leftPetrieE i e1 = true := by simp [leftPetrieE, e1]
    have he2 : leftPetrieE i e2 = true := by simp [leftPetrieE, e2]
    have he3 : leftPetrieE i e3 = true := by simp [leftPetrieE, e3]
    have step01 : ∃ e, leftPetrieE i e = true ∧ ve v0 e = true ∧ ve v1 e = true := ⟨e0, he0, h00, h10⟩
    have step12 : ∃ e, leftPetrieE i e = true ∧ ve v1 e = true ∧ ve v2 e = true := ⟨e1, he1, h11, h21⟩
    have step23 : ∃ e, leftPetrieE i e = true ∧ ve v2 e = true ∧ ve v3 e = true := ⟨e2, he2, h22, h32⟩
    have step30 : ∃ e, leftPetrieE i e = true ∧ ve v3 e = true ∧ ve v0 e = true := ⟨e3, he3, h33, h03⟩
    have hu' : u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 := by
      simp [leftPetrieV, Bool.or_eq_true] at hu
      rcases hu with ((h | h) | h) | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr h.symm))
    have hw' : w = v0 ∨ w = v1 ∨ w = v2 ∨ w = v3 := by
      simp [leftPetrieV, Bool.or_eq_true] at hw
      rcases hw with ((h | h) | h) | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr h.symm))
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl
    · exact ⟨[v0], rfl, rfl, by simp [hv0], fun k hk => by simp at hk⟩
    · exact ⟨[v0, v1], rfl, rfl, by simp [hv0, hv1], fun k hk => by
        match k with | 0 => exact step01 | _ + 1 => simp at hk; omega⟩
    · exact ⟨[v0, v1, v2], rfl, rfl, by simp [hv0, hv1, hv2], fun k hk => by
        match k with | 0 => exact step01 | 1 => exact step12 | _ + 2 => simp at hk; omega⟩
    · exact ⟨[v0, v1, v2, v3], rfl, rfl, by simp [hv0, hv1, hv2, hv3], fun k hk => by
        match k with | 0 => exact step01 | 1 => exact step12 | 2 => exact step23 | _ + 3 => simp at hk; omega⟩
    · exact ⟨[v1, v2, v3, v0], rfl, rfl, by simp [hv0, hv1, hv2, hv3], fun k hk => by
        match k with | 0 => exact step12 | 1 => exact step23 | 2 => exact step30 | _ + 3 => simp at hk; omega⟩
    · exact ⟨[v1], rfl, rfl, by simp [hv1], fun k hk => by simp at hk⟩
    · exact ⟨[v1, v2], rfl, rfl, by simp [hv1, hv2], fun k hk => by
        match k with | 0 => exact step12 | _ + 1 => simp at hk; omega⟩
    · exact ⟨[v1, v2, v3], rfl, rfl, by simp [hv1, hv2, hv3], fun k hk => by
        match k with | 0 => exact step12 | 1 => exact step23 | _ + 2 => simp at hk; omega⟩
    · exact ⟨[v2, v3, v0], rfl, rfl, by simp [hv0, hv2, hv3], fun k hk => by
        match k with | 0 => exact step23 | 1 => exact step30 | _ + 2 => simp at hk; omega⟩
    · exact ⟨[v2, v3, v0, v1], rfl, rfl, by simp [hv0, hv1, hv2, hv3], fun k hk => by
        match k with | 0 => exact step23 | 1 => exact step30 | 2 => exact step01 | _ + 3 => simp at hk; omega⟩
    · exact ⟨[v2], rfl, rfl, by simp [hv2], fun k hk => by simp at hk⟩
    · exact ⟨[v2, v3], rfl, rfl, by simp [hv2, hv3], fun k hk => by
        match k with | 0 => exact step23 | _ + 1 => simp at hk; omega⟩
    · exact ⟨[v3, v0], rfl, rfl, by simp [hv0, hv3], fun k hk => by
        match k with | 0 => exact step30 | _ + 1 => simp at hk; omega⟩
    · exact ⟨[v3, v0, v1], rfl, rfl, by simp [hv0, hv1, hv3], fun k hk => by
        match k with | 0 => exact step30 | 1 => exact step01 | _ + 2 => simp at hk; omega⟩
    · exact ⟨[v3, v0, v1, v2], rfl, rfl, by simp [hv0, hv1, hv2, hv3], fun k hk => by
        match k with | 0 => exact step30 | 1 => exact step01 | 2 => exact step12 | _ + 3 => simp at hk; omega⟩
    · exact ⟨[v3], rfl, rfl, by simp [hv3], fun k hk => by simp at hk⟩

/-- Every right Petrie path of `K` has 3 distinct vertices, 6 distinct edges,
    and every vertex in it has degree 4 (not 2). -/
theorem right_petrie_counts_and_deg4 (i : Fin 240) (hi : isEvenIdx i = true) :
    ((finList 5).filter (rightPetrieV i)).length = 3 ∧
    ((finList 20).filter (rightPetrieE i)).length = 6 ∧
    ((finList 20).filter (fun e => rightPetrieE i e && ve (flagV i) e)).length = 4 := by
  have h := forall_fin240 (fun i : Fin 240 =>
    !(isEvenIdx i) ||
    ((((finList 5).filter (rightPetrieV i)).length == 3) &&
     (((finList 20).filter (rightPetrieE i)).length == 6) &&
     (((finList 20).filter (fun e => rightPetrieE i e && ve (flagV i) e)).length == 4))) (by decide) i
  simp [hi, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **No right Petrie path of `K` is a polygon.** -/
theorem right_petrie_not_polygon (i : Fin 240) (hi : isEvenIdx i = true) :
    ¬ IsPolygon (rightPetrieV i) (rightPetrieE i) := by
  intro hpoly
  have hv : rightPetrieV i (flagV i) = true := by simp [rightPetrieV]
  have hdeg2 := hpoly.vert_deg_two (flagV i) hv
  have ⟨_, _, hdeg4⟩ := right_petrie_counts_and_deg4 i hi
  omega

/-! ## Section 9: Main Theorem Resolving Pellicer (2012) Problem 9 -/

/-- **Main Theorem (Affirmative Resolution of Pellicer 2012, Problem 9).**
    The explicit 48-face, 240-flag poset `K` is an abstract chiral 4-polytope of
    Schläfli type `{4, 4, 3}` such that:
    1. `(Face, Face.leq)` is a bounded graded poset satisfying the diamond condition
       and strong flag-connectivity;
    2. `K` is chiral under its full automorphism group `PosetAut` (two flag orbits of
       size 120, with no automorphism mapping any flag to an adjacent flag);
    3. Every left Petrie path of `K` (from any flag in the base orbit) is a polygon (4-gon);
    4. No right Petrie path of `K` (from any flag in the base orbit) is a polygon
       (each has 3 vertices, 6 edges, and vertex degree 4). -/
theorem pellicer_2012_problem_9 :
    (∀ x, Face.leq x x = true) ∧
    (∀ x y, Face.leq x y = true → Face.leq y x = true → x = y) ∧
    (∀ x y z, Face.leq x y = true → Face.leq y z = true → Face.leq x z = true) ∧
    (∀ x z, Face.leq x z = true → z.rank - x.rank = 2 → (betweenList x z).length = 2) ∧
    (∀ Φ Φ' : Flag, StrongChain Φ Φ' Φ Φ') ∧
    (∀ i : Fin 240, ∃ α : PosetAut,
      α.actFlag (mkFlag i) = mkFlag (if isEvenIdx i then baseIdx else oddBaseIdx)) ∧
    (∀ (α : PosetAut) (r : Fin 4) (i : Fin 240), α.actFlag (mkFlag i) ≠ mkFlag (adj r i)) ∧
    (∀ i : Fin 240, isEvenIdx i = true → IsPolygon (leftPetrieV i) (leftPetrieE i)) ∧
    (∀ i : Fin 240, isEvenIdx i = true → ¬ IsPolygon (rightPetrieV i) (rightPetrieE i)) :=
  ⟨leq_refl,
   fun _ _ => leq_antisymm,
   fun _ _ _ => leq_trans,
   fun _ _ => diamond_condition,
   strong_flag_connected,
   orbit_transitive,
   no_aut_to_adjacent,
   left_petrie_is_polygon,
   right_petrie_not_polygon⟩

end PellicerProblem9

#print axioms PellicerProblem9.pellicer_2012_problem_9
