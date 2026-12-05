import Std

namespace FiniteOverlap

/-- Labels at the zero-based positions of a word. A true label belongs to A. -/
abbrev Word := Nat → Bool

def balanced (n : Nat) (f : Word) : Prop := ((List.range (2*n)).filter f).length = n

/-- Lower endpoints of all pairs at a given unsigned separation and orientation. -/
def starts (n : Nat) (f : Word) (d : Nat) (up : Bool) : List Nat :=
  (List.range (2*n-d)).filter fun i => (f (i+d) == up) && (f i == !up)

def pairs (n : Nat) (f : Word) : Int → List (Nat × Nat)
  | .ofNat d => (starts n f d true).map fun i => (i+d,i)
  | .negSucc d => (starts n f (d+1) false).map fun i => (i,i+(d+1))

theorem pair_spec (n : Nat) (f : Word) (k : Int) (a b : Nat) :
    (a,b) ∈ pairs n f k ↔
    a < 2*n ∧ b < 2*n ∧ f a = true ∧ f b = false ∧ (a : Int) - (b : Int) = k := by
  cases k with
  | ofNat d =>
    simp [pairs, starts, List.mem_map]
    constructor
    · rintro ⟨⟨hi,hf,hg⟩,ha⟩
      subst a
      exact ⟨by omega,by omega,hf,hg,by omega⟩
    · rintro ⟨ha,hb,hf,hg,hd⟩
      have e : a = b+d := by omega
      subst a
      exact ⟨⟨by omega,hf,hg⟩,rfl⟩
  | negSucc d =>
    simp [pairs, starts, List.mem_map]
    constructor
    · rintro ⟨i,⟨hi,hg,hf⟩,ha,hb⟩
      subst a; subst b
      exact ⟨by omega,by omega,hf,hg,by omega⟩
    · rintro ⟨ha,hb,hf,hg,hd⟩
      have e : b = a+(d+1) := by omega
      subst b
      exact ⟨a,⟨by omega,hg,hf⟩,rfl,rfl⟩

def bound (n : Nat) (f : Word) (m : Nat) : Prop := ∀ k, (pairs n f k).length ≤ m

theorem distinct_pairs (n : Nat) (f : Word) (k : Int) : (pairs n f k).Nodup := by
  have h (d : Nat) (up : Bool) : (starts n f d up).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  cases k with
  | ofNat d =>
    apply List.pairwise_map.mpr
    exact (h d true).imp (fun hne he => hne (congrArg Prod.snd he))
  | negSucc d =>
    apply List.pairwise_map.mpr
    exact (h (d+1) false).imp (fun hne he => hne (congrArg Prod.fst he))

def capCheck (n : Nat) (f : Word) (m : Nat) : Bool :=
  (List.range (2*n)).all fun d =>
    decide ((starts n f d true).length ≤ m) && decide ((starts n f d false).length ≤ m)

theorem bound_of_check (h : capCheck n f m = true) : bound n f m := by
  have hg (d : Nat) (hd : d < 2*n) :
      (starts n f d true).length ≤ m ∧ (starts n f d false).length ≤ m := by
    have t := List.all_eq_true.mp h d (List.mem_range.mpr hd)
    simpa using t
  intro k
  cases k with
  | ofNat d =>
    by_cases hd : d < 2*n
    · simpa [pairs] using (hg d hd).1
    · have zero : 2*n-d = 0 := by omega
      simp [pairs,starts,zero]
  | negSucc d =>
    by_cases hd : d+1 < 2*n
    · simpa [pairs] using (hg (d+1) hd).2
    · have zero : 2*n-(d+1) = 0 := by omega
      simp [pairs,starts,zero]

/-- The finite consequence of White's external theorem, proved from dilation
in the accompanying mathematical argument. This is an explicit hypothesis. -/
def WhiteFloor : Prop :=
  ∀ n m (f : Word), balanced n f → bound n f m → 379005*n ≤ 1000000*m

def exactValue (n m : Nat) : Prop :=
  (∃ f, balanced n f ∧ bound n f m) ∧ ∀ f s, balanced n f → bound n f s → m ≤ s

def feasible (n m : Nat) : Prop := ∃ f, balanced n f ∧ bound n f m

theorem certify (white : WhiteFloor) (hu : feasible n m)
    (lower : ∀ s : Nat, 379005*n ≤ 1000000*s → m ≤ s) : exactValue n m :=
  ⟨hu,fun f s hb hs => lower s (white n s f hb hs)⟩

private theorem upper (n m mask : Nat) (hb : balanced n mask.testBit)
    (hc : capCheck n mask.testBit m = true) : feasible n m :=
  ⟨mask.testBit,hb,bound_of_check hc⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The low bit of each integer is the first letter of the associated word.
The upper bounds use no analytical premises. -/
theorem upper_table : feasible 35 14 ∧ feasible 37 15 ∧ feasible 38 15 ∧
    feasible 43 17 ∧ feasible 48 19 ∧ feasible 53 21 := by
  refine ⟨upper _ _ 0x3fb6c1a00288c94bff ?_ ?_, upper _ _ 0x3ff70a94240120a3dff ?_ ?_,
    upper _ _ 0xffe64a81801118cb5ff ?_ ?_, upper _ _ 0x3ffc95a230020921cac7ff ?_ ?_,
    upper _ _ 0xffdca7822c04048642d537ff ?_ ?_, upper _ _ 0x3ff7c69a8621100116097156fff ?_ ?_⟩
  all_goals first | (unfold balanced; decide) | decide

/-- At these three orders the lower bounds are verified by the separate
finite matrix and enumeration certificates. -/
theorem upper_34 : feasible 34 14 := by
  apply upper 34 14 0xfe3b34a00052cdc7f
  · unfold balanced; decide
  · decide

theorem upper_42 : feasible 42 17 := by
  apply upper 42 17 0xfff25688c00824872b3ff
  · unfold balanced; decide
  · decide

theorem upper_63 : feasible 63 25 := by
  apply upper 63 25 0x3ffbb6dc09aa400044820d88aca5ffff
  · unfold balanced; decide
  · decide

theorem exact_table (white : WhiteFloor) : exactValue 35 14 ∧ exactValue 37 15 ∧
    exactValue 38 15 ∧ exactValue 43 17 ∧ exactValue 48 19 ∧ exactValue 53 21 := by
  obtain ⟨a,b,c,d,e,f⟩ := upper_table
  exact ⟨certify white a (by omega), certify white b (by omega), certify white c (by omega),
    certify white d (by omega), certify white e (by omega), certify white f (by omega)⟩

end FiniteOverlap
