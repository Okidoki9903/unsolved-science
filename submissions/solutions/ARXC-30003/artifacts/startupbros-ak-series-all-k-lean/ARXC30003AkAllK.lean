/-
ARXC-30003. The final theorem, `ARXC30003All.arxc30003_Ak_all_k`, states Parts 1 and 2 of
the theorem in the merged write-up of PR #317 (@Brean0) for every `k ≥ 1`. Core Lean 4, no
imports.
The transition table `da`/`db` is transcribed from that write-up.
The theorem statements follow the shape of the merged Lean file from PR #575.
-/

set_option linter.deprecated false

namespace ARXC30003All

def da (k i : Nat) : Nat :=
  if i = 0 then 0
  else if 1 ≤ i ∧ i ≤ 2*k+3 ∧ i % 2 = 1 then i+1
  else if 1 < i ∧ i < 2*k+3 ∧ i % 2 = 0 then i-1
  else if 2*k+4 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 0 then i+1
  else if 2*k+7 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 1 then i-1
  else if i = 2*k+5 then 3
  else if i = 3*k+5 ∧ i % 2 = 0 then 3*k+5
  else i

def db (k i : Nat) : Nat :=
  if i < 2*k+3 ∧ i % 2 = 0 then i+1
  else if 0 < i ∧ i ≤ 2*k+3 ∧ i % 2 = 1 then i-1
  else if 2*k+5 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 1 then i+1
  else if 2*k+6 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 0 then i-1
  else if i = 2*k+4 then 2
  else if i = 3*k+5 ∧ i % 2 = 1 then 3*k+5
  else i

def step (k i : Nat) : Bool → Nat
  | true => da k i
  | false => db k i

def run (k : Nat) : Nat → List Bool → Nat
  | i, [] => i
  | i, c :: w => run k (step k i c) w

def pw (u : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => u ++ pw u n

def wk (k : Nat) : List Bool := pw [false, true] (k+2) ++ pw [true, false] (k+2)

theorem run_append (k : Nat) : ∀ (u v : List Bool) (i : Nat), run k i (u ++ v) = run k (run k i u) v
  | [], _, _ => rfl
  | c :: u, v, i => run_append k u v (step k i c)

theorem da_cases (k i v : Nat) (hi : i < 3*k+6) (hv : da k i = v) :
    (i = 0 ∧ v = 0) ∨
    (1 ≤ i ∧ i ≤ 2*k+3 ∧ i % 2 = 1 ∧ v = i+1) ∨
    (1 < i ∧ i < 2*k+3 ∧ i % 2 = 0 ∧ v = i-1) ∨
    (2*k+4 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 0 ∧ v = i+1) ∨
    (2*k+7 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 1 ∧ v = i-1) ∨
    (i = 2*k+5 ∧ v = 3) ∨
    (i = 3*k+5 ∧ i % 2 = 0 ∧ v = 3*k+5) := by
  subst hv
  by_cases c1 : i = 0
  · exact Or.inl ⟨c1, by unfold da; rw [if_pos c1]⟩
  by_cases c2 : 1 ≤ i ∧ i ≤ 2*k+3 ∧ i % 2 = 1
  · exact Or.inr (Or.inl ⟨c2.1, c2.2.1, c2.2.2, by unfold da; rw [if_neg c1, if_pos c2]⟩)
  by_cases c3 : 1 < i ∧ i < 2*k+3 ∧ i % 2 = 0
  · exact Or.inr (Or.inr (Or.inl ⟨c3.1, c3.2.1, c3.2.2, by unfold da; rw [if_neg c1, if_neg c2, if_pos c3]⟩))
  by_cases c4 : 2*k+4 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c4.1, c4.2.1, c4.2.2, by unfold da; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]⟩)))
  by_cases c5 : 2*k+7 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c5.1, c5.2.1, c5.2.2, by unfold da; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]⟩))))
  by_cases c6 : i = 2*k+5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c6, by unfold da; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6]⟩)))))
  by_cases c7 : i = 3*k+5 ∧ i % 2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c7.1, c7.2, by unfold da; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_pos c7]⟩)))))
  exfalso
  omega

theorem db_cases (k i v : Nat) (hi : i < 3*k+6) (hv : db k i = v) :
    (i < 2*k+3 ∧ i % 2 = 0 ∧ v = i+1) ∨
    (0 < i ∧ i ≤ 2*k+3 ∧ i % 2 = 1 ∧ v = i-1) ∨
    (2*k+5 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 1 ∧ v = i+1) ∨
    (2*k+6 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 0 ∧ v = i-1) ∨
    (i = 2*k+4 ∧ v = 2) ∨
    (i = 3*k+5 ∧ i % 2 = 1 ∧ v = 3*k+5) := by
  subst hv
  by_cases c1 : i < 2*k+3 ∧ i % 2 = 0
  · exact Or.inl ⟨c1.1, c1.2, by unfold db; rw [if_pos c1]⟩
  by_cases c2 : 0 < i ∧ i ≤ 2*k+3 ∧ i % 2 = 1
  · exact Or.inr (Or.inl ⟨c2.1, c2.2.1, c2.2.2, by unfold db; rw [if_neg c1, if_pos c2]⟩)
  by_cases c3 : 2*k+5 ≤ i ∧ i < 3*k+5 ∧ i % 2 = 1
  · exact Or.inr (Or.inr (Or.inl ⟨c3.1, c3.2.1, c3.2.2, by unfold db; rw [if_neg c1, if_neg c2, if_pos c3]⟩))
  by_cases c4 : 2*k+6 ≤ i ∧ i ≤ 3*k+5 ∧ i % 2 = 0
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c4.1, c4.2.1, c4.2.2, by unfold db; rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]⟩)))
  by_cases c5 : i = 2*k+4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c5, by unfold db; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]⟩))))
  by_cases c6 : i = 3*k+5 ∧ i % 2 = 1
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c6.1, c6.2, by unfold db; rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6]⟩))))
  exfalso
  omega

theorem da_lt (k i : Nat) (h : i < 3*k+6) : da k i < 3*k+6 := by
  rcases da_cases k i (da k i) h rfl with h1|h1|h1|h1|h1|h1|h1 <;> omega

theorem db_lt (k i : Nat) (h : i < 3*k+6) : db k i < 3*k+6 := by
  rcases db_cases k i (db k i) h rfl with h1|h1|h1|h1|h1|h1 <;> omega

theorem step_lt (k i : Nat) (c : Bool) (h : i < 3*k+6) : step k i c < 3*k+6 := by
  cases c
  · exact db_lt k i h
  · exact da_lt k i h

theorem run_lt (k : Nat) : ∀ (w : List Bool) (i : Nat), i < 3*k+6 → run k i w < 3*k+6
  | [], _, h => h
  | c :: w, i, h => run_lt k w (step k i c) (step_lt k i c h)

theorem da0 (k : Nat) : da k 0 = 0 := by unfold da; simp
theorem db0 (k : Nat) : db k 0 = 1 := by
  unfold db
  split <;> omega
theorem da1 (k : Nat) : da k 1 = 2 := by
  unfold da
  split
  · omega
  split <;> omega
theorem db1 (k : Nat) : db k 1 = 0 := by
  unfold db
  split
  · omega
  split <;> omega
theorem da2 (k : Nat) : da k 2 = 1 := by
  unfold da
  split
  · omega
  split
  · omega
  split <;> omega
theorem db2 (k : Nat) : db k 2 = 3 := by
  unfold db
  split <;> omega

def levO (k x y : Nat) : Nat :=
  if 3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4 then 1
  else if 4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x then x-3
  else if k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x then x-3
  else if 4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x then x-2
  else if k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x then 2*k+5-x
  else if 1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x then 2*k+5-x
  else if 2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2 then x-2
  else if 3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1 then x-2
  else if 2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2 then 2*k+4
  else if 2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x then x+2*k+3
  else if k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x then 4*k+8-x
  else if 3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x then 4*k+8-x
  else if 3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2 then 4*k+8-x
  else 4*k+6

def lev (k x y : Nat) : Nat := if x < y then levO k x y else levO k y x

theorem levO_P1 (k x y : Nat) (hk : 1 ≤ k) (h1 : 3 ≤ x) (h2 : x ≤ 3) (h3 : y = 2*k+4) :
    levO k x y = 1 := by
  unfold levO
  rw [if_pos (show (3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega)]

theorem levO_F2a (k x y : Nat) (hk : 1 ≤ k) (h1 : 4 ≤ x) (h2 : x ≤ k+4) (h3 : y = 2*k+1+x) :
    levO k x y = x-3 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_pos (show (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega)]

theorem levO_F2b (k x y : Nat) (hk : 1 ≤ k) (h1 : k+5 ≤ x) (h2 : x ≤ 2*k+3) (h3 : y = 4*k+10-x) :
    levO k x y = x-3 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_pos (show (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega)]

theorem levO_F1 (k x y : Nat) (hk : 1 ≤ k) (h1 : 4 ≤ x) (h2 : x ≤ k+3) (h3 : y = 2*k+7-x) :
    levO k x y = x-2 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_pos (show (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega)]

theorem levO_F3a (k x y : Nat) (hk : 1 ≤ k) (h1 : k+3 ≤ x) (h2 : x ≤ 2*k+3) (h3 : y = 4*k+8-x) :
    levO k x y = 2*k+5-x := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_pos (show (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega)]

theorem levO_F3b (k x y : Nat) (hk : 1 ≤ k) (h1 : 1 ≤ x) (h2 : x ≤ k+2) (h3 : y = 2*k+3+x) :
    levO k x y = 2*k+5-x := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_pos (show (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega)]

theorem levO_S1a (k x y : Nat) (hk : 1 ≤ k) (h1 : 2*k+5 ≤ x) (h2 : x ≤ 3*k+3) (h3 : y = x+2) :
    levO k x y = x-2 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_pos (show (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega)]

theorem levO_S1b (k x y : Nat) (hk : 1 ≤ k) (h1 : 3*k+4 ≤ x) (h2 : x ≤ 3*k+4) (h3 : y = x+1) :
    levO k x y = x-2 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_neg (show ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega), if_pos (show (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) by omega)]

theorem levO_S0 (k x y : Nat) (hk : 1 ≤ k) (h1 : 2*k+4 ≤ x) (h2 : x ≤ 2*k+4) (h3 : y = x+2) :
    levO k x y = 2*k+4 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_neg (show ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega), if_neg (show ¬(3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) by omega), if_pos (show (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) by omega)]

theorem levO_F2A (k x y : Nat) (hk : 1 ≤ k) (h1 : 2 ≤ x) (h2 : x ≤ k+2) (h3 : y = 2*k+5-x) :
    levO k x y = x+2*k+3 := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_neg (show ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega), if_neg (show ¬(3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) by omega), if_neg (show ¬(2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) by omega), if_pos (show (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) by omega)]

theorem levO_F2Ba (k x y : Nat) (hk : 1 ≤ k) (h1 : k+1 ≤ x) (h2 : x ≤ 2*k+1) (h3 : y = 4*k+6-x) :
    levO k x y = 4*k+8-x := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_neg (show ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega), if_neg (show ¬(3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) by omega), if_neg (show ¬(2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) by omega), if_neg (show ¬(2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) by omega), if_pos (show (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) by omega)]

theorem levO_F2Bb (k x y : Nat) (hk : 1 ≤ k) (h1 : 3 ≤ x) (h2 : x ≤ k) (h3 : y = 2*k+5+x) :
    levO k x y = 4*k+8-x := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_neg (show ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega), if_neg (show ¬(3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) by omega), if_neg (show ¬(2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) by omega), if_neg (show ¬(2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) by omega), if_neg (show ¬(k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) by omega), if_pos (show (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) by omega)]

theorem levO_F2C (k x y : Nat) (hk : 1 ≤ k) (h1 : 3 ≤ x) (h2 : x ≤ 2*k+2) (h3 : y = x+2) :
    levO k x y = 4*k+8-x := by
  unfold levO
  rw [if_neg (show ¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) by omega), if_neg (show ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) by omega), if_neg (show ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) by omega), if_neg (show ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) by omega), if_neg (show ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) by omega), if_neg (show ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) by omega), if_neg (show ¬(3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) by omega), if_neg (show ¬(2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) by omega), if_neg (show ¬(2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) by omega), if_neg (show ¬(k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) by omega), if_neg (show ¬(3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) by omega), if_pos (show (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) by omega)]

theorem levO_cases (k x y : Nat) :
    levO k x y = 4*k+6 ∨
    ((3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) ∧ levO k x y = 1) ∨
    ((4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) ∧ levO k x y = x-3) ∨
    ((k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) ∧ levO k x y = x-3) ∨
    ((4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) ∧ levO k x y = x-2) ∨
    ((k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) ∧ levO k x y = 2*k+5-x) ∨
    ((1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) ∧ levO k x y = 2*k+5-x) ∨
    ((2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) ∧ levO k x y = x-2) ∨
    ((3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) ∧ levO k x y = x-2) ∨
    ((2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) ∧ levO k x y = 2*k+4) ∨
    ((2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) ∧ levO k x y = x+2*k+3) ∨
    ((k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) ∧ levO k x y = 4*k+8-x) ∨
    ((3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) ∧ levO k x y = 4*k+8-x) ∨
    ((3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) ∧ levO k x y = 4*k+8-x) := by
  by_cases h0 : (3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4)
  · exact Or.inr (Or.inl ⟨h0, by unfold levO; rw [if_pos h0]⟩)
  by_cases h1 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by unfold levO; rw [if_neg h0, if_pos h1]⟩))
  by_cases h2 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, by unfold levO; rw [if_neg h0, if_neg h1, if_pos h2]⟩)))
  by_cases h3 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]⟩))))
  by_cases h4 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]⟩)))))
  by_cases h5 : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]⟩))))))
  by_cases h6 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]⟩)))))))
  by_cases h7 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]⟩))))))))
  by_cases h8 : (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]⟩)))))))))
  by_cases h9 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]⟩))))))))))
  by_cases h10 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h10, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]⟩)))))))))))
  by_cases h11 : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h11, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]⟩))))))))))))
  by_cases h12 : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h12, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_pos h12]⟩)))))))))))))
  exact Or.inl (by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12])

theorem levO_cases' (k x y : Nat) :
    ((¬(3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) ∧ ¬(4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) ∧ ¬(k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) ∧ ¬(4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) ∧ ¬(k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) ∧ ¬(1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) ∧ ¬(2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) ∧ ¬(3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) ∧ ¬(2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) ∧ ¬(2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) ∧ ¬(k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) ∧ ¬(3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) ∧ ¬(3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2)) ∧ levO k x y = 4*k+6) ∨
    ((3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) ∧ levO k x y = 1) ∨
    ((4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) ∧ levO k x y = x-3) ∨
    ((k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) ∧ levO k x y = x-3) ∨
    ((4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) ∧ levO k x y = x-2) ∨
    ((k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) ∧ levO k x y = 2*k+5-x) ∨
    ((1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) ∧ levO k x y = 2*k+5-x) ∨
    ((2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) ∧ levO k x y = x-2) ∨
    ((3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) ∧ levO k x y = x-2) ∨
    ((2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) ∧ levO k x y = 2*k+4) ∨
    ((2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) ∧ levO k x y = x+2*k+3) ∨
    ((k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) ∧ levO k x y = 4*k+8-x) ∨
    ((3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) ∧ levO k x y = 4*k+8-x) ∨
    ((3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) ∧ levO k x y = 4*k+8-x) := by
  by_cases h0 : (3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4)
  · exact Or.inr (Or.inl ⟨h0, by unfold levO; rw [if_pos h0]⟩)
  by_cases h1 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, by unfold levO; rw [if_neg h0, if_pos h1]⟩))
  by_cases h2 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, by unfold levO; rw [if_neg h0, if_neg h1, if_pos h2]⟩)))
  by_cases h3 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]⟩))))
  by_cases h4 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]⟩)))))
  by_cases h5 : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]⟩))))))
  by_cases h6 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]⟩)))))))
  by_cases h7 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]⟩))))))))
  by_cases h8 : (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_pos h8]⟩)))))))))
  by_cases h9 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_pos h9]⟩))))))))))
  by_cases h10 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h10, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_pos h10]⟩)))))))))))
  by_cases h11 : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h11, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_pos h11]⟩))))))))))))
  by_cases h12 : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h12, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_pos h12]⟩)))))))))))))
  exact Or.inl ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, by unfold levO; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8, if_neg h9, if_neg h10, if_neg h11, if_neg h12]⟩

theorem levO_le_cap (k x y : Nat) (hk : 1 ≤ k) : levO k x y ≤ 4*k+6 := by
  rcases levO_cases k x y with e | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ <;> omega

theorem lev_lt (k x y : Nat) (h : x < y) : lev k x y = levO k x y := if_pos h
theorem lev_gt (k x y : Nat) (h : y < x) : lev k x y = levO k y x := if_neg (by omega)
theorem lev_comm (k x y : Nat) (h : x ≠ y) : lev k x y = lev k y x := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · rw [lev_lt k x y h, lev_gt k y x h]
  · rw [lev_gt k x y h, lev_lt k y x h]

theorem lev_cases (k x y : Nat) (hne : x ≠ y) :
    lev k x y = 4*k+6 ∨
    (x < y ∧ (3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) ∧ lev k x y = 1) ∨
    (x < y ∧ (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) ∧ lev k x y = x-3) ∨
    (x < y ∧ (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) ∧ lev k x y = x-3) ∨
    (x < y ∧ (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) ∧ lev k x y = x-2) ∨
    (x < y ∧ (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) ∧ lev k x y = 2*k+5-x) ∨
    (x < y ∧ (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) ∧ lev k x y = 2*k+5-x) ∨
    (x < y ∧ (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) ∧ lev k x y = x-2) ∨
    (x < y ∧ (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) ∧ lev k x y = x-2) ∨
    (x < y ∧ (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) ∧ lev k x y = 2*k+4) ∨
    (x < y ∧ (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) ∧ lev k x y = x+2*k+3) ∨
    (x < y ∧ (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) ∧ lev k x y = 4*k+8-x) ∨
    (x < y ∧ (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) ∧ lev k x y = 4*k+8-x) ∨
    (x < y ∧ (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) ∧ lev k x y = 4*k+8-x) ∨
    (y < x ∧ (3 ≤ y ∧ y ≤ 3 ∧ x = 2*k+4) ∧ lev k x y = 1) ∨
    (y < x ∧ (4 ≤ y ∧ y ≤ k+4 ∧ x = 2*k+1+y) ∧ lev k x y = y-3) ∨
    (y < x ∧ (k+5 ≤ y ∧ y ≤ 2*k+3 ∧ x = 4*k+10-y) ∧ lev k x y = y-3) ∨
    (y < x ∧ (4 ≤ y ∧ y ≤ k+3 ∧ x = 2*k+7-y) ∧ lev k x y = y-2) ∨
    (y < x ∧ (k+3 ≤ y ∧ y ≤ 2*k+3 ∧ x = 4*k+8-y) ∧ lev k x y = 2*k+5-y) ∨
    (y < x ∧ (1 ≤ y ∧ y ≤ k+2 ∧ x = 2*k+3+y) ∧ lev k x y = 2*k+5-y) ∨
    (y < x ∧ (2*k+5 ≤ y ∧ y ≤ 3*k+3 ∧ x = y+2) ∧ lev k x y = y-2) ∨
    (y < x ∧ (3*k+4 ≤ y ∧ y ≤ 3*k+4 ∧ x = y+1) ∧ lev k x y = y-2) ∨
    (y < x ∧ (2*k+4 ≤ y ∧ y ≤ 2*k+4 ∧ x = y+2) ∧ lev k x y = 2*k+4) ∨
    (y < x ∧ (2 ≤ y ∧ y ≤ k+2 ∧ x = 2*k+5-y) ∧ lev k x y = y+2*k+3) ∨
    (y < x ∧ (k+1 ≤ y ∧ y ≤ 2*k+1 ∧ x = 4*k+6-y) ∧ lev k x y = 4*k+8-y) ∨
    (y < x ∧ (3 ≤ y ∧ y ≤ k ∧ x = 2*k+5+y) ∧ lev k x y = 4*k+8-y) ∨
    (y < x ∧ (3 ≤ y ∧ y ≤ 2*k+2 ∧ x = y+2) ∧ lev k x y = 4*k+8-y) := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [lev_lt k x y h]
    rcases levO_cases k x y with e | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨h, c, e⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))
  · rw [lev_gt k x y h]
    rcases levO_cases k y x with e | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, c, e⟩)))))))))))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, c, e⟩))))))))))))))))))))))))))

theorem mergeA (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (h : da k x = da k y) : levO k x y ≤ 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
  rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
  first | omega | (rw [levO_F2a k x y hk (by omega) (by omega) (by omega)]; omega)

theorem lipA_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (3 ≤ (da k x) ∧ (da k x) ≤ 3 ∧ (da k y) = 2*k+4) ∧ lev k (da k x) (da k y) = 1)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F1 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) <;> first | (rw [levO_F1 k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_2 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (4 ≤ (da k x) ∧ (da k x) ≤ k+4 ∧ (da k y) = 2*k+1+(da k x)) ∧ lev k (da k x) (da k y) = (da k x)-3)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_P1 k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4) <;> by_cases c1 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) <;> by_cases c2 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) <;> first | (rw [levO_P1 k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2a k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (rw [levO_F2b k x y hk c2.1 c2.2.1 c2.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_3 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (k+5 ≤ (da k x) ∧ (da k x) ≤ 2*k+3 ∧ (da k y) = 4*k+10-(da k x)) ∧ lev k (da k x) (da k y) = (da k x)-3)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) <;> by_cases c1 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) <;> first | (rw [levO_F2a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_4 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (4 ≤ (da k x) ∧ (da k x) ≤ k+3 ∧ (da k y) = 2*k+7-(da k x)) ∧ lev k (da k x) (da k y) = (da k x)-2)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F1 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) <;> first | (rw [levO_F1 k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_5 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (k+3 ≤ (da k x) ∧ (da k x) ≤ 2*k+3 ∧ (da k y) = 4*k+8-(da k x)) ∧ lev k (da k x) (da k y) = 2*k+5-(da k x))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F3a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F3b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) <;> by_cases c1 : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) <;> first | (rw [levO_F3a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F3b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_6 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (1 ≤ (da k x) ∧ (da k x) ≤ k+2 ∧ (da k y) = 2*k+3+(da k x)) ∧ lev k (da k x) (da k y) = 2*k+5-(da k x))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F3a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F3b k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S1a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S1b k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2A k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) <;> by_cases c1 : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) <;> by_cases c2 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) <;> by_cases c3 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) <;> by_cases c4 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) <;> first | (rw [levO_F3a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F3b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (rw [levO_S1a k x y hk c2.1 c2.2.1 c2.2.2]; omega) | (rw [levO_S1b k x y hk c3.1 c3.2.1 c3.2.2]; omega) | (rw [levO_F2A k x y hk c4.1 c4.2.1 c4.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_7 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (2*k+5 ≤ (da k x) ∧ (da k x) ≤ 3*k+3 ∧ (da k y) = (da k x)+2) ∧ lev k (da k x) (da k y) = (da k x)-2)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_S1a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S1b k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S0 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) <;> by_cases c1 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) <;> by_cases c2 : (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) <;> first | (rw [levO_S1a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_S1b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (rw [levO_S0 k x y hk c2.1 c2.2.1 c2.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_8 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (3*k+4 ≤ (da k x) ∧ (da k x) ≤ 3*k+4 ∧ (da k y) = (da k x)+1) ∧ lev k (da k x) (da k y) = (da k x)-2)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_S1a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S0 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) <;> by_cases c1 : (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) <;> first | (rw [levO_S1a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_S0 k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_9 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (2*k+4 ≤ (da k x) ∧ (da k x) ≤ 2*k+4 ∧ (da k y) = (da k x)+2) ∧ lev k (da k x) (da k y) = 2*k+4)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) <;> by_cases c1 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) <;> first | (rw [levO_F2a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_10 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (2 ≤ (da k x) ∧ (da k x) ≤ k+2 ∧ (da k y) = 2*k+5-(da k x)) ∧ lev k (da k x) (da k y) = (da k x)+2*k+3)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2A k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) <;> first | (rw [levO_F2A k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_11 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (k+1 ≤ (da k x) ∧ (da k x) ≤ 2*k+1 ∧ (da k y) = 4*k+6-(da k x)) ∧ lev k (da k x) (da k y) = 4*k+8-(da k x))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2Ba k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2Bb k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2C k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) <;> by_cases c1 : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) <;> by_cases c2 : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) <;> first | (rw [levO_F2Ba k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2Bb k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (rw [levO_F2C k x y hk c2.1 c2.2.1 c2.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_12 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (3 ≤ (da k x) ∧ (da k x) ≤ k ∧ (da k y) = 2*k+5+(da k x)) ∧ lev k (da k x) (da k y) = 4*k+8-(da k x))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2Ba k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2Bb k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) <;> by_cases c1 : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) <;> first | (rw [levO_F2Ba k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2Bb k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_13 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k x) < (da k y) ∧ (3 ≤ (da k x) ∧ (da k x) ≤ 2*k+2 ∧ (da k y) = (da k x)+2) ∧ lev k (da k x) (da k y) = 4*k+8-(da k x))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2C k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) <;> first | (rw [levO_F2C k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_14 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (3 ≤ (da k y) ∧ (da k y) ≤ 3 ∧ (da k x) = 2*k+4) ∧ lev k (da k x) (da k y) = 1)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F3a k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) <;> first | (rw [levO_F3a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_15 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (4 ≤ (da k y) ∧ (da k y) ≤ k+4 ∧ (da k x) = 2*k+1+(da k y)) ∧ lev k (da k x) (da k y) = (da k y)-3)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_16 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (k+5 ≤ (da k y) ∧ (da k y) ≤ 2*k+3 ∧ (da k x) = 4*k+10-(da k y)) ∧ lev k (da k x) (da k y) = (da k y)-3)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_17 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (4 ≤ (da k y) ∧ (da k y) ≤ k+3 ∧ (da k x) = 2*k+7-(da k y)) ∧ lev k (da k x) (da k y) = (da k y)-2)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F1 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) <;> first | (rw [levO_F1 k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_18 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (k+3 ≤ (da k y) ∧ (da k y) ≤ 2*k+3 ∧ (da k x) = 4*k+8-(da k y)) ∧ lev k (da k x) (da k y) = 2*k+5-(da k y))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_19 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (1 ≤ (da k y) ∧ (da k y) ≤ k+2 ∧ (da k x) = 2*k+3+(da k y)) ∧ lev k (da k x) (da k y) = 2*k+5-(da k y))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_20 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (2*k+5 ≤ (da k y) ∧ (da k y) ≤ 3*k+3 ∧ (da k x) = (da k y)+2) ∧ lev k (da k x) (da k y) = (da k y)-2)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_21 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (3*k+4 ≤ (da k y) ∧ (da k y) ≤ 3*k+4 ∧ (da k x) = (da k y)+1) ∧ lev k (da k x) (da k y) = (da k y)-2)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_S1b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) <;> first | (rw [levO_S1b k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_22 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (2*k+4 ≤ (da k y) ∧ (da k y) ≤ 2*k+4 ∧ (da k x) = (da k y)+2) ∧ lev k (da k x) (da k y) = 2*k+4)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_23 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (2 ≤ (da k y) ∧ (da k y) ≤ k+2 ∧ (da k x) = 2*k+5-(da k y)) ∧ lev k (da k x) (da k y) = (da k y)+2*k+3)) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2Ba k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2A k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) <;> by_cases c1 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) <;> first | (rw [levO_F2Ba k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2A k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipA_24 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (k+1 ≤ (da k y) ∧ (da k y) ≤ 2*k+1 ∧ (da k x) = 4*k+6-(da k y)) ∧ lev k (da k x) (da k y) = 4*k+8-(da k y))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_25 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (3 ≤ (da k y) ∧ (da k y) ≤ k ∧ (da k x) = 2*k+5+(da k y)) ∧ lev k (da k x) (da k y) = 4*k+8-(da k y))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA_26 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((da k y) < (da k x) ∧ (3 ≤ (da k y) ∧ (da k y) ≤ 2*k+2 ∧ (da k x) = (da k y)+2) ∧ lev k (da k x) (da k y) = 4*k+8-(da k y))) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
    rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipA (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hm : da k x ≠ da k y) : levO k x y ≤ lev k (da k x) (da k y) + 1 := by
  rcases lev_cases k (da k x) (da k y) hm with hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL
  · have := levO_le_cap k x y hk; omega
  · exact lipA_1 k x y hk hx hy hxy hL
  · exact lipA_2 k x y hk hx hy hxy hL
  · exact lipA_3 k x y hk hx hy hxy hL
  · exact lipA_4 k x y hk hx hy hxy hL
  · exact lipA_5 k x y hk hx hy hxy hL
  · exact lipA_6 k x y hk hx hy hxy hL
  · exact lipA_7 k x y hk hx hy hxy hL
  · exact lipA_8 k x y hk hx hy hxy hL
  · exact lipA_9 k x y hk hx hy hxy hL
  · exact lipA_10 k x y hk hx hy hxy hL
  · exact lipA_11 k x y hk hx hy hxy hL
  · exact lipA_12 k x y hk hx hy hxy hL
  · exact lipA_13 k x y hk hx hy hxy hL
  · exact lipA_14 k x y hk hx hy hxy hL
  · exact lipA_15 k x y hk hx hy hxy hL
  · exact lipA_16 k x y hk hx hy hxy hL
  · exact lipA_17 k x y hk hx hy hxy hL
  · exact lipA_18 k x y hk hx hy hxy hL
  · exact lipA_19 k x y hk hx hy hxy hL
  · exact lipA_20 k x y hk hx hy hxy hL
  · exact lipA_21 k x y hk hx hy hxy hL
  · exact lipA_22 k x y hk hx hy hxy hL
  · exact lipA_23 k x y hk hx hy hxy hL
  · exact lipA_24 k x y hk hx hy hxy hL
  · exact lipA_25 k x y hk hx hy hxy hL
  · exact lipA_26 k x y hk hx hy hxy hL

theorem mergeB (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (h : db k x = db k y) : levO k x y ≤ 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
  rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
  first | omega | (rw [levO_P1 k x y hk (by omega) (by omega) (by omega)]; omega)

theorem lipB_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (3 ≤ (db k x) ∧ (db k x) ≤ 3 ∧ (db k y) = 2*k+4) ∧ lev k (db k x) (db k y) = 1)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_2 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (4 ≤ (db k x) ∧ (db k x) ≤ k+4 ∧ (db k y) = 2*k+1+(db k x)) ∧ lev k (db k x) (db k y) = (db k x)-3)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) <;> by_cases c1 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) <;> first | (rw [levO_F2a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_3 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (k+5 ≤ (db k x) ∧ (db k x) ≤ 2*k+3 ∧ (db k y) = 4*k+10-(db k x)) ∧ lev k (db k x) (db k y) = (db k x)-3)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x) <;> by_cases c1 : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x) <;> first | (rw [levO_F2a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_4 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (4 ≤ (db k x) ∧ (db k x) ≤ k+3 ∧ (db k y) = 2*k+7-(db k x)) ∧ lev k (db k x) (db k y) = (db k x)-2)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F1 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) <;> first | (rw [levO_F1 k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_5 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (k+3 ≤ (db k x) ∧ (db k x) ≤ 2*k+3 ∧ (db k y) = 4*k+8-(db k x)) ∧ lev k (db k x) (db k y) = 2*k+5-(db k x))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F3a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F3b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) <;> by_cases c1 : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) <;> first | (rw [levO_F3a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F3b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_6 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (1 ≤ (db k x) ∧ (db k x) ≤ k+2 ∧ (db k y) = 2*k+3+(db k x)) ∧ lev k (db k x) (db k y) = 2*k+5-(db k x))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F3a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F3b k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S0 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x) <;> by_cases c1 : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x) <;> by_cases c2 : (2*k+4 ≤ x ∧ x ≤ 2*k+4 ∧ y = x+2) <;> first | (rw [levO_F3a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F3b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (rw [levO_S0 k x y hk c2.1 c2.2.1 c2.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_7 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (2*k+5 ≤ (db k x) ∧ (db k x) ≤ 3*k+3 ∧ (db k y) = (db k x)+2) ∧ lev k (db k x) (db k y) = (db k x)-2)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_S1a k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_S1b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) <;> by_cases c1 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) <;> first | (rw [levO_S1a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_S1b k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_8 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (3*k+4 ≤ (db k x) ∧ (db k x) ≤ 3*k+4 ∧ (db k y) = (db k x)+1) ∧ lev k (db k x) (db k y) = (db k x)-2)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_S1a k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2) <;> first | (rw [levO_S1a k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_9 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (2*k+4 ≤ (db k x) ∧ (db k x) ≤ 2*k+4 ∧ (db k y) = (db k x)+2) ∧ lev k (db k x) (db k y) = 2*k+4)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_10 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (2 ≤ (db k x) ∧ (db k x) ≤ k+2 ∧ (db k y) = 2*k+5-(db k x)) ∧ lev k (db k x) (db k y) = (db k x)+2*k+3)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2A k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) <;> first | (rw [levO_F2A k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_11 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (k+1 ≤ (db k x) ∧ (db k x) ≤ 2*k+1 ∧ (db k y) = 4*k+6-(db k x)) ∧ lev k (db k x) (db k y) = 4*k+8-(db k x))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2Ba k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2Bb k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) <;> by_cases c1 : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) <;> first | (rw [levO_F2Ba k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2Bb k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_12 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (3 ≤ (db k x) ∧ (db k x) ≤ k ∧ (db k y) = 2*k+5+(db k x)) ∧ lev k (db k x) (db k y) = 4*k+8-(db k x))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2Ba k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2Bb k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x) <;> by_cases c1 : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x) <;> first | (rw [levO_F2Ba k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2Bb k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_13 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k x) < (db k y) ∧ (3 ≤ (db k x) ∧ (db k x) ≤ 2*k+2 ∧ (db k y) = (db k x)+2) ∧ lev k (db k x) (db k y) = 4*k+8-(db k x))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2C k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) <;> first | (rw [levO_F2C k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_14 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (3 ≤ (db k y) ∧ (db k y) ≤ 3 ∧ (db k x) = 2*k+4) ∧ lev k (db k x) (db k y) = 1)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_15 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (4 ≤ (db k y) ∧ (db k y) ≤ k+4 ∧ (db k x) = 2*k+1+(db k y)) ∧ lev k (db k x) (db k y) = (db k y)-3)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_16 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (k+5 ≤ (db k y) ∧ (db k y) ≤ 2*k+3 ∧ (db k x) = 4*k+10-(db k y)) ∧ lev k (db k x) (db k y) = (db k y)-3)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_17 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (4 ≤ (db k y) ∧ (db k y) ≤ k+3 ∧ (db k x) = 2*k+7-(db k y)) ∧ lev k (db k x) (db k y) = (db k y)-2)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F1 k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x) <;> first | (rw [levO_F1 k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_18 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (k+3 ≤ (db k y) ∧ (db k y) ≤ 2*k+3 ∧ (db k x) = 4*k+8-(db k y)) ∧ lev k (db k x) (db k y) = 2*k+5-(db k y))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_19 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (1 ≤ (db k y) ∧ (db k y) ≤ k+2 ∧ (db k x) = 2*k+3+(db k y)) ∧ lev k (db k x) (db k y) = 2*k+5-(db k y))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_20 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (2*k+5 ≤ (db k y) ∧ (db k y) ≤ 3*k+3 ∧ (db k x) = (db k y)+2) ∧ lev k (db k x) (db k y) = (db k y)-2)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_21 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (3*k+4 ≤ (db k y) ∧ (db k y) ≤ 3*k+4 ∧ (db k x) = (db k y)+1) ∧ lev k (db k x) (db k y) = (db k y)-2)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_S1b k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1) <;> first | (rw [levO_S1b k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_22 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (2*k+4 ≤ (db k y) ∧ (db k y) ≤ 2*k+4 ∧ (db k x) = (db k y)+2) ∧ lev k (db k x) (db k y) = 2*k+4)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_23 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (2 ≤ (db k y) ∧ (db k y) ≤ k+2 ∧ (db k x) = 2*k+5-(db k y)) ∧ lev k (db k x) (db k y) = (db k y)+2*k+3)) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega) | (rw [levO_F2C k x y hk (by omega) (by omega) (by omega)]; omega) | (rw [levO_F2A k x y hk (by omega) (by omega) (by omega)]; omega) | (by_cases c0 : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2) <;> by_cases c1 : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x) <;> first | (rw [levO_F2C k x y hk c0.1 c0.2.1 c0.2.2]; omega) | (rw [levO_F2A k x y hk c1.1 c1.2.1 c1.2.2]; omega) | (have := levO_le_cap k x y hk; omega))

theorem lipB_24 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (k+1 ≤ (db k y) ∧ (db k y) ≤ 2*k+1 ∧ (db k x) = 4*k+6-(db k y)) ∧ lev k (db k x) (db k y) = 4*k+8-(db k y))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_25 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (3 ≤ (db k y) ∧ (db k y) ≤ k ∧ (db k x) = 2*k+5+(db k y)) ∧ lev k (db k x) (db k y) = 4*k+8-(db k y))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB_26 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hL : ((db k y) < (db k x) ∧ (3 ≤ (db k y) ∧ (db k y) ≤ 2*k+2 ∧ (db k x) = (db k y)+2) ∧ lev k (db k x) (db k y) = 4*k+8-(db k y))) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
    rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
    first | omega | (have := levO_le_cap k x y hk; omega)

theorem lipB (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hm : db k x ≠ db k y) : levO k x y ≤ lev k (db k x) (db k y) + 1 := by
  rcases lev_cases k (db k x) (db k y) hm with hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL | hL
  · have := levO_le_cap k x y hk; omega
  · exact lipB_1 k x y hk hx hy hxy hL
  · exact lipB_2 k x y hk hx hy hxy hL
  · exact lipB_3 k x y hk hx hy hxy hL
  · exact lipB_4 k x y hk hx hy hxy hL
  · exact lipB_5 k x y hk hx hy hxy hL
  · exact lipB_6 k x y hk hx hy hxy hL
  · exact lipB_7 k x y hk hx hy hxy hL
  · exact lipB_8 k x y hk hx hy hxy hL
  · exact lipB_9 k x y hk hx hy hxy hL
  · exact lipB_10 k x y hk hx hy hxy hL
  · exact lipB_11 k x y hk hx hy hxy hL
  · exact lipB_12 k x y hk hx hy hxy hL
  · exact lipB_13 k x y hk hx hy hxy hL
  · exact lipB_14 k x y hk hx hy hxy hL
  · exact lipB_15 k x y hk hx hy hxy hL
  · exact lipB_16 k x y hk hx hy hxy hL
  · exact lipB_17 k x y hk hx hy hxy hL
  · exact lipB_18 k x y hk hx hy hxy hL
  · exact lipB_19 k x y hk hx hy hxy hL
  · exact lipB_20 k x y hk hx hy hxy hL
  · exact lipB_21 k x y hk hx hy hxy hL
  · exact lipB_22 k x y hk hx hy hxy hL
  · exact lipB_23 k x y hk hx hy hxy hL
  · exact lipB_24 k x y hk hx hy hxy hL
  · exact lipB_25 k x y hk hx hy hxy hL
  · exact lipB_26 k x y hk hx hy hxy hL

theorem merge_le (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hne : x ≠ y) (c : Bool)
    (h : step k x c = step k y c) : lev k x y ≤ 1 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [lev_lt k x y hlt]
    cases c
    · exact mergeB k x y hk hx hy hlt h
    · exact mergeA k x y hk hx hy hlt h
  · rw [lev_gt k x y hlt]
    cases c
    · exact mergeB k y x hk hy hx hlt h.symm
    · exact mergeA k y x hk hy hx hlt h.symm

theorem lip_step (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hne : x ≠ y) (c : Bool)
    (hm : step k x c ≠ step k y c) : lev k x y ≤ lev k (step k x c) (step k y c) + 1 := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [lev_lt k x y hlt]
    cases c
    · exact lipB k x y hk hx hy hlt hm
    · exact lipA k x y hk hx hy hlt hm
  · rw [lev_gt k x y hlt, lev_comm k (step k x c) (step k y c) hm]
    cases c
    · exact lipB k y x hk hy hx hlt (Ne.symm hm)
    · exact lipA k y x hk hy hx hlt (Ne.symm hm)

theorem lb (k : Nat) (hk : 1 ≤ k) : ∀ (w : List Bool) (x y : Nat), x < 3*k+6 → y < 3*k+6 → x ≠ y →
    run k x w = run k y w → lev k x y ≤ w.length
  | [], _, _, _, _, hne, h => absurd h hne
  | c :: w, x, y, hx, hy, hne, h => by
    by_cases hm : step k x c = step k y c
    · have := merge_le k x y hk hx hy hne c hm
      simp only [List.length_cons]
      omega
    · have h' : run k (step k x c) w = run k (step k y c) w := h
      have ih := lb k hk w (step k x c) (step k y c) (step_lt k x c hx) (step_lt k y c hy) hm h'
      have := lip_step k x y hk hx hy hne c hm
      simp only [List.length_cons]
      omega

theorem db_ne4 (k i : Nat) (hi : i < 3*k+6) : db k i ≠ 2*k+4 := by
  rcases db_cases k i (db k i) hi rfl with h|h|h|h|h|h <;> omega
theorem da_ne3 (k i : Nat) (hk : 1 ≤ k) (hi : i < 3*k+6) : da k i ≠ 2*k+3 := by
  rcases da_cases k i (da k i) hi rfl with h|h|h|h|h|h|h <;> omega
theorem da_eq4 (k i : Nat) (hi : i < 3*k+6) (h0 : da k i = 2*k+4) : i = 2*k+3 := by
  rcases da_cases k i (da k i) hi rfl with h|h|h|h|h|h|h <;> omega
theorem da_eq5 (k i : Nat) (hk : 1 ≤ k) (hi : i < 3*k+6) (h0 : da k i = 2*k+5) : i = 2*k+4 := by
  rcases da_cases k i (da k i) hi rfl with h|h|h|h|h|h|h <;> omega
theorem db_eq6 (k i : Nat) (hi : i < 3*k+6) (h0 : db k i = 2*k+6) : i = 2*k+5 := by
  rcases db_cases k i (db k i) hi rfl with h|h|h|h|h|h <;> omega
theorem db_eq2 (k i : Nat) (hk : 1 ≤ k) (hi : i < 3*k+6) (h0 : db k i = 2*k+2) : i = 2*k+3 := by
  rcases db_cases k i (db k i) hi rfl with h|h|h|h|h|h <;> omega

theorem lev0 (k y : Nat) (hy : 0 < y) : lev k 0 y = 4*k+6 := by
  rcases lev_cases k 0 y (by omega) with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega
theorem lev1 (k y : Nat) (hk : 1 ≤ k) (h1 : y ≠ 1) (h2 : y ≠ 2*k+4) : lev k 1 y = 4*k+6 := by
  rcases lev_cases k 1 y (Ne.symm h1) with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega
theorem lev2 (k y : Nat) (hk : 1 ≤ k) (h1 : y ≠ 2) (h2 : y ≠ 2*k+3) (h3 : y ≠ 2*k+5) :
    lev k 2 y = 4*k+6 := by
  rcases lev_cases k 2 y (Ne.symm h1) with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega
theorem lev3 (k y : Nat) (hk : 1 ≤ k) (h1 : y ≠ 3) (h2 : y ≠ 2*k+4) (h3 : y ≠ 2*k+6) (h4 : y ≠ 2*k+2) :
    4*k+5 ≤ lev k 3 y := by
  rcases lev_cases k 3 y (Ne.symm h1) with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega

theorem bridge (k q : Nat) (hk : 1 ≤ k) (hq : q < 3*k+6) (c1 c2 c3 : Bool)
    (hne : run k 0 [c1, c2, c3] ≠ run k q [c1, c2, c3]) :
    4*k+5 ≤ lev k (run k 0 [c1, c2, c3]) (run k q [c1, c2, c3]) := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp only [run, step, da0, db0, da1, db1, da2, db2] at hne ⊢
  ·
    have a1 := db_lt k q hq
    have a2 := db_lt k _ a1
    have := lev1 k (db k (db k (db k q))) hk (fun h => hne h.symm) (db_ne4 k _ a2)
    omega
  ·
    have := lev0 k (da k (db k (db k q))) (by omega)
    omega
  ·
    have a1 := db_lt k q hq
    have a2 := da_lt k _ a1
    have := lev3 k (db k (da k (db k q))) hk (fun h => hne h.symm) (db_ne4 k _ a2)
      (fun h => db_ne4 k q hq (da_eq5 k _ hk a1 (db_eq6 k _ a2 h)))
      (fun h => da_ne3 k _ hk a1 (db_eq2 k _ hk a2 h))
    omega
  ·
    have a1 := db_lt k q hq
    have a2 := da_lt k _ a1
    have := lev1 k (da k (da k (db k q))) hk (fun h => hne h.symm)
      (fun h => da_ne3 k _ hk a1 (da_eq4 k _ a2 h))
    omega
  ·
    have := lev0 k (db k (db k (da k q))) (by omega)
    omega
  ·
    have a1 := da_lt k q hq
    have a2 := db_lt k _ a1
    have := lev2 k (da k (db k (da k q))) hk (fun h => hne h.symm) (da_ne3 k _ hk a2)
      (fun h => db_ne4 k _ a1 (da_eq5 k _ hk a2 h))
    omega
  ·
    have a1 := da_lt k q hq
    have a2 := da_lt k _ a1
    have := lev1 k (db k (da k (da k q))) hk (fun h => hne h.symm) (db_ne4 k _ a2)
    omega
  ·
    have := lev0 k (da k (da k (da k q))) (by omega)
    omega

theorem lower_bound (k : Nat) (hk : 1 ≤ k) (w : List Bool) (hw : w.length < 4*k+8) (q : Nat)
    (hq0 : 0 < q) (hq : q < 3*k+6) : run k 0 w ≠ run k q w := by
  intro h
  have hcap := lev0 k q hq0
  rcases w with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, w'⟩⟩⟩
  · have := lb k hk [] 0 q (by omega) hq (by omega) h
    simp only [List.length_nil] at this
    omega
  · have := lb k hk [c1] 0 q (by omega) hq (by omega) h
    simp only [List.length_cons, List.length_nil] at this
    omega
  · have := lb k hk [c1, c2] 0 q (by omega) hq (by omega) h
    simp only [List.length_cons, List.length_nil] at this
    omega
  · have h' : run k 0 ([c1, c2, c3] ++ w') = run k q ([c1, c2, c3] ++ w') := h
    rw [run_append, run_append] at h'
    simp only [List.length_cons] at hw
    by_cases hX : run k 0 [c1, c2, c3] = run k q [c1, c2, c3]
    · have := lb k hk [c1, c2, c3] 0 q (by omega) hq (by omega) hX
      simp only [List.length_cons, List.length_nil] at this
      omega
    · have hb := bridge k q hk hq c1 c2 c3 hX
      have hl := lb k hk w' _ _ (run_lt k _ 0 (by omega)) (run_lt k _ q hq) hX h'
      omega

def alt : Bool → Nat → List Bool
  | _, 0 => []
  | c, n+1 => c :: alt (!c) n

theorem alt_length (n : Nat) : ∀ c, (alt c n).length = n := by
  induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp only [alt, List.length_cons, ih]

theorem pw_alt (c : Bool) (m : Nat) : pw [c, !c] m = alt c (2*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = (2*m+1)+1 by omega]
    simp only [pw, alt, Bool.not_not, ih, List.cons_append, List.nil_append]

theorem wk_alt (k : Nat) : wk k = alt false (2*(k+2)) ++ alt true (2*(k+2)) := by
  have e1 : pw [false, true] (k+2) = alt false (2*(k+2)) := pw_alt false (k+2)
  have e2 : pw [true, false] (k+2) = alt true (2*(k+2)) := pw_alt true (k+2)
  unfold wk
  rw [e1, e2]

theorem run_alt_succ (k i : Nat) (c : Bool) (n : Nat) :
    run k i (alt c (n+1)) = run k (step k i c) (alt (!c) n) := rfl

theorem bool_eq_of_iff {P : Prop} (c c' : Bool) (h : c = true ↔ P) (h' : c' = true ↔ P) : c = c' := by
  cases c <;> cases c'
  · rfl
  · exact absurd (h.mpr (h'.mp rfl)) (by decide)
  · exact absurd (h'.mpr (h.mp rfl)) (by decide)
  · rfl

theorem iffF {P : Prop} (h : ¬P) : (false = true ↔ P) := ⟨fun e => absurd e (by decide), fun p => absurd p h⟩
theorem iffT {P : Prop} (h : P) : (true = true ↔ P) := ⟨fun _ => h, fun _ => rfl⟩

theorem not_iff {c : Bool} {P Q : Prop} (h : c = true ↔ P) (hq : Q ↔ ¬P) : ((!c) = true ↔ Q) := by
  cases c
  · exact ⟨fun _ => hq.mpr (fun p => absurd (h.mpr p) (by decide)), fun _ => rfl⟩
  · exact ⟨fun e => absurd e (by decide), fun q => absurd (h.mp rfl) (hq.mp q)⟩

theorem up_tail (k : Nat) (hk : 1 ≤ k) (n : Nat) : ∀ (t : Nat) (c c' : Bool) (r : Nat), t + n ≤ k+1 →
    (c = true ↔ t % 2 = 0) → (c' = true ↔ (t+n) % 2 = 0) →
    run k (2*k+4+t) (alt c (n+r)) = run k (2*k+4+(t+n)) (alt c' r) := by
  induction n with
  | zero =>
    intro t c c' r _ hc hc'
    have : c = c' := bool_eq_of_iff c c' hc hc'
    subst this
    simp only [Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    intro t c c' r hn hc hc'
    have hs : step k (2*k+4+t) c = 2*k+4+(t+1) := by
      cases c
      · have hp : ¬ t % 2 = 0 := fun h => absurd (hc.mpr h) (by decide)
        have := db_cases k (2*k+4+t) (db k (2*k+4+t)) (by omega) rfl
        show db k (2*k+4+t) = _
        omega
      · have hp : t % 2 = 0 := hc.mp rfl
        have := da_cases k (2*k+4+t) (da k (2*k+4+t)) (by omega) rfl
        show da k (2*k+4+t) = _
        omega
    have hc1 : (!c) = true ↔ (t+1) % 2 = 0 := by
      cases c
      · have hp : ¬ t % 2 = 0 := fun h => absurd (hc.mpr h) (by decide)
        exact iffT (by omega)
      · have hp : t % 2 = 0 := hc.mp rfl
        exact iffF (by omega)
    have e := ih (t+1) (!c) c' r (by omega) hc1 (by rw [show t + 1 + n = t + (n+1) by omega]; exact hc')
    rw [show n + 1 + r = (n + r) + 1 by omega, run_alt_succ, hs, e, show t + 1 + n = t + (n+1) by omega]

theorem down_tail (k : Nat) (hk : 1 ≤ k) (n : Nat) : ∀ (t : Nat) (c c' : Bool) (r : Nat), n + 1 ≤ t → t ≤ k+1 →
    (c = true ↔ t % 2 = 1) → (c' = true ↔ (t-n) % 2 = 1) →
    run k (2*k+4+t) (alt c (n+r)) = run k (2*k+4+(t-n)) (alt c' r) := by
  induction n with
  | zero =>
    intro t c c' r _ _ hc hc'
    have : c = c' := bool_eq_of_iff c c' hc hc'
    subst this
    simp only [Nat.zero_add, Nat.sub_zero]
  | succ n ih =>
    intro t c c' r hn ht hc hc'
    have hs : step k (2*k+4+t) c = 2*k+4+(t-1) := by
      cases c
      · have hp : ¬ t % 2 = 1 := fun h => absurd (hc.mpr h) (by decide)
        have := db_cases k (2*k+4+t) (db k (2*k+4+t)) (by omega) rfl
        show db k (2*k+4+t) = _
        omega
      · have hp : t % 2 = 1 := hc.mp rfl
        have := da_cases k (2*k+4+t) (da k (2*k+4+t)) (by omega) rfl
        show da k (2*k+4+t) = _
        omega
    have hc1 : (!c) = true ↔ (t-1) % 2 = 1 := by
      cases c
      · have hp : ¬ t % 2 = 1 := fun h => absurd (hc.mpr h) (by decide)
        exact iffT (by omega)
      · have hp : t % 2 = 1 := hc.mp rfl
        exact iffF (by omega)
    have e := ih (t-1) (!c) c' r (by omega) (by omega) hc1 (by rw [show t - 1 - n = t - (n+1) by omega]; exact hc')
    rw [show n + 1 + r = (n + r) + 1 by omega, run_alt_succ, hs, e, show t - 1 - n = t - (n+1) by omega]

theorem top_tail (k : Nat) (hk : 1 ≤ k) (c : Bool) (r : Nat) (hc : c = true ↔ (k+1) % 2 = 0) :
    run k (3*k+5) (alt c (r+1)) = run k (3*k+5) (alt (!c) r) := by
  rw [run_alt_succ]
  have hs : step k (3*k+5) c = 3*k+5 := by
    cases c
    · have hp : ¬ (k+1) % 2 = 0 := fun h => absurd (hc.mpr h) (by decide)
      have := db_cases k (3*k+5) (db k (3*k+5)) (by omega) rfl
      show db k (3*k+5) = _
      omega
    · have hp : (k+1) % 2 = 0 := hc.mp rfl
      have := da_cases k (3*k+5) (da k (3*k+5)) (by omega) rfl
      show da k (3*k+5) = _
      omega
  rw [hs]

theorem up_low (k : Nat) (n : Nat) : ∀ (j : Nat) (c c' : Bool) (r : Nat), j + n ≤ 2*k+4 →
    (c = true ↔ j % 2 = 1) → (c' = true ↔ (j+n) % 2 = 1) →
    run k j (alt c (n+r)) = run k (j+n) (alt c' r) := by
  induction n with
  | zero =>
    intro j c c' r _ hc hc'
    have : c = c' := bool_eq_of_iff c c' hc hc'
    subst this
    simp only [Nat.zero_add, Nat.add_zero]
  | succ n ih =>
    intro j c c' r hn hc hc'
    have hs : step k j c = j+1 := by
      cases c
      · have hp : ¬ j % 2 = 1 := fun h => absurd (hc.mpr h) (by decide)
        have := db_cases k j (db k j) (by omega) rfl
        show db k j = _
        omega
      · have hp : j % 2 = 1 := hc.mp rfl
        have := da_cases k j (da k j) (by omega) rfl
        show da k j = _
        omega
    have hc1 : (!c) = true ↔ (j+1) % 2 = 1 := by
      cases c
      · have hp : ¬ j % 2 = 1 := fun h => absurd (hc.mpr h) (by decide)
        exact iffT (by omega)
      · have hp : j % 2 = 1 := hc.mp rfl
        exact iffF (by omega)
    have e := ih (j+1) (!c) c' r (by omega) hc1 (by rw [show j + 1 + n = j + (n+1) by omega]; exact hc')
    rw [show n + 1 + r = (n + r) + 1 by omega, run_alt_succ, hs, e, show j + 1 + n = j + (n+1) by omega]

theorem up_tail' (k : Nat) (hk : 1 ≤ k) (n t : Nat) (c c' : Bool) (r m p p' : Nat) (hm : m = n + r)
    (hp : p = 2*k+4+t) (hp' : p' = 2*k+4+(t+n)) (hb : t + n ≤ k+1)
    (hc : c = true ↔ t % 2 = 0) (hc' : c' = true ↔ (t+n) % 2 = 0) :
    run k p (alt c m) = run k p' (alt c' r) := by
  subst hm hp hp'
  exact up_tail k hk n t c c' r hb hc hc'

theorem down_tail' (k : Nat) (hk : 1 ≤ k) (n t : Nat) (c c' : Bool) (r m p p' : Nat) (hm : m = n + r)
    (hp : p = 2*k+4+t) (hp' : p' = 2*k+4+(t-n)) (hn : n + 1 ≤ t) (ht : t ≤ k+1)
    (hc : c = true ↔ t % 2 = 1) (hc' : c' = true ↔ (t-n) % 2 = 1) :
    run k p (alt c m) = run k p' (alt c' r) := by
  subst hm hp hp'
  exact down_tail k hk n t c c' r hn ht hc hc'

theorem top_tail' (k : Nat) (hk : 1 ≤ k) (c : Bool) (r m p : Nat) (hm : m = r + 1) (hp : p = 3*k+5)
    (hc : c = true ↔ (k+1) % 2 = 0) : run k p (alt c m) = run k p (alt (!c) r) := by
  subst hm hp
  exact top_tail k hk c r hc

theorem up_low' (k n j : Nat) (c c' : Bool) (r m p p' : Nat) (hm : m = n + r) (hp : p = j)
    (hp' : p' = j + n) (hb : j + n ≤ 2*k+4)
    (hc : c = true ↔ j % 2 = 1) (hc' : c' = true ↔ (j+n) % 2 = 1) :
    run k p (alt c m) = run k p' (alt c' r) := by
  subst hm hp hp'
  exact up_low k n _ c c' r hb hc hc'

theorem da_2k5 (k : Nat) (hk : 1 ≤ k) : da k (2*k+5) = 3 := by
  have := da_cases k (2*k+5) (da k (2*k+5)) (by omega) rfl
  omega
theorem db_3 (k : Nat) (hk : 1 ≤ k) : db k 3 = 2 := by
  have := db_cases k 3 (db k 3) (by omega) rfl
  omega
theorem db_2k4 (k : Nat) : db k (2*k+4) = 2 := by
  have := db_cases k (2*k+4) (db k (2*k+4)) (by omega) rfl
  omega

theorem wk_length (k : Nat) : (wk k).length = 4*k+8 := by
  rw [wk_alt, List.length_append, alt_length, alt_length]
  omega

theorem run_wk_0 (k : Nat) (hk : 1 ≤ k) : run k 0 (wk k) = 2 := by
  rw [wk_alt, run_append]
  rw [up_low' k (2*k+4) 0 false false 0 (2*(k+2)) 0 (2*k+4) (by omega) (by omega) (by omega) (by omega)
    (iffF (by omega)) (iffF (by omega))]
  have hc' : decide ((k+1) % 2 = 0) = true ↔ (k+1) % 2 = 0 := decide_eq_true_iff
  show run k (2*k+4) (alt true (2*(k+2))) = 2
  rw [up_tail' k hk (k+1) 0 true (decide ((k+1) % 2 = 0)) (k+3) (2*(k+2)) (2*k+4) (3*k+5)
    (by omega) (by omega) (by omega) (by omega) (iffT (by omega)) (by rw [Nat.zero_add]; exact hc')]
  rw [top_tail' k hk (decide ((k+1) % 2 = 0)) (k+2) (k+3) (3*k+5) (by omega) (by omega) hc']
  rw [down_tail' k hk k (k+1) (!decide ((k+1) % 2 = 0)) true 2 (k+2) (3*k+5) (2*k+5)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (not_iff hc' (by constructor <;> intro h <;> omega)) (iffT (by omega))]
  show db k (da k (2*k+5)) = 2
  rw [da_2k5 k hk, db_3 k hk]

theorem run_wk_2 (k : Nat) (hk : 1 ≤ k) : run k 2 (wk k) = 2 := by
  rw [wk_alt, run_append]
  rw [up_low' k (2*k+2) 2 false false 2 (2*(k+2)) 2 (2*k+4) (by omega) (by omega) (by omega) (by omega)
    (iffF (by omega)) (iffF (by omega))]
  show run k (da k (db k (2*k+4))) (alt true (2*(k+2))) = 2
  rw [db_2k4 k, da2 k]
  rw [up_low' k (2*k+3) 1 true false 1 (2*(k+2)) 1 (2*k+4) (by omega) (by omega) (by omega) (by omega)
    (iffT (by omega)) (iffF (by omega))]
  show db k (2*k+4) = 2
  exact db_2k4 k

theorem run_wk_q (k : Nat) (hk : 1 ≤ k) : run k (2*k+5) (wk k) = 2 := by
  rw [wk_alt, run_append]
  have hc' : decide ((k+1) % 2 = 0) = true ↔ (k+1) % 2 = 0 := decide_eq_true_iff
  rw [up_tail' k hk k 1 false (decide ((k+1) % 2 = 0)) (k+4) (2*(k+2)) (2*k+5) (3*k+5)
    (by omega) (by omega) (by omega) (by omega) (iffF (by omega))
    (by rw [show 1 + k = k + 1 by omega]; exact hc')]
  rw [top_tail' k hk (decide ((k+1) % 2 = 0)) (k+3) (k+4) (3*k+5) (by omega) (by omega) hc']
  rw [down_tail' k hk k (k+1) (!decide ((k+1) % 2 = 0)) true 3 (k+3) (3*k+5) (2*k+5)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (not_iff hc' (by constructor <;> intro h <;> omega)) (iffT (by omega))]
  show run k (da k (db k (da k (2*k+5)))) (alt true (2*(k+2))) = 2
  rw [da_2k5 k hk, db_3 k hk, da2 k]
  rw [up_low' k (2*k+3) 1 true false 1 (2*(k+2)) 1 (2*k+4) (by omega) (by omega) (by omega) (by omega)
    (iffT (by omega)) (iffF (by omega))]
  show db k (2*k+4) = 2
  exact db_2k4 k

theorem lev3_eq (k y : Nat) (hk : 1 ≤ k) (h1 : y ≠ 3) (h : lev k 3 y = 4*k+5) :
    y = 5 ∨ (3 ≤ k ∧ y = 2*k+8) ∨ (k ≤ 2 ∧ y = 4*k+3) := by
  rcases lev_cases k 3 y (Ne.symm h1) with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega

theorem bridge_eq (k q : Nat) (hk : 1 ≤ k) (hq : q < 3*k+6) (c1 c2 c3 : Bool)
    (hne : run k 0 [c1, c2, c3] ≠ run k q [c1, c2, c3])
    (heq : lev k (run k 0 [c1, c2, c3]) (run k q [c1, c2, c3]) = 4*k+5) :
    c1 = false ∧ c2 = true ∧ c3 = false ∧ (q = 2 ∨ q = 2*k+5) := by
  cases c1 <;> cases c2 <;> cases c3 <;> simp only [run, step, da0, db0, da1, db1, da2, db2] at hne heq
  ·
    exfalso
    have a1 := db_lt k q hq
    have a2 := db_lt k _ a1
    have := lev1 k (db k (db k (db k q))) hk (fun h => hne h.symm) (db_ne4 k _ a2)
    omega
  ·
    exfalso
    have := lev0 k (da k (db k (db k q))) (by omega)
    omega
  ·
    refine ⟨rfl, rfl, rfl, ?_⟩
    have a1 := db_lt k q hq
    have a2 := da_lt k _ a1
    have hy := lev3_eq k (db k (da k (db k q))) hk (fun h => hne h.symm) heq
    rcases db_cases k q (db k q) hq rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k (db k q) (da k (db k q)) a1 rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      rcases db_cases k (da k (db k q)) (db k (da k (db k q))) a2 rfl with h3|h3|h3|h3|h3|h3 <;>
      omega
  ·
    exfalso
    have a1 := db_lt k q hq
    have a2 := da_lt k _ a1
    have := lev1 k (da k (da k (db k q))) hk (fun h => hne h.symm)
      (fun h => da_ne3 k _ hk a1 (da_eq4 k _ a2 h))
    omega
  ·
    exfalso
    have := lev0 k (db k (db k (da k q))) (by omega)
    omega
  ·
    exfalso
    have a1 := da_lt k q hq
    have a2 := db_lt k _ a1
    have := lev2 k (da k (db k (da k q))) hk (fun h => hne h.symm) (da_ne3 k _ hk a2)
      (fun h => db_ne4 k _ a1 (da_eq5 k _ hk a2 h))
    omega
  ·
    exfalso
    have a1 := da_lt k q hq
    have a2 := da_lt k _ a1
    have := lev1 k (db k (da k (da k q))) hk (fun h => hne h.symm) (db_ne4 k _ a2)
    omega
  ·
    exfalso
    have := lev0 k (da k (da k (da k q))) (by omega)
    omega

theorem shortest_states (k : Nat) (hk : 1 ≤ k) (w : List Bool) (hw : w.length = 4*k+8) (q : Nat)
    (hq0 : 0 < q) (hq : q < 3*k+6) (h : run k 0 w = run k q w) :
    (q = 2 ∨ q = 2*k+5) ∧ w.take 3 = [false, true, false] := by
  have hcap := lev0 k q hq0
  rcases w with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, w'⟩⟩⟩
  · simp only [List.length_nil] at hw
    omega
  · simp only [List.length_cons, List.length_nil] at hw
    omega
  · simp only [List.length_cons, List.length_nil] at hw
    omega
  · have h' : run k 0 ([c1, c2, c3] ++ w') = run k q ([c1, c2, c3] ++ w') := h
    rw [run_append, run_append] at h'
    simp only [List.length_cons] at hw
    by_cases hX : run k 0 [c1, c2, c3] = run k q [c1, c2, c3]
    · have := lb k hk [c1, c2, c3] 0 q (by omega) hq (by omega) hX
      simp only [List.length_cons, List.length_nil] at this
      omega
    · have hb := bridge k q hk hq c1 c2 c3 hX
      have hl := lb k hk w' _ _ (run_lt k _ 0 (by omega)) (run_lt k _ q hq) hX h'
      obtain ⟨e1, e2, e3, hq'⟩ := bridge_eq k q hk hq c1 c2 c3 hX (by omega)
      subst e1 e2 e3
      exact ⟨hq', rfl⟩

def tight (k x y : Nat) (c : Bool) (L : Nat) : Prop :=
  (step k x c = step k y c ∧ L = 1) ∨ (step k x c ≠ step k y c ∧ lev k (step k x c) (step k y c) + 1 = L)

theorem nt_F1_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x)) (hp : x % 2 = 0) :
    ¬((db k x = db k y ∧ x-2 = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = x-2)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F1_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (4 ≤ x ∧ x ≤ k+3 ∧ y = 2*k+7-x)) (hp : x % 2 = 1) :
    ¬((da k x = da k y ∧ x-2 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = x-2)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2A_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x)) (hp : x % 2 = 0) :
    ¬((db k x = db k y ∧ x+2*k+3 = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = x+2*k+3)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2A_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (2 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+5-x)) (hp : x % 2 = 1) :
    ¬((da k x = da k y ∧ x+2*k+3 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = x+2*k+3)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2Ba_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ 4*k+8-x = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = 4*k+8-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2Ba_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (k+1 ≤ x ∧ x ≤ 2*k+1 ∧ y = 4*k+6-x)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ 4*k+8-x = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = 4*k+8-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2Bb_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ 4*k+8-x = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = 4*k+8-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2Bb_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3 ≤ x ∧ x ≤ k ∧ y = 2*k+5+x)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ 4*k+8-x = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = 4*k+8-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2C_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ 4*k+8-x = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = 4*k+8-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2C_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3 ≤ x ∧ x ≤ 2*k+2 ∧ y = x+2)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ 4*k+8-x = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = 4*k+8-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2a_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x)) (hp : x % 2 = 0) :
    ¬((db k x = db k y ∧ x-3 = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = x-3)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2a_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (4 ≤ x ∧ x ≤ k+4 ∧ y = 2*k+1+x)) (hp : x % 2 = 1) :
    ¬((da k x = da k y ∧ x-3 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = x-3)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2b_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x)) (hp : x % 2 = 0) :
    ¬((db k x = db k y ∧ x-3 = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = x-3)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F2b_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (k+5 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+10-x)) (hp : x % 2 = 1) :
    ¬((da k x = da k y ∧ x-3 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = x-3)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F3a_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ 2*k+5-x = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = 2*k+5-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F3a_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (k+3 ≤ x ∧ x ≤ 2*k+3 ∧ y = 4*k+8-x)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ 2*k+5-x = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = 2*k+5-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F3b_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ 2*k+5-x = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = 2*k+5-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_F3b_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (1 ≤ x ∧ x ≤ k+2 ∧ y = 2*k+3+x)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ 2*k+5-x = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = 2*k+5-x)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_P1_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3 ≤ x ∧ x ≤ 3 ∧ y = 2*k+4)) (hp : x % 2 = 1) :
    ¬((da k x = da k y ∧ 1 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = 1)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_S1a_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ x-2 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = x-2)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_S1a_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (2*k+5 ≤ x ∧ x ≤ 3*k+3 ∧ y = x+2)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ x-2 = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = x-2)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_S1b_0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1)) (hp : x % 2 = 0) :
    ¬((da k x = da k y ∧ x-2 = 1) ∨ (da k x ≠ da k y ∧ lev k (da k x) (da k y) + 1 = x-2)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;> omega
  · rcases da_cases k x (da k x) hx rfl with h1|h1|h1|h1|h1|h1|h1 <;>
      rcases da_cases k y (da k y) hy rfl with h2|h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (da k x) (da k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem nt_S1b_1 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6)
    (hf : (3*k+4 ≤ x ∧ x ≤ 3*k+4 ∧ y = x+1)) (hp : x % 2 = 1) :
    ¬((db k x = db k y ∧ x-2 = 1) ∨ (db k x ≠ db k y ∧ lev k (db k x) (db k y) + 1 = x-2)) := by
  rintro (⟨hm, hL⟩ | ⟨hm, hL⟩)
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;> omega
  · rcases db_cases k x (db k x) hx rfl with h1|h1|h1|h1|h1|h1 <;>
      rcases db_cases k y (db k y) hy rfl with h2|h2|h2|h2|h2|h2 <;>
      first | omega | (rcases lev_cases k (db k x) (db k y) hm with e | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem two_tightO (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hxy : x < y)
    (hc : levO k x y ≤ 4*k+5) (hS : ¬(x = 2*k+4 ∧ y = 2*k+6))
    (hA : tight k x y true (levO k x y)) (hB : tight k x y false (levO k x y)) : False := by
  unfold tight at hA hB
  simp only [step] at hA hB
  rcases levO_cases k x y with e | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
  · omega
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · omega
    · exact nt_P1_1 k x y hk hx hy c hp hA
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F2a_0 k x y hk hx hy c hp hB
    · exact nt_F2a_1 k x y hk hx hy c hp hA
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F2b_0 k x y hk hx hy c hp hB
    · exact nt_F2b_1 k x y hk hx hy c hp hA
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F1_0 k x y hk hx hy c hp hB
    · exact nt_F1_1 k x y hk hx hy c hp hA
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F3a_0 k x y hk hx hy c hp hA
    · exact nt_F3a_1 k x y hk hx hy c hp hB
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F3b_0 k x y hk hx hy c hp hA
    · exact nt_F3b_1 k x y hk hx hy c hp hB
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_S1a_0 k x y hk hx hy c hp hA
    · exact nt_S1a_1 k x y hk hx hy c hp hB
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_S1b_0 k x y hk hx hy c hp hA
    · exact nt_S1b_1 k x y hk hx hy c hp hB
  ·
    omega
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F2A_0 k x y hk hx hy c hp hB
    · exact nt_F2A_1 k x y hk hx hy c hp hA
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F2Ba_0 k x y hk hx hy c hp hA
    · exact nt_F2Ba_1 k x y hk hx hy c hp hB
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F2Bb_0 k x y hk hx hy c hp hA
    · exact nt_F2Bb_1 k x y hk hx hy c hp hB
  ·
    rw [e] at hA hB
    rcases Nat.mod_two_eq_zero_or_one x with hp | hp
    · exact nt_F2C_0 k x y hk hx hy c hp hA
    · exact nt_F2C_1 k x y hk hx hy c hp hB

theorem tight_swap (k x y : Nat) (c : Bool) (L : Nat) (h : tight k x y c L) : tight k y x c L := by
  unfold tight at h ⊢
  rcases h with ⟨m, e⟩ | ⟨m, e⟩
  · exact Or.inl ⟨m.symm, e⟩
  · exact Or.inr ⟨Ne.symm m, by rw [lev_comm k _ _ (Ne.symm m)]; exact e⟩

theorem two_tight (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hne : x ≠ y)
    (hc : lev k x y ≤ 4*k+5) (hS : ¬(x = 2*k+4 ∧ y = 2*k+6)) (hS' : ¬(y = 2*k+4 ∧ x = 2*k+6))
    (hA : tight k x y true (lev k x y)) (hB : tight k x y false (lev k x y)) : False := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · rw [lev_lt k x y hlt] at hA hB hc
    exact two_tightO k x y hk hx hy hlt hc hS hA hB
  · rw [lev_gt k x y hlt] at hA hB hc
    exact two_tightO k y x hk hy hx hlt hc hS' (tight_swap k x y true _ hA) (tight_swap k x y false _ hB)

theorem tight_first (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hne : x ≠ y)
    (c : Bool) (u : List Bool) (hlen : lev k x y = u.length + 1)
    (h : run k x (c :: u) = run k y (c :: u)) : tight k x y c (lev k x y) := by
  unfold tight
  by_cases hm : step k x c = step k y c
  · exact Or.inl ⟨hm, by have := merge_le k x y hk hx hy hne c hm; omega⟩
  · refine Or.inr ⟨hm, ?_⟩
    have h' : run k (step k x c) u = run k (step k y c) u := h
    have hl := lb k hk u _ _ (step_lt k x c hx) (step_lt k y c hy) hm h'
    have hp := lip_step k x y hk hx hy hne c hm
    omega

theorem lev_S0 (k : Nat) (hk : 1 ≤ k) : lev k (2*k+4) (2*k+6) = 2*k+4 := by
  rw [lev_lt k _ _ (by omega), levO_S0 k (2*k+4) (2*k+6) hk (by omega) (by omega) (by omega)]

theorem img_not_S0 (k x y : Nat) (hk : 1 ≤ k) (hx : x < 3*k+6) (hy : y < 3*k+6) (hne : x ≠ y) (c : Bool)
    (hm : step k x c ≠ step k y c) (ht : lev k (step k x c) (step k y c) + 1 = lev k x y) :
    ¬(step k x c = 2*k+4 ∧ step k y c = 2*k+6) ∧ ¬(step k y c = 2*k+4 ∧ step k x c = 2*k+6) := by
  cases c
  · exact ⟨fun h => db_ne4 k x hx h.1, fun h => db_ne4 k y hy h.1⟩
  · show ¬(da k x = 2*k+4 ∧ da k y = 2*k+6) ∧ ¬(da k y = 2*k+4 ∧ da k x = 2*k+6)
    have ht' : lev k (da k x) (da k y) + 1 = lev k x y := ht
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2, lev_S0 k hk] at ht'
      have e1 := da_eq4 k x hx h1
      rcases da_cases k y (da k y) hy rfl with g|g|g|g|g|g|g <;>
        first | omega | (rcases lev_cases k x y hne with E | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)
    · rintro ⟨h1, h2⟩
      rw [lev_comm k (da k x) (da k y) hm, h1, h2, lev_S0 k hk] at ht'
      have e1 := da_eq4 k y hy h1
      rcases da_cases k x (da k x) hx rfl with g|g|g|g|g|g|g <;>
        first | omega | (rcases lev_cases k x y hne with E | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ | ⟨h, c, e⟩ <;> omega)

theorem tight_unique (k : Nat) (hk : 1 ≤ k) : ∀ (u v : List Bool) (x y : Nat), x < 3*k+6 → y < 3*k+6 →
    x ≠ y → lev k x y = u.length → v.length = u.length → lev k x y ≤ 4*k+5 →
    ¬(x = 2*k+4 ∧ y = 2*k+6) → ¬(y = 2*k+4 ∧ x = 2*k+6) →
    run k x u = run k y u → run k x v = run k y v → u = v
  | [], [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | c :: u, d :: v, x, y, hx, hy, hne, hL, hlen, hc, hS, hS', hu, hv => by
    simp only [List.length_cons] at hL hlen
    have tc := tight_first k x y hk hx hy hne c u (by omega) hu
    have td := tight_first k x y hk hx hy hne d v (by omega) hv
    have hcd : c = d := by
      cases c <;> cases d
      · rfl
      · exact (two_tight k x y hk hx hy hne hc hS hS' td tc).elim
      · exact (two_tight k x y hk hx hy hne hc hS hS' tc td).elim
      · rfl
    subst hcd
    by_cases hm : step k x c = step k y c
    · have := merge_le k x y hk hx hy hne c hm
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hu0, hv0]
    · have tc' := tc
      unfold tight at tc'
      rcases tc' with ⟨m, _⟩ | ⟨_, e⟩
      · exact absurd m hm
      · have hu' : run k (step k x c) u = run k (step k y c) u := hu
        have hv' : run k (step k x c) v = run k (step k y c) v := hv
        have hns := img_not_S0 k x y hk hx hy hne c hm e
        have ih := tight_unique k hk u v (step k x c) (step k y c) (step_lt k x c hx) (step_lt k y c hy) hm
          (by omega) (by omega) (by omega) hns.1 hns.2 hu' hv'
        rw [ih]

theorem wk_take3 (k : Nat) (hk : 1 ≤ k) : (wk k).take 3 = [false, true, false] :=
  (shortest_states k hk (wk k) (wk_length k) 2 (by omega) (by omega)
    (by rw [run_wk_0 k hk, run_wk_2 k hk])).2

theorem run_bab (k : Nat) : run k 0 [false, true, false] = 3 := by
  simp only [run, step, db0, da1, db2]

theorem unique_wk (k : Nat) (hk : 1 ≤ k) (w : List Bool) (hw : w.length = 4*k+8) (q : Nat)
    (hq0 : 0 < q) (hq : q < 3*k+6) (h : run k 0 w = run k q w) : w = wk k := by
  obtain ⟨hqs, ht⟩ := shortest_states k hk w hw q hq0 hq h
  have hcap := lev0 k q hq0
  have ew : w = [false, true, false] ++ w.drop 3 := by rw [← ht, List.take_append_drop]
  have ek : wk k = [false, true, false] ++ (wk k).drop 3 := by rw [← wk_take3 k hk, List.take_append_drop]
  have hwk : run k 0 (wk k) = run k q (wk k) := by
    rcases hqs with e | e
    · subst e; rw [run_wk_0 k hk, run_wk_2 k hk]
    · subst e; rw [run_wk_0 k hk, run_wk_q k hk]
  have h1 : run k 0 ([false, true, false] ++ w.drop 3) = run k q ([false, true, false] ++ w.drop 3) := by
    rw [← ew]; exact h
  have h2 : run k 0 ([false, true, false] ++ (wk k).drop 3) = run k q ([false, true, false] ++ (wk k).drop 3) := by
    rw [← ek]; exact hwk
  rw [run_append, run_append] at h1 h2
  have hX : run k 0 [false, true, false] ≠ run k q [false, true, false] := by
    intro hX
    have := lb k hk [false, true, false] 0 q (by omega) hq (by omega) hX
    simp only [List.length_cons, List.length_nil] at this
    omega
  have hlw : (w.drop 3).length = 4*k+5 := by rw [List.length_drop]; omega
  have hlk : ((wk k).drop 3).length = 4*k+5 := by rw [List.length_drop, wk_length]; omega
  have hb := bridge k q hk hq false true false hX
  have hl := lb k hk (w.drop 3) _ _ (run_lt k _ 0 (by omega)) (run_lt k _ q hq) hX h1
  have hr3 := run_bab k
  have hu := tight_unique k hk (w.drop 3) ((wk k).drop 3) _ _ (run_lt k _ 0 (by omega)) (run_lt k _ q hq) hX
    (by omega) (by omega) (by omega) (by omega) (by omega) h1 h2
  rw [ew, ek, hu]

theorem arxc30003_shortest_compressing_word_all_k (k : Nat) (hk : 1 ≤ k) :
    (wk k).length = 4*k+8 ∧
    run k 0 (wk k) = run k 2 (wk k) ∧
    run k 0 (wk k) = run k (2*k+5) (wk k) ∧
    (∀ w : List Bool, w.length < 4*k+8 → ∀ q, 0 < q → q < 3*k+6 → run k 0 w ≠ run k q w) ∧
    (∀ w : List Bool, w.length = 4*k+8 → ∀ q, 0 < q → q < 3*k+6 → run k 0 w = run k q w →
        w = wk k ∧ (q = 2 ∨ q = 2*k+5)) :=
  ⟨wk_length k, by rw [run_wk_0 k hk, run_wk_2 k hk], by rw [run_wk_0 k hk, run_wk_q k hk],
   fun w hw q hq0 hq => lower_bound k hk w hw q hq0 hq,
   fun w hw q hq0 hq h => ⟨unique_wk k hk w hw q hq0 hq h, (shortest_states k hk w hw q hq0 hq h).1⟩⟩

namespace Sync

theorem run_ba (k x : Nat) : run k x [false, true] = da k (db k x) := rfl

theorem pw_add (u : List Bool) : ∀ a b, pw u (a + b) = pw u a ++ pw u b
  | 0, b => by simp only [Nat.zero_add, pw, List.nil_append]
  | a+1, b => by
    rw [Nat.add_right_comm a 1 b]
    show u ++ pw u (a + b) = (u ++ pw u a) ++ pw u b
    rw [pw_add u a b, List.append_assoc]

theorem ba_even_lo (k x v : Nat) (h1 : x % 2 = 0) (h2 : x ≤ 2*k+2) (hv : v = x+2) :
    run k x [false, true] = v := by
  rw [run_ba]
  have hx : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx) rfl
  omega

theorem ba_2k4 (k x v : Nat) (hx : x = 2*k+4) (hv : v = 1) : run k x [false, true] = v := by
  rw [run_ba]
  have hx' : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx' rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx') rfl
  omega

theorem ba_1 (k : Nat) : run k 1 [false, true] = 0 := by
  rw [run_ba, db1, da0]

theorem ba_odd_lo (k x v : Nat) (h1 : x % 2 = 1) (h2 : 3 ≤ x) (h3 : x ≤ 2*k+3) (hv : v = x-2) :
    run k x [false, true] = v := by
  rw [run_ba]
  have hx : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx) rfl
  omega

theorem ba_tail_odd (k x v : Nat) (hk : 1 ≤ k) (h1 : x % 2 = 1) (h2 : 2*k+5 ≤ x) (h3 : x+1 < 3*k+5)
    (hv : v = x+2) : run k x [false, true] = v := by
  rw [run_ba]
  have hx : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx) rfl
  omega

theorem ba_tail_odd_top (k x v : Nat) (hk : 1 ≤ k) (h1 : x % 2 = 1) (h2 : x+1 = 3*k+5)
    (hv : v = 3*k+5) : run k x [false, true] = v := by
  rw [run_ba]
  have hx : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx) rfl
  omega

theorem ba_tail_odd_end (k x v : Nat) (hk : 1 ≤ k) (hx : x = 3*k+5) (h1 : x % 2 = 1)
    (hv : v = 3*k+4) : run k x [false, true] = v := by
  rw [run_ba]
  have hx' : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx' rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx') rfl
  omega

theorem ba_tail_even (k x v : Nat) (h1 : x % 2 = 0) (h2 : 2*k+8 ≤ x) (h3 : x ≤ 3*k+5)
    (hv : v = x-2) : run k x [false, true] = v := by
  rw [run_ba]
  have hx : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx) rfl
  omega

theorem ba_2k6 (k x v : Nat) (hk : 1 ≤ k) (hx : x = 2*k+6) (hv : v = 3) :
    run k x [false, true] = v := by
  rw [run_ba]
  have hx' : x < 3*k+6 := by omega
  have e1 := db_cases k x (db k x) hx' rfl
  have e2 := da_cases k (db k x) (da k (db k x)) (db_lt k x hx') rfl
  omega

theorem da_even_mid (k x v : Nat) (h1 : x % 2 = 0) (h2 : 4 ≤ x) (h3 : x ≤ 2*k+2) (hv : v = x-1) :
    da k x = v := by
  have := da_cases k x (da k x) (by omega) rfl
  omega

theorem da_2k4 (k x v : Nat) (hx : x = 2*k+4) (hv : v = 2*k+5) : da k x = v := by
  have := da_cases k x (da k x) (by omega) rfl
  omega

theorem odd_desc (k : Nat) : ∀ t x, x = 2*t+1 → 1 ≤ t → t ≤ k+1 → run k x (pw [false, true] t) = 1
  | 0, _, _, h, _ => absurd h (by omega)
  | t+1, x, hx, _, h2 => by
    have e : pw [false, true] (t+1) = [false, true] ++ pw [false, true] t := rfl
    rw [e, run_append, ba_odd_lo k x (x-2) (by omega) (by omega) (by omega) rfl]
    by_cases ht : t = 0
    · rw [ht]
      show x - 2 = 1
      omega
    · exact odd_desc k t (x-2) (by omega) (by omega) (by omega)

theorem tail_even (k : Nat) (hk : 1 ≤ k) : ∀ i x, x = 2*k+4+2*i → 1 ≤ i → x ≤ 3*k+5 →
    run k x (pw [false, true] (i+1)) = 1
  | 0, _, _, h, _ => absurd h (by omega)
  | i+1, x, hx, _, h2 => by
    have e : pw [false, true] (i+1+1) = [false, true] ++ pw [false, true] (i+1) := rfl
    rw [e, run_append]
    by_cases hi : i = 0
    · rw [ba_2k6 k x 3 hk (by omega) rfl]
      exact odd_desc k (i+1) 3 (by omega) (by omega) (by omega)
    · rw [ba_tail_even k x (x-2) (by omega) (by omega) (by omega) rfl]
      exact tail_even k hk i (x-2) (by omega) (by omega) (by omega)

theorem tail_odd (k : Nat) (hk : 1 ≤ k) : ∀ T i x, x = 2*k+5+2*i → x ≤ 3*k+5 → T + i = k+2 →
    run k x (pw [false, true] T) = 1
  | 0, i, x, hx, h1, h2 => absurd h2 (by omega)
  | T+1, i, x, hx, h1, h2 => by
    have e : pw [false, true] (T+1) = [false, true] ++ pw [false, true] T := rfl
    rw [e, run_append]
    by_cases ha : x + 1 < 3*k+5
    · rw [ba_tail_odd k x (x+2) hk (by omega) (by omega) ha rfl]
      exact tail_odd k hk T (i+1) (x+2) (by omega) (by omega) (by omega)
    · by_cases hb : x + 1 = 3*k+5
      · rw [ba_tail_odd_top k x (3*k+5) hk (by omega) hb rfl]
        have hT : T = i+1+1 := by omega
        rw [hT]
        exact tail_even k hk (i+1) (3*k+5) (by omega) (by omega) (by omega)
      · rw [ba_tail_odd_end k x (3*k+4) hk (by omega) (by omega) rfl]
        have hT : T = i+1 := by omega
        rw [hT]
        exact tail_even k hk i (3*k+4) (by omega) (by omega) (by omega)

def cc (k j : Nat) : Nat := if j ≤ k+2 then 2*j else 1

theorem cc_lo (k j v : Nat) (h : j ≤ k+2) (hv : v = 2*j) : cc k j = v := by
  subst hv
  exact if_pos h

theorem cc_hi (k j : Nat) (h : k+2 < j) : cc k j = 1 := if_neg (by omega)

theorem R1 (k j r : Nat) (hr : r = j+1) (h : j+1 < k+4) : run k (cc k j) [false, true] = cc k r := by
  by_cases hj : j ≤ k+1
  · rw [cc_lo k j (2*j) (by omega) rfl, cc_lo k r (2*j+2) (by omega) (by omega)]
    exact ba_even_lo k (2*j) (2*j+2) (by omega) (by omega) rfl
  · rw [cc_lo k j (2*k+4) (by omega) (by omega), cc_hi k r (by omega)]
    exact ba_2k4 k (2*k+4) 1 rfl rfl

theorem R2 (k j r : Nat) (hj : j = k+3) (hr : r = 0) : run k (cc k j) [false, true] = cc k r := by
  rw [cc_hi k j (by omega), cc_lo k r 0 (by omega) (by omega)]
  exact ba_1 k

theorem rotA (k : Nat) : ∀ n j r, r = j + n → j + n < k+4 →
    run k (cc k j) (pw [false, true] n) = cc k r
  | 0, j, r, hr, _ => by
    subst hr
    rfl
  | n+1, j, r, hr, h => by
    have e : pw [false, true] (n+1) = [false, true] ++ pw [false, true] n := rfl
    rw [e, run_append, R1 k j (j+1) rfl (by omega)]
    exact rotA k n (j+1) r (by omega) (by omega)

theorem rotB (k : Nat) : ∀ n j r, j < k+4 → k+4 ≤ j + n → j + n < 2*(k+4) → r = j + n - (k+4) →
    run k (cc k j) (pw [false, true] n) = cc k r
  | 0, j, r, h1, h2, _, _ => absurd h2 (by omega)
  | n+1, j, r, h1, h2, h3, hr => by
    have e : pw [false, true] (n+1) = [false, true] ++ pw [false, true] n := rfl
    rw [e, run_append]
    by_cases hj : j + 1 < k+4
    · rw [R1 k j (j+1) rfl hj]
      exact rotB k n (j+1) r hj (by omega) (by omega) (by omega)
    · rw [R2 k j 0 (by omega) rfl]
      exact rotA k n 0 r (by omega) (by omega)

theorem rotE (k : Nat) : ∀ n j, j < k+4 → ∃ j', j' < k+4 ∧ run k (cc k j) (pw [false, true] n) = cc k j'
  | 0, j, h => ⟨j, h, rfl⟩
  | n+1, j, h => by
    have e : pw [false, true] (n+1) = [false, true] ++ pw [false, true] n := rfl
    rw [e, run_append]
    by_cases hj : j + 1 < k+4
    · rw [R1 k j (j+1) rfl hj]
      exact rotE k n (j+1) hj
    · rw [R2 k j 0 (by omega) rfl]
      exact rotE k n 0 (by omega)

theorem toC_helper (k x t : Nat) (ht : t ≤ k+2) (h : run k x (pw [false, true] t) = 1) :
    ∃ j, j < k+4 ∧ run k x (pw [false, true] (k+2)) = cc k j := by
  have e : pw [false, true] (k+2) = pw [false, true] t ++ pw [false, true] (k+2-t) := by
    rw [← pw_add]
    exact congrArg (pw [false, true]) (by omega)
  obtain ⟨j', hj', hr⟩ := rotE k (k+2-t) (k+3) (by omega)
  rw [cc_hi k (k+3) (by omega)] at hr
  refine ⟨j', hj', ?_⟩
  rw [e, run_append, h]
  exact hr

theorem toC (k : Nat) (hk : 1 ≤ k) (x : Nat) (hx : x < 3*k+6) :
    ∃ j, j < k+4 ∧ run k x (pw [false, true] (k+2)) = cc k j := by
  by_cases hA : x % 2 = 0 ∧ x ≤ 2*k+4
  · have c : cc k (x/2) = x := cc_lo k (x/2) x (by omega) (by omega)
    obtain ⟨j', hj', hr⟩ := rotE k (k+2) (x/2) (by omega)
    rw [c] at hr
    exact ⟨j', hj', hr⟩
  by_cases hB : x = 1
  · have c : cc k (k+3) = x := by
      rw [cc_hi k (k+3) (by omega)]
      omega
    obtain ⟨j', hj', hr⟩ := rotE k (k+2) (k+3) (by omega)
    rw [c] at hr
    exact ⟨j', hj', hr⟩
  by_cases hC : x % 2 = 1 ∧ x ≤ 2*k+3
  · exact toC_helper k x ((x-1)/2) (by omega)
      (odd_desc k ((x-1)/2) x (by omega) (by omega) (by omega))
  by_cases hD : x % 2 = 1
  · exact toC_helper k x (k+2-(x-2*k-5)/2) (by omega)
      (tail_odd k hk (k+2-(x-2*k-5)/2) ((x-2*k-5)/2) x (by omega) (by omega) (by omega))
  · exact toC_helper k x ((x-2*k-4)/2+1) (by omega)
      (tail_even k hk ((x-2*k-4)/2) x (by omega) (by omega) (by omega))

def uu (k : Nat) : List Bool := true :: pw [false, true] (k+4)

theorem run_a_cons (k x : Nat) (w : List Bool) : run k x (true :: w) = run k (da k x) w := rfl

theorem run_uu (k x : Nat) : run k x (uu k) = run k (da k x) (pw [false, true] (k+4)) :=
  run_a_cons k x (pw [false, true] (k+4))

theorem U0 (k j : Nat) (hj : j = 0) : run k (cc k j) (uu k) = cc k 0 := by
  have h1 : da k (cc k j) = cc k 0 := by
    rw [cc_lo k j 0 (by omega) (by omega), cc_lo k 0 0 (by omega) (by omega)]
    exact da0 k
  rw [run_uu, h1]
  exact rotB k (k+4) 0 0 (by omega) (by omega) (by omega) (by omega)

theorem U1 (k j : Nat) (hj : j = 1) : run k (cc k j) (uu k) = cc k (k+3) := by
  have h1 : da k (cc k j) = cc k (k+3) := by
    rw [cc_lo k j 2 (by omega) (by omega), cc_hi k (k+3) (by omega)]
    exact da2 k
  rw [run_uu, h1]
  exact rotB k (k+4) (k+3) (k+3) (by omega) (by omega) (by omega) (by omega)

theorem U3 (k j : Nat) (hj : j = k+3) : run k (cc k j) (uu k) = cc k 1 := by
  have h1 : da k (cc k j) = cc k 1 := by
    rw [cc_hi k j (by omega), cc_lo k 1 2 (by omega) (by omega)]
    exact da1 k
  rw [run_uu, h1]
  exact rotB k (k+4) 1 1 (by omega) (by omega) (by omega) (by omega)

theorem Umid (k j r : Nat) (h2 : 2 ≤ j) (h3 : j ≤ k+1) (hr : r = k+4-j) :
    run k (cc k j) (uu k) = cc k r := by
  have h1 : da k (cc k j) = 2*(j-1)+1 := by
    rw [cc_lo k j (2*j) (by omega) rfl]
    exact da_even_mid k (2*j) (2*(j-1)+1) (by omega) (by omega) (by omega) (by omega)
  have e : pw [false, true] (k+4) = pw [false, true] (j-1) ++ pw [false, true] (k+5-j) := by
    rw [← pw_add]
    exact congrArg (pw [false, true]) (by omega)
  have hd := odd_desc k (j-1) (2*(j-1)+1) rfl (by omega) (by omega)
  have hr2 := rotB k (k+5-j) (k+3) r (by omega) (by omega) (by omega) (by omega)
  rw [cc_hi k (k+3) (by omega)] at hr2
  rw [run_uu, h1, e, run_append, hd]
  exact hr2

theorem Uk2 (k j : Nat) (hk : 1 ≤ k) (hj : j = k+2) : run k (cc k j) (uu k) = cc k 1 := by
  have h1 : da k (cc k j) = 2*k+5 := by
    rw [cc_lo k j (2*k+4) (by omega) (by omega)]
    exact da_2k4 k (2*k+4) (2*k+5) rfl rfl
  have e : pw [false, true] (k+4) = pw [false, true] (k+2) ++ pw [false, true] 2 :=
    pw_add [false, true] (k+2) 2
  have ho := tail_odd k hk (k+2) 0 (2*k+5) (by omega) (by omega) (by omega)
  have hr2 := rotB k 2 (k+3) 1 (by omega) (by omega) (by omega) (by omega)
  rw [cc_hi k (k+3) (by omega)] at hr2
  rw [run_uu, h1, e, run_append, ho]
  exact hr2

theorem Nq (k : Nat) (hk : 1 ≤ k) : ∀ q, q ≤ k+1 → ∃ w, run k (cc k (k+2)) w = run k (cc k q) w
  | 0, _ => by
    refine ⟨uu k ++ pw [false, true] (k+2) ++ uu k, ?_⟩
    simp only [run_append]
    rw [Uk2 k (k+2) hk rfl, U0 k 0 rfl]
    rw [rotA k (k+2) 1 (k+3) (by omega) (by omega), rotA k (k+2) 0 (k+2) (by omega) (by omega)]
    rw [U3 k (k+3) rfl, Uk2 k (k+2) hk rfl]
  | q+1, hq => by
    obtain ⟨w', hw'⟩ := Nq k hk q (by omega)
    by_cases h0 : q = 0
    · refine ⟨uu k ++ pw [false, true] (k+3) ++ w', ?_⟩
      simp only [run_append]
      rw [Uk2 k (k+2) hk rfl, U1 k (q+1) (by omega)]
      rw [rotB k (k+3) 1 q (by omega) (by omega) (by omega) (by omega),
        rotB k (k+3) (k+3) (k+2) (by omega) (by omega) (by omega) (by omega)]
      exact hw'.symm
    · refine ⟨uu k ++ pw [false, true] (q-1) ++ w', ?_⟩
      simp only [run_append]
      rw [Uk2 k (k+2) hk rfl, Umid k (q+1) (k+3-q) (by omega) (by omega) (by omega)]
      rw [rotA k (q-1) 1 q (by omega) (by omega), rotA k (q-1) (k+3-q) (k+2) (by omega) (by omega)]
      exact hw'.symm

theorem Nall (k : Nat) (hk : 1 ≤ k) (q : Nat) (hq : q < k+4) :
    ∃ w, run k (cc k (k+2)) w = run k (cc k q) w := by
  by_cases h1 : q ≤ k+1
  · exact Nq k hk q h1
  by_cases h2 : q = k+2
  · exact ⟨[], by rw [h2]⟩
  · exact ⟨uu k, by rw [Uk2 k (k+2) hk rfl, U3 k q (by omega)]⟩

theorem Mpair (k : Nat) (hk : 1 ≤ k) (p q : Nat) (hp : p < k+4) (hq : q < k+4) :
    ∃ w, run k (cc k p) w = run k (cc k q) w := by
  have hs : ∃ s, run k (cc k p) (pw [false, true] s) = cc k (k+2) := by
    by_cases h : p ≤ k+2
    · exact ⟨k+2-p, rotA k (k+2-p) p (k+2) (by omega) (by omega)⟩
    · exact ⟨k+3, rotB k (k+3) p (k+2) (by omega) (by omega) (by omega) (by omega)⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨q', hq', hr⟩ := rotE k s q hq
  obtain ⟨w', hw'⟩ := Nall k hk q' hq'
  refine ⟨pw [false, true] s ++ w', ?_⟩
  rw [run_append, run_append, hs, hr]
  exact hw'

theorem pairs (k : Nat) (hk : 1 ≤ k) (x y : Nat) (hx : x < 3*k+6) (hy : y < 3*k+6) :
    ∃ w, run k x w = run k y w := by
  obtain ⟨p, hp, ex⟩ := toC k hk x hx
  obtain ⟨q, hq, ey⟩ := toC k hk y hy
  obtain ⟨w', hw'⟩ := Mpair k hk p q hp hq
  refine ⟨pw [false, true] (k+2) ++ w', ?_⟩
  rw [run_append, run_append, ex, ey]
  exact hw'

theorem sync_upto (k : Nat) (hk : 1 ≤ k) : ∀ n, n ≤ 3*k+6 →
    ∃ w : List Bool, ∀ x, x < n → run k x w = run k 0 w
  | 0, _ => ⟨[], fun x hx => absurd hx (by omega)⟩
  | n+1, hn => by
    obtain ⟨w1, h1⟩ := sync_upto k hk n (by omega)
    obtain ⟨w2, h2⟩ := pairs k hk (run k n w1) (run k 0 w1) (run_lt k w1 n (by omega))
      (run_lt k w1 0 (by omega))
    refine ⟨w1 ++ w2, fun x hx => ?_⟩
    rw [run_append, run_append]
    by_cases hxn : x < n
    · rw [h1 x hxn]
    · have hxe : x = n := by omega
      rw [hxe]
      exact h2

end Sync

theorem arxc30003_synchronizing (k : Nat) (hk : 1 ≤ k) :
    ∃ w : List Bool, ∀ i j, i < 3*k+6 → j < 3*k+6 → run k i w = run k j w := by
  obtain ⟨w, hw⟩ := Sync.sync_upto k hk (3*k+6) (Nat.le_refl _)
  exact ⟨w, fun i j hi hj => (hw i hi).trans (hw j hj).symm⟩

theorem arxc30003_Ak_all_k (k : Nat) (hk : 1 ≤ k) :
    (∃ w : List Bool, ∀ i j, i < 3*k+6 → j < 3*k+6 → run k i w = run k j w) ∧
    ((wk k).length = 4*k+8 ∧
    run k 0 (wk k) = run k 2 (wk k) ∧
    run k 0 (wk k) = run k (2*k+5) (wk k) ∧
    (∀ w : List Bool, w.length < 4*k+8 → ∀ q, 0 < q → q < 3*k+6 → run k 0 w ≠ run k q w) ∧
    (∀ w : List Bool, w.length = 4*k+8 → ∀ q, 0 < q → q < 3*k+6 → run k 0 w = run k q w →
        w = wk k ∧ (q = 2 ∨ q = 2*k+5))) :=
  ⟨arxc30003_synchronizing k hk, arxc30003_shortest_compressing_word_all_k k hk⟩

end ARXC30003All
