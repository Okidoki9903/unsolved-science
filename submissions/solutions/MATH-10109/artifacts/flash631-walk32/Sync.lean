import Std

namespace TernaryWalk

def rows : List Nat :=
  [209,57,85,177,29,109,205,229,233,173,99,139,39,120,75,135,
   180,216,116,236,226,18,156,198,170,46,78]

def src (r : Nat) := r % 2
def dst (r : Nat) := 1 - (r / 2) % 2
def unmarked (r : Nat) : Int := 1 - (src r : Int)
def score (r : Nat) : Int :=
  unmarked r - if r ∈ [18,109,205,229,233,173] then 1 else 0

def bound (r : Nat) : Int :=
  if src r ≠ dst r then 2 * (src r : Int) - 1
  else if r ∈ [18,109,205,229,233,173] then 1 else 0

-- The mask has a one wherever exactly two of a, b and c have a one.
def compatible (a b c : Nat) : Bool :=
  let mask := ((a &&& b) ||| (a &&& c) ||| (b &&& c)) ^^^ (a &&& b &&& c)
  mask / 4 == 0

def localTest (a b c : Nat) : Bool :=
  if !compatible a b c || (a == b && b == c) then true else
  let i := src a + src b + src c
  let j := dst a + dst b + dst c
  let v := score a + score b + score c
  (i == 2 || j == 1) &&
    (!(i == j && (i == 1 || i == 2)) ||
      ((a != 236 && b != 236 && c != 236) &&
       (i != 2 || (decide (v ≤ 0) && decide (v < bound a + bound b + bound c)))))

set_option maxHeartbeats 10000000 in
theorem table : (rows.all fun a => rows.all fun b => rows.all fun c => localTest a b c) = true := by
  decide +kernel

theorem atRow {a b c : Nat} (ha : a ∈ rows) (hb : b ∈ rows) (hc : c ∈ rows)
    (h : compatible a b c = true) (hne : ¬ (a = b ∧ b = c)) :
    (src a + src b + src c = 2 ∨ dst a + dst b + dst c = 1) ∧
    ((src a + src b + src c = dst a + dst b + dst c ∧
      (src a + src b + src c = 1 ∨ src a + src b + src c = 2)) →
     ((a ≠ 236 ∧ b ≠ 236 ∧ c ≠ 236) ∧
     (src a + src b + src c = 2 →
      (score a + score b + score c ≤ 0 ∧
       score a + score b + score c < bound a + bound b + bound c)))) := by
  have H := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table a ha) b hb) c hc
  simp [localTest, h, hne] at H
  grind

abbrev Walk := Nat → Nat

def total (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total f n + f n

structure Accepted (a : Walk) : Prop where
  valid : ∀ n, a n ∈ rows
  period : ∀ n, a (n+32) = a n
  ports : ∀ n, dst (a n) = src (a (n+1))
  window : (∃ n, a n = 236) ∨
    (total (fun n => unmarked (a n)) 32 ≤ 21 ∧
     bound (a 0) ≤ total (fun n => score (a n)) 32)

def state (a b c : Walk) (t : Nat) := src (a t) + src (b t) + src (c t)

theorem around (P : Nat → Prop) (per : ∀ n, P (n+32) ↔ P n)
    (step : ∀ n, P n → P (n+1)) {t : Nat} (h : P t) : ∀ n, P n := by
  intro n
  have fw : ∀ k, P (t+k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact step _ ih
  have cyc : ∀ k, P (n+32*k) ↔ P n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  apply (cyc t).mp
  have he : n + 32*t = t + (n + 31*t) := by omega
  rw [he]
  exact fw _

theorem distinctAt {a b c : Walk} {k t : Nat} (hk : k = 1 ∨ k = 2)
    (hs : state a b c t = k) : ¬ (a t = b t ∧ b t = c t) := by
  rintro ⟨h,g⟩
  simp only [state, h, g] at hs
  omega

theorem lock {a b c : Walk} (ha : Accepted a) (hb : Accepted b) (hc : Accepted c)
    (ok : ∀ t, compatible (a t) (b t) (c t) = true)
    (hne : ∃ t, ¬ (a t = b t ∧ b t = c t)) :
    ∃ k, (k = 1 ∨ k = 2) ∧ ∀ t, state a b c t = k := by
  have per (t) : state a b c (t+32) = state a b c t := by
    simp only [state, ha.period, hb.period, hc.period]
  have edge (t) (h : ¬ (a t = b t ∧ b t = c t)) :
      state a b c t = 2 ∨ state a b c (t+1) = 1 := by
    have g := (atRow (ha.valid t) (hb.valid t) (hc.valid t) (ok t) h).1
    rw [ha.ports, hb.ports, hc.ports] at g
    exact g
  by_cases hex : ∃ t, state a b c t = 2
  · obtain ⟨t, ht⟩ := hex
    refine ⟨2, Or.inr rfl, ?_⟩
    intro i
    apply Classical.byContradiction
    intro hn
    have step (j) (hj : state a b c j ≠ 2) : state a b c (j+1) ≠ 2 := by
      intro h2
      have d : ¬ (a j = b j ∧ b j = c j) := by
        rintro ⟨h,g⟩
        rw [state, ← ha.ports, ← hb.ports, ← hc.ports, h, g] at h2
        omega
      have := (edge j d).resolve_left hj
      omega
    exact around (fun n => state a b c n ≠ 2) (by intro n; rw [per]) step hn t ht
  · obtain ⟨t, ht⟩ := hne
    have nx (i) (hi : ¬ (a i = b i ∧ b i = c i)) :=
      (edge i hi).resolve_left (fun g => hex ⟨i,g⟩)
    exact ⟨1, Or.inl rfl, around (fun n => state a b c n = 1) (by intro n; rw [per])
      (fun i hi => nx i (distinctAt (Or.inl rfl) hi)) (nx t ht)⟩

theorem stateOne (a b c : Walk) (hs : ∀ n, state a b c n = 1) (m : Nat) :
    total (fun n => unmarked (a n)) m + total (fun n => unmarked (b n)) m +
    total (fun n => unmarked (c n)) m = 2 * (m : Int) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have g := hs m
    unfold state at g
    simp only [total, unmarked]
    unfold unmarked at ih
    omega

theorem stateTwo (a b c : Walk)
    (bound0 : score (a 0) + score (b 0) + score (c 0) < bound (a 0) + bound (b 0) + bound (c 0))
    (step : ∀ n, score (a n) + score (b n) + score (c n) ≤ 0) (m : Nat) :
    total (fun n => score (a n)) (m+1) + total (fun n => score (b n)) (m+1) +
    total (fun n => score (c n)) (m+1) < bound (a 0) + bound (b 0) + bound (c 0) := by
  induction m with
  | zero => simpa [total] using bound0
  | succ m ih =>
    simp only [total] at ih ⊢
    have g := step (m+1)
    omega

theorem synchronize {a b c : Walk} (ha : Accepted a) (hb : Accepted b) (hc : Accepted c)
    (ok : ∀ t, compatible (a t) (b t) (c t) = true) : a = b ∧ b = c := by
  by_cases h : ∃ t, ¬ (a t = b t ∧ b t = c t)
  · obtain ⟨k,hk,hs⟩ := lock ha hb hc ok h
    have fact (n : Nat) := (atRow (ha.valid n) (hb.valid n) (hc.valid n) (ok n)
      (distinctAt hk (hs n))).2 (by
        rw [ha.ports, hb.ports, hc.ports]
        change state a b c n = state a b c (n+1) ∧ _
        exact ⟨(hs n).trans (hs (n+1)).symm, by have hn := hs n; unfold state at hn; omega⟩)
    have A := ha.window.resolve_left (by rintro ⟨n,t⟩; exact (fact n).1.1 t)
    have B := hb.window.resolve_left (by rintro ⟨n,t⟩; exact (fact n).1.2.1 t)
    have C := hc.window.resolve_left (by rintro ⟨n,t⟩; exact (fact n).1.2.2 t)
    rcases hk with rfl | rfl
    · have := stateOne a b c hs 32
      omega
    · have := stateTwo a b c ((fact 0).2 (hs 0)).2 (fun n => ((fact n).2 (hs n)).1) 31
      rw [show 31 + 1 = 32 from rfl] at this
      omega
  · have same (n : Nat) : a n = b n ∧ b n = c n := Classical.byContradiction fun g => h ⟨n,g⟩
    exact ⟨funext fun n => (same n).1, funext fun n => (same n).2⟩

end TernaryWalk
