import Std

namespace MHGame

structure Table where
  size : Nat
  mul : Nat → Nat → Nat

def cyclic (n : Nat) : Table :=
  ⟨n, fun a b => (a+b) % n⟩

def productTable (g h : Table) : Table :=
  ⟨g.size * h.size, fun a b =>
    g.mul (a / h.size) (b / h.size) * h.size +
      h.mul (a % h.size) (b % h.size)⟩

def dihedral (n : Nat) : Table :=
  ⟨2*n, fun a b =>
    ((a/n + b/n) % 2) * n +
      (a%n + (if a/n = 0 then b%n else n - b%n)) % n⟩

def quaternion : Table :=
  ⟨8, fun a b =>
    let i := a / 4
    let j := a / 2 % 2
    let k := b / 4
    let l := b / 2 % 2
    ((i+k)%2)*4 + ((j+l)%2)*2 + (a%2+b%2+j*k+i*k+j*l)%2⟩

def c2c2 := productTable (cyclic 2) (cyclic 2)
def c2c4 := productTable (cyclic 2) (cyclic 4)
def c2c2c2 := productTable (cyclic 2) c2c2
def c3c3 := productTable (cyclic 3) (cyclic 3)

inductive TieRule
  | leaderIdentity
  | anyIdentity
  | relaxed
  deriving DecidableEq

def roundProducts (g : Table) : List Nat → List Nat
  | a::b::c::tail => g.mul (g.mul a b) c :: roundProducts g tail
  | [a,b] => [g.mul a b]
  | [a] => [a]
  | [] => []

def score (play products : List Nat) (target : Nat) : Nat :=
  products.countP (fun x => play.idxOf x % 3 == target)

def admissible (r : TieRule) (tied leader owner : Bool) : Bool :=
  if tied then
    match r with
    | .leaderIdentity => leader && owner
    | .anyIdentity => owner
    | .relaxed => leader || owner
  else leader

theorem admissible_relaxed (r : TieRule) (tied leader owner : Bool) :
    admissible r tied leader owner = true →
      admissible .relaxed tied leader owner = true := by
  cases r <;> cases tied <;> cases leader <;> cases owner <;> decide

def wins (g : Table) (rule : TieRule) (target : Nat) (play : List Nat) : Bool :=
  let products := roundProducts g play
  let points := score play products target
  let rival1 := score play products ((target+1)%3)
  let rival2 := score play products ((target+2)%3)
  let greatest := max points (max rival1 rival2)
  let tied := points == greatest && (rival1 == greatest || rival2 == greatest) ||
    rival1 == greatest && rival2 == greatest
  let ownsIdentity := play.idxOf 0 % 3 == target
  admissible rule tied (points == greatest) ownsIdentity

-- Existential branching at the target's turns, universal branching at both rivals' turns.
def forces (g : Table) (rule : TieRule) (target : Nat) :
    Nat → List Nat → List Nat → Prop
  | 0, play, _ => wins g rule target play = true
  | fuel+1, play, free =>
    if play.length % 3 = target then
      ∃ x ∈ free, forces g rule target fuel (play ++ [x]) (free.erase x)
    else
      ∀ x ∈ free, forces g rule target fuel (play ++ [x]) (free.erase x)

def forceCheck (g : Table) (rule : TieRule) (target : Nat) :
    Nat → List Nat → List Nat → Bool
  | 0, play, _ => wins g rule target play
  | fuel+1, play, free =>
    let child := fun x => forceCheck g rule target fuel (play ++ [x]) (free.erase x)
    if play.length % 3 = target then free.any child else free.all child

theorem forceCheck_correct (g : Table) (r : TieRule) (p n : Nat)
    (play free : List Nat) :
    forceCheck g r p n play free = true ↔ forces g r p n play free := by
  induction n generalizing play free with
  | zero => rfl
  | succ n ih =>
    simp only [forceCheck, forces]
    split
    · simp only [List.any_eq_true, ih]
    · simp only [List.all_eq_true, ih]

def canForce (g : Table) (rule : TieRule) (target : Nat) : Prop :=
  forces g rule target g.size [] (List.range g.size)

def possible (g : Table) (rule : TieRule) : Bool :=
  [0, 1, 2].any (fun p => forceCheck g rule p g.size [] (List.range g.size))

theorem possible_correct (g : Table) (r : TieRule) :
    possible g r = true ↔ ∃ p ∈ [0, 1, 2], canForce g r p := by
  simp only [possible, List.any_eq_true, canForce, forceCheck_correct]

theorem wins_relaxed (g : Table) (r : TieRule) (p : Nat) (play : List Nat)
    (h : wins g r p play = true) : wins g .relaxed p play = true := by
  exact admissible_relaxed r _ _ _ h

theorem forces_relaxed (g : Table) (r : TieRule) (p n : Nat)
    (play free : List Nat) (h : forces g r p n play free) :
    forces g .relaxed p n play free := by
  induction n generalizing play free with
  | zero => exact wins_relaxed g r p play h
  | succ n ih =>
    simp only [forces] at h ⊢
    split at h <;> rename_i turn
    · simp only [turn, ite_true]
      obtain ⟨x, hx, future⟩ := h
      exact ⟨x, hx, ih _ _ future⟩
    · simp only [turn, ite_false]
      exact fun x hx => ih _ _ (h x hx)

theorem no_forcing_winner (g : Table) (r : TieRule)
    (h : possible g r = false) : ¬ ∃ p ∈ [0, 1, 2], canForce g r p := by
  intro hp
  have := (possible_correct g r).mpr hp
  simp [h] at this

theorem no_relaxed_winner (g : Table) (r : TieRule)
    (h : possible g .relaxed = false) : ¬ ∃ p ∈ [0, 1, 2], canForce g r p := by
  rintro ⟨p, hp, hForce⟩
  exact no_forcing_winner g .relaxed h ⟨p, hp, forces_relaxed g r p _ _ _ hForce⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem C9_no_relaxed : possible (cyclic 9) .relaxed = false := by decide
theorem C8_no_relaxed : possible (cyclic 8) .relaxed = false := by decide
theorem C2xC4_no_relaxed : possible c2c4 .relaxed = false := by decide
theorem C3xC3_no_relaxed : possible c3c3 .relaxed = false := by decide
theorem C2xC2xC2_yes : possible c2c2c2 .leaderIdentity = true := by decide
theorem D4_no_top_tie : possible (dihedral 4) .leaderIdentity = false := by decide
theorem D4_no_any_tie : possible (dihedral 4) .anyIdentity = false := by decide
theorem Q8_no_top_tie : possible quaternion .leaderIdentity = false := by decide
theorem Q8_no_any_tie : possible quaternion .anyIdentity = false := by decide

theorem C9_no_forcing_winner (r : TieRule) :
    ¬ ∃ p ∈ [0, 1, 2], canForce (cyclic 9) r p :=
  no_relaxed_winner _ _ C9_no_relaxed

theorem C8_no_forcing_winner (r : TieRule) :
    ¬ ∃ p ∈ [0, 1, 2], canForce (cyclic 8) r p :=
  no_relaxed_winner _ _ C8_no_relaxed

theorem C2xC4_no_forcing_winner (r : TieRule) :
    ¬ ∃ p ∈ [0, 1, 2], canForce c2c4 r p :=
  no_relaxed_winner _ _ C2xC4_no_relaxed

theorem C3xC3_no_forcing_winner (r : TieRule) :
    ¬ ∃ p ∈ [0, 1, 2], canForce c3c3 r p :=
  no_relaxed_winner _ _ C3xC3_no_relaxed

theorem C2xC2xC2_has_forcing_winner :
    ∃ p ∈ [0, 1, 2], canForce c2c2c2 .leaderIdentity p :=
  (possible_correct _ _).mp C2xC2xC2_yes

theorem D4_no_forcing_winner_leader_ties :
    ¬ ∃ p ∈ [0, 1, 2], canForce (dihedral 4) .leaderIdentity p :=
  no_forcing_winner _ _ D4_no_top_tie

theorem D4_no_forcing_winner_identity_ties :
    ¬ ∃ p ∈ [0, 1, 2], canForce (dihedral 4) .anyIdentity p :=
  no_forcing_winner _ _ D4_no_any_tie

theorem Q8_no_forcing_winner_leader_ties :
    ¬ ∃ p ∈ [0, 1, 2], canForce quaternion .leaderIdentity p :=
  no_forcing_winner _ _ Q8_no_top_tie

theorem Q8_no_forcing_winner_identity_ties :
    ¬ ∃ p ∈ [0, 1, 2], canForce quaternion .anyIdentity p :=
  no_forcing_winner _ _ Q8_no_any_tie

end MHGame
