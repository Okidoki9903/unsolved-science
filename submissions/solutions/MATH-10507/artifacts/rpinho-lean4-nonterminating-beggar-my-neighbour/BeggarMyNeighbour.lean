import Mathlib

/-!
# A non-terminating game of Beggar-My-Neighbour (MATH-10507)

Answers the question "Is there a non-terminating game of Beggar-My-Neighbour?" (Conway's
"anti-Hilbert problem") in the affirmative, by formally checking the witness deal found by
Brayden Casella and published in

  B. Casella, P. M. Anderson, M. Kleber, R. P. Mann, R. Nessler, W. Rucklidge, S. G. Williams,
  N. Wu, *A Non-Terminating Game of Beggar-My-Neighbor*, arXiv:2403.13855 (2024).

The deal and the cycle are theirs; this file is an independent kernel check of them.

## Rules (Encyclopaedia Britannica 1911, as quoted in the paper)

A standard 52-card pack is split into two face-down hands of 26 cards. Player 1 starts.
The player to move turns the top card of their hand onto a central pile.
* An ace, king, queen or jack (a *penalty card*) obliges the opponent to pay 4, 3, 2 or 1
  cards respectively, one at a time, onto the pile.
* If a penalty card turns up during a payment, the payment stops and the other player must
  now pay to the new penalty card.
* If a payment is completed with number cards only, the player of the last penalty card takes
  the whole pile, puts it under their hand in the order it was played, and leads next.
* With no payment pending, the players simply alternate.
The game ends when the player who has to turn up a card has none.

## What is proved

* `deal_is_standard`: the two hands have 26 cards each and together are exactly the 52 cards
  of a standard pack (`List.Perm` with `fullDeck`; suits included).
* `casella_never_ends`: from this deal, the player to move always has a card, forever.
* `casella_hands_never_empty`: stronger, at every moment both hands are nonempty (so the game
  does not end under the variant rule "a player with no cards loses" either).
* `exists_nonterminating_game`: the final answer, `∃` a deal of a standard pack whose game
  never ends.

Method. The game is defined for any card type with a penalty function. `step_map` shows the
play only depends on the penalties (0 for number cards, 1..4 for J,Q,K,A), so it suffices to
run the game on penalty values. There, `decide` checks that after 34 card plays the published
repeating position is reached and that it returns to itself after 440 more card plays
(62 tricks), with both hands nonempty all along.
-/

namespace BMN

set_option maxRecDepth 100000

/-- A game position: the two hands (top card first), the central pile (in the order played),
whose turn it is (`p2 = true` means player 2), and the number of cards still owed by the
player to move (`0` = no payment pending). -/
structure State (α : Type) where
  h1 : List α
  h2 : List α
  pile : List α
  p2 : Bool
  owed : Nat
deriving DecidableEq

variable {α β : Type}

/-- One card play. `none` means the game is over: the player to move has no card. -/
def step (pen : α → Nat) (s : State α) : Option (State α) :=
  match (if s.p2 then s.h2 else s.h1) with
  | [] => none
  | c :: rest =>
    let pile := s.pile ++ [c]
    let h1 := if s.p2 then s.h1 else rest
    let h2 := if s.p2 then rest else s.h2
    if pen c ≠ 0 then
      -- a penalty card: the opponent now owes `pen c` cards
      some ⟨h1, h2, pile, !s.p2, pen c⟩
    else if s.owed = 0 then
      -- an ordinary card with no payment pending: the turn passes
      some ⟨h1, h2, pile, !s.p2, 0⟩
    else if s.owed = 1 then
      -- the payment is complete: the opponent takes the pile (in play order) and leads
      if s.p2 then some ⟨h1 ++ pile, h2, [], false, 0⟩
      else some ⟨h1, h2 ++ pile, [], true, 0⟩
    else
      -- the payment continues
      some ⟨h1, h2, pile, s.p2, s.owed - 1⟩

/-- `n` card plays; `none` if the game ended on the way. -/
def run (pen : α → Nat) : Nat → State α → Option (State α)
  | 0, s => some s
  | n + 1, s => (step pen s).bind (run pen n)

/-- The game from a position ends if some finite number of card plays reaches the end. -/
def Ends (pen : α → Nat) (s : State α) : Prop := ∃ n, run pen n s = none

def State.map (f : α → β) (s : State α) : State β :=
  ⟨s.h1.map f, s.h2.map f, s.pile.map f, s.p2, s.owed⟩

/-- Play only depends on the penalty values of the cards. -/
theorem step_map (pen : α → Nat) (s : State α) :
    (step pen s).map (State.map pen) = step id (s.map pen) := by
  rcases s with ⟨h1, h2, pile, p2, owed⟩
  cases p2
  · cases h1 with
    | nil => simp [step, State.map]
    | cons c rest =>
      by_cases hc : pen c = 0 <;> by_cases h0 : owed = 0 <;> by_cases h1' : owed = 1 <;>
        simp [step, State.map, hc, h0, h1']
  · cases h2 with
    | nil => simp [step, State.map]
    | cons c rest =>
      by_cases hc : pen c = 0 <;> by_cases h0 : owed = 0 <;> by_cases h1' : owed = 1 <;>
        simp [step, State.map, hc, h0, h1']

theorem run_map (pen : α → Nat) (n : Nat) (s : State α) :
    (run pen n s).map (State.map pen) = run id n (s.map pen) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    simp only [run]
    rw [← step_map]
    cases h : step pen s with
    | none => simp
    | some t => simp [ih]

theorem run_add (pen : α → Nat) (m n : Nat) (s : State α) :
    run pen (m + n) s = (run pen m s).bind (run pen n) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step pen s with
    | none => simp
    | some t => simp [ih]

/-- If `c` returns to itself after `p` plays, it returns after any multiple of `p`. -/
theorem run_mul (pen : α → Nat) (p : Nat) (c : State α) (h : run pen p c = some c) :
    ∀ k, run pen (p * k) c = some c := by
  intro k
  induction k with
  | zero => simp [run]
  | succ k ih => rw [Nat.mul_succ, run_add, ih]; simpa using h

/-- Walk `n` plays and check that both hands are nonempty at every position seen
(before each of the `n` plays). -/
def allGood (pen : α → Nat) : Nat → State α → Bool
  | 0, _ => true
  | n + 1, s => (!s.h1.isEmpty && !s.h2.isEmpty) &&
      match step pen s with
      | some t => allGood pen n t
      | none => false

theorem allGood_spec (pen : α → Nat) (n : Nat) (s : State α) (h : allGood pen n s = true) :
    ∀ r < n, ∃ t, run pen r s = some t ∧ t.h1 ≠ [] ∧ t.h2 ≠ [] := by
  induction n generalizing s with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    simp only [allGood, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨h1, h2⟩, hs⟩ := h
    cases r with
    | zero => exact ⟨s, rfl, by simpa using h1, by simpa using h2⟩
    | succ r =>
      cases hst : step pen s with
      | none => rw [hst] at hs; simp at hs
      | some t =>
        rw [hst] at hs
        obtain ⟨u, hu, hu1, hu2⟩ := ih t hs r (by omega)
        exact ⟨u, by simp [run, hst, hu], hu1, hu2⟩

/-! ## Cards and the standard pack -/

/-- A card: rank `0..12` stands for `2,3,...,10,J,Q,K,A`; suit `0..3`. -/
abbrev Card := Fin 13 × Fin 4

/-- Penalty: jack 1, queen 2, king 3, ace 4, number cards 0. -/
def penalty (c : Card) : Nat :=
  if c.1.val = 9 then 1 else if c.1.val = 10 then 2 else if c.1.val = 11 then 3
  else if c.1.val = 12 then 4 else 0

/-- The 52 cards of a standard pack. -/
def fullDeck : List Card :=
  (List.finRange 13).flatMap fun r => (List.finRange 4).map fun s => (r, s)

def initial (d1 d2 : List α) : State α := ⟨d1, d2, [], false, 0⟩

/-- Casella's deal, player 1: `---K---Q-KQAJ-----AAJ--J--` (top card first; `-` = number card,
the concrete number ranks and suits are immaterial to play and chosen to make a standard pack). -/
def casella1 : List Card :=
  [(0, 0), (0, 1), (0, 2), (11, 0), (0, 3), (1, 0), (1, 1), (10, 0), (1, 2), (11, 1), (10, 1),
   (12, 0), (9, 0), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (12, 1), (12, 2), (9, 1), (3, 0),
   (3, 1), (9, 2), (3, 2), (3, 3)]

/-- Casella's deal, player 2: `----------Q----KQ-J-----KA`. -/
def casella2 : List Card :=
  [(4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (6, 0), (6, 1), (10, 2),
   (6, 2), (6, 3), (7, 0), (7, 1), (11, 2), (10, 3), (7, 2), (9, 3), (7, 3), (8, 0), (8, 1),
   (8, 2), (8, 3), (11, 3), (12, 3)]

theorem deal_is_standard :
    casella1.length = 26 ∧ casella2.length = 26 ∧ (casella1 ++ casella2).Perm fullDeck := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- The published repeating position (player 1 `---AAJ--J--------K---------Q-Q-K---Q-KAQJ-`,
player 2 `-----KA-J-`, empty pile, player 2 to move), in penalty values. -/
def cycleState : State Nat :=
  ⟨[0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0,
    3, 0, 0, 0, 2, 0, 3, 4, 2, 1, 0],
   [0, 0, 0, 0, 0, 3, 4, 0, 1, 0], [], true, 0⟩

theorem initial_map : (initial casella1 casella2).map penalty =
    ⟨[0, 0, 0, 3, 0, 0, 0, 2, 0, 3, 2, 4, 1, 0, 0, 0, 0, 0, 4, 4, 1, 0, 0, 1, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 2, 0, 1, 0, 0, 0, 0, 0, 3, 4], [],
     false, 0⟩ := by
  decide

/-- 34 card plays (4 tricks) lead from the deal to the repeating position. -/
theorem reach_cycle : run id 34 ((initial casella1 casella2).map penalty) = some cycleState := by
  rw [initial_map]; decide

/-- The repeating position returns after 440 card plays (62 tricks). -/
theorem cycle : run id 440 cycleState = some cycleState := by
  decide

theorem good_prefix : allGood id 34 ((initial casella1 casella2).map penalty) = true := by
  rw [initial_map]; decide

theorem good_cycle : allGood id 440 cycleState = true := by
  decide

/-- On penalty values: every position of the game has both hands nonempty. -/
theorem abstract_good (n : Nat) : ∃ t, run id n ((initial casella1 casella2).map penalty) = some t
    ∧ t.h1 ≠ [] ∧ t.h2 ≠ [] := by
  by_cases hn : n < 34
  · exact allGood_spec id 34 _ good_prefix n hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = 34 + m := ⟨n - 34, by omega⟩
    have hm : m = 440 * (m / 440) + m % 440 := (Nat.div_add_mod m 440).symm
    rw [run_add, reach_cycle, hm]
    simp only [Option.bind_some]
    rw [run_add, run_mul id 440 cycleState cycle]
    exact allGood_spec id 440 _ good_cycle _ (Nat.mod_lt _ (by norm_num))

/-- From Casella's deal, at every moment both players still hold cards. -/
theorem casella_hands_never_empty (n : Nat) :
    ∃ t, run penalty n (initial casella1 casella2) = some t ∧ t.h1 ≠ [] ∧ t.h2 ≠ [] := by
  obtain ⟨u, hu, hu1, hu2⟩ := abstract_good n
  rw [← run_map] at hu
  cases h : run penalty n (initial casella1 casella2) with
  | none => rw [h] at hu; simp at hu
  | some t =>
    rw [h] at hu
    simp only [Option.map_some, Option.some.injEq] at hu
    subst hu
    refine ⟨t, rfl, ?_, ?_⟩
    · intro ht; apply hu1; simp [State.map, ht]
    · intro ht; apply hu2; simp [State.map, ht]

/-- The game from Casella's deal never ends. -/
theorem casella_never_ends : ¬ Ends penalty (initial casella1 casella2) := by
  rintro ⟨n, hn⟩
  obtain ⟨t, ht, -⟩ := casella_hands_never_empty n
  rw [hn] at ht
  simp at ht

/-- **Answer to MATH-10507.** There is a deal of a standard 52-card pack into two hands of 26
for which Beggar-My-Neighbour never terminates. -/
theorem exists_nonterminating_game :
    ∃ d1 d2 : List Card, d1.length = 26 ∧ d2.length = 26 ∧ (d1 ++ d2).Perm fullDeck ∧
      ¬ Ends penalty (initial d1 d2) :=
  ⟨casella1, casella2, deal_is_standard.1, deal_is_standard.2.1, deal_is_standard.2.2,
    casella_never_ends⟩

end BMN
