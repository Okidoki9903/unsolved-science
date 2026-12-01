import Std

namespace ThreeToFour

abbrev Move := Nat × Nat
abbrev Board := List Move

/-- Each undirected edge occurs once, with its smaller vertex first. -/
def edges : List (Nat × Nat) := [
  (0,1),(0,2),(1,2),
  (0,9),(1,9),
  (2,4),(2,5),(2,6),(2,7),(2,8),
  (4,7),(4,8),(5,7),(5,8),(6,7),(6,8),
  (5,9),(6,9),(7,9),(8,9)]

def adjacent (u v : Nat) : Bool := edges.contains (min u v, max u v)

def colorsAt (q : Nat) (b : Board) (v : Nat) : List Nat :=
  (List.range q).reverse.filter fun c =>
    b.all fun (u, d) => c != d || !adjacent u v

def prefixLegal (q : Nat) : Board → Board → Bool
  | _, [] => true
  | b, (v,c) :: tail =>
    v < 10 && b.all (fun p => p.1 != v) && (colorsAt q b v).contains c &&
      prefixLegal q ((v,c) :: b) tail

def opening : Board := [(0,0),(1,1),(2,2)]

/-- Rows store the currently legal named colors at each uncolored vertex. -/
abbrev Rows := List (Nat × List Nat)

def rowsAt (q : Nat) (b : Board) : Rows :=
  ((List.range 10).reverse.filter (fun v => b.all (fun p => p.1 != v))).map
    (fun v => (v, colorsAt q b v))

/-- With one unit of fuel per blank vertex, this evaluates ordinary alternating
play. Both players may choose any blank vertex and any legal named color. -/
def win (q : Nat) : Nat → Bool → Board → Bool
  | 0, _, b => (rowsAt q b).isEmpty
  | fuel+1, alice, b =>
    let r := rowsAt q b
    if r.isEmpty then true
    else if r.any (fun p => p.2.isEmpty) then false
    else if alice then r.any (fun p =>
      p.2.any (fun c => win q fuel false ((p.1,c) :: b)))
    else r.all (fun p =>
      p.2.all (fun c => win q fuel true ((p.1,c) :: b)))

def aliceWinsAfter (q : Nat) (history : Board) : Bool :=
  let r := rowsAt q history
  win q r.length (history.length % 2 == 0) history

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem common_legal_prefix :
    prefixLegal 3 [] opening = true ∧ prefixLegal 4 [] opening = true := by decide

theorem three_colors : aliceWinsAfter 3 opening = true := by decide

theorem four_colors : aliceWinsAfter 4 opening = false := by decide

end ThreeToFour
