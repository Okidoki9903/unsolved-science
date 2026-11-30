import Mathlib.Data.Rat.Defs

namespace Dreidel

inductive Variant
  | dagstuhl
  | ubc
deriving DecidableEq

inductive Face
  | nun
  | gimel
  | hay
  | shin
deriving DecidableEq

structure State where
  active : Nat
  other : Nat
  pot : Nat
deriving DecidableEq

def faces : List Face := [.nun, .gimel, .hay, .shin]

def step (v : Variant) (s : State) (face : Face) : Option State :=
  let finish := fun a b p =>
    if p = 0 then
      let threshold := if v = .dagstuhl then 1 else 0
      if a ≤ threshold ∨ b ≤ threshold then none
      else some ⟨b-1, a-1, 2⟩
    else some ⟨b, a, p⟩
  match face with
  | .nun => finish s.active s.other s.pot
  | .gimel => finish (s.active + s.pot) s.other 0
  | .hay =>
      let half := (s.pot + if v = .dagstuhl then 1 else 0) / 2
      finish (s.active + half) s.other (s.pot - half)
  | .shin =>
      let cost := if v = .dagstuhl then 2 else 1
      if s.active < cost ∨ (v = .dagstuhl ∧ s.active = cost) then none
      else finish (s.active - cost) s.other (s.pot + cost)

def dagstuhlStates : List State :=
  [⟨2,2,2⟩, ⟨1,3,2⟩, ⟨2,3,1⟩, ⟨3,1,2⟩, ⟨3,2,1⟩,
   ⟨1,4,1⟩, ⟨1,1,4⟩, ⟨2,1,3⟩, ⟨4,1,1⟩, ⟨1,2,3⟩]

def ubcStates : List State :=
  [⟨1,1,2⟩, ⟨0,2,2⟩, ⟨1,2,1⟩, ⟨1,0,3⟩, ⟨2,0,2⟩,
   ⟨2,1,1⟩, ⟨0,1,3⟩, ⟨0,0,4⟩, ⟨0,3,1⟩, ⟨3,0,1⟩]

def dagstuhlFirst : List Rat :=
  [74156/17895, 24736/5965, 5112/1193, 64268/17895, 86828/17895,
   20896/5965, 48596/17895, 50636/17895, 50636/17895, 68276/17895]

def dagstuhlSecond : List Rat :=
  [3197231876/106743675, 3130084448/106743675, 223324104/7116245,
   2436087268/106743675, 3772787588/106743675, 2300333408/106743675,
   1674036956/106743675, 588220812/35581225, 588220812/35581225,
   922980372/35581225]

def ubcFirst : List Rat :=
  [162592/19519, 132260/19519, 177792/19519, 99648/19519, 106244/19519,
   182128/19519, 118144/19519, 70112/19519, 96496/19519, 100832/19519]

def ubcSecond : List Rat :=
  [43715522528/380991361, 34735948260/380991361, 49255855744/380991361,
   23289663040/380991361, 25129855364/380991361, 50969717072/380991361,
   29666397568/380991361, 14720037280/380991361, 21050827984/380991361,
   22764689312/380991361]

def lookup (states : List State) (weights : List Rat) (s : Option State) : Rat :=
  match s with
  | none => 0
  | some s => ((states.zip weights).find? (fun pair => pair.1 = s)).map Prod.snd |>.getD 0

def stepSum (v : Variant) (states : List State) (weights : List Rat) (s : State) : Rat :=
  ((faces.map fun face => lookup states weights (step v s face))).sum

def closedStates (v : Variant) (states : List State) : Bool :=
  states.all fun s => faces.all fun f =>
    match step v s f with
    | none => true
    | some t => states.contains t

def canAbsorb (v : Variant) : Nat → Option State → Bool
  | _, none => true
  | 0, some _ => false
  | n+1, some s => faces.any fun f => canAbsorb v n (step v s f)

def exactMoments (v : Variant) (states : List State)
    (first second : List Rat) : Bool :=
  states.all fun s =>
    decide (4 * lookup states first (some s) = 4 + stepSum v states first s) &&
    decide (4 * lookup states second (some s) =
      8 * lookup states first (some s) - 4 + stepSum v states second s)

def momentRatio (first second : Rat) : Rat :=
  first ^ 2 / (second - first ^ 2)

theorem exact_dagstuhl :
    closedStates .dagstuhl dagstuhlStates = true ∧
    (dagstuhlStates.all fun s => canAbsorb .dagstuhl 2 (some s)) = true ∧
    exactMoments .dagstuhl dagstuhlStates dagstuhlFirst dagstuhlSecond = true ∧
    momentRatio (dagstuhlFirst.headD 0) (dagstuhlSecond.headD 0) = 1374778084/1023145823 ∧
    momentRatio (dagstuhlFirst.headD 0) (dagstuhlSecond.headD 0) ≠ 2/3 := by decide +kernel

theorem exact_ubc :
    closedStates .ubc ubcStates = true ∧
    (ubcStates.all fun s => canAbsorb .ubc 2 (some s)) = true ∧
    exactMoments .ubc ubcStates ubcFirst ubcSecond = true ∧
    momentRatio (ubcFirst.headD 0) (ubcSecond.headD 0) = 826129952/539980127 ∧
    momentRatio (ubcFirst.headD 0) (ubcSecond.headD 0) ≠ 2/3 := by decide +kernel

end Dreidel
