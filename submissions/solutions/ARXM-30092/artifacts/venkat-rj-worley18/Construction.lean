import Std

namespace Worley18

-- Bit positions 0..3 form A, positions 4..7 form B. Position 4 is distinguished.
def subset (s t : Nat) : Bool := (s &&& t) == s

def size (s : Nat) : Nat :=
  ((List.range 8).filter (fun i => s.testBit i)).length

def member (s : Nat) : Bool :=
  match size s with
  | 2 => subset s 15
  | 3 => subset s 240 || (subset s 31 && s.testBit 4)
  | 4 => !(subset s 31 || subset s 240)
  | _ => false

def family : List Nat := (List.range 256).filter member

-- The union of every proper family member contained in s.
def covered (s : Nat) : Nat :=
  family.foldl (fun u t => if t != s && subset t s then u ||| t else u) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem certificate :
    family.length = 80 ∧ family.Nodup ∧
    family.all (fun s => 0 < s && s < 256 && covered s != s) = true := by
  decide

end Worley18
