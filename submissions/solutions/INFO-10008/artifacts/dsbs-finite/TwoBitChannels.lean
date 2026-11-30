import Std

/-! Direct check of the only two nonzero component lower bounds at block length two.
The total absolute error counts below have denominator 64. The zero-flip endpoint
has lower bound zero. The single-bit output label at the all-zero input is fixed
to zero by permuting message labels independently at the two sensors. -/
namespace TwoBitChannels

def bit (x j : Nat) : Nat := (x >>> j) % 2

def weightedError (middle : Bool) (f g : Nat) : Nat := Id.run do
  let mut total := 0
  for u in [0:2] do
    for v in [0:2] do
      for t in [0:4] do
        let mut n0 := 0
        let mut n1 := 0
        for x in [0:4] do
          for y in [0:4] do
            if bit (2*f) x == u && bit (2*g) y == v then
              let same := (if bit x 0 == bit y 0 then 1 else 0) +
                          (if bit x 1 == bit y 1 then 1 else 0)
              let w := if middle then same else 1
              let truth := if t < 2 then bit x t else bit y (t-2)
              if truth == 0 then n0 := n0+w else n1 := n1+w
        total := total + min n0 n1
  return total

def passes (f g : Nat) : Bool :=
  decide (8 ≤ weightedError true f g) && decide (16 ≤ weightedError false f g)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem checked : ((List.range 8).all fun f => (List.range 8).all (passes f)) = true := by
  decide +kernel

theorem allNormalized (f g : Nat) (hf : f < 8) (hg : g < 8) :
    8 ≤ weightedError true f g ∧ 16 ≤ weightedError false f g := by
  have outer := (List.all_eq_true.mp checked) f (List.mem_range.mpr hf)
  have inner := (List.all_eq_true.mp outer) g (List.mem_range.mpr hg)
  simpa [passes] using inner

end TwoBitChannels
