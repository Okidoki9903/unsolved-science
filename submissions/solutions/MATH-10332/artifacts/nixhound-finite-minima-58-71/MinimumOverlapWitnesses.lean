import Std

/- A bit at index i records which part contains i+1. At a positive lag d,
   zipping w with its suffix counts both orientations of the signed difference.
   Larger lags have zero overlap because there are no pairs of positions. -/
namespace MinimumOverlapWitnesses
set_option maxRecDepth 8192

def parts (s : String) : List Bool :=
  s.toList.map (fun c => c == '1')

def peakAt (w : List Bool) (d : Nat) : Nat :=
  let pairs := w.zip (w.drop d)
  let forward := pairs.countP (fun p => p.1 && !p.2)
  let reverse := pairs.countP (fun p => !p.1 && p.2)
  max forward reverse

def peak (w : List Bool) : Nat :=
  ((List.range w.length).map (peakAt w)).foldl max 0

def attains (w : List Bool) (half overlap : Nat) : Prop :=
  w.length = 2 * half ∧ w.count true = half ∧ peak w = overlap

instance (w : List Bool) (half overlap : Nat) : Decidable (attains w half overlap) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def witness58 := parts "00000000000000101101010000111010111001111110110011101111111111111111011010110011101011011101010000110100000000000000"
def witness71 := parts "0000000000001000100011001001010100110111010110001111011111000111111111111111010111111101111111000110110111001000111001010010001010000000000000"

theorem overlap58_upper : attains witness58 58 23 := by decide
theorem overlap71_upper : attains witness71 71 28 := by decide

end MinimumOverlapWitnesses
