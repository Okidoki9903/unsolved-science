import Mathlib

namespace MagicSquareOffsets

def Magic (a b c d e f g h i s : ℤ) : Prop :=
  a+b+c=s ∧ d+e+f=s ∧ g+h+i=s ∧ a+d+g=s ∧ b+e+h=s ∧ c+f+i=s ∧
  a+e+i=s ∧ c+e+g=s

theorem normal_form (a b c d e f g h i s : ℤ) :
    Magic a b c d e f g h i s ↔ ∃ x y : ℤ,
    a=e+x ∧ b=e-x-y ∧ c=e+y ∧ d=e-x+y ∧ f=e+x-y ∧
    g=e-y ∧ h=e+x+y ∧ i=e-x ∧ s=3*e := by
  constructor
  · rintro ⟨r₁,r₂,r₃,c₁,c₂,c₃,d₁,d₂⟩
    refine ⟨a-e,c-e,?_⟩
    repeat' constructor <;> omega
  · rintro ⟨x,y,ha,hb,hc,hd,hf,hg,hh,hi,hs⟩
    unfold Magic
    repeat' constructor <;> omega

end MagicSquareOffsets
