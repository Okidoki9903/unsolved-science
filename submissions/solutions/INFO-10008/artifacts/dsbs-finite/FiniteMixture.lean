import Std

/-! Reduction of a channel family to finitely many component risks.
The value type can be any ordered scalar type with the two monotonicity
properties required below. The component inequalities are inputs. -/
namespace FiniteChannel

def weighted {J S : Type} [Zero S] [Add S] [Mul S]
    (w f : J → S) : List J → S
  | [] => 0
  | j :: tail => w j * f j + weighted w f tail

theorem weighted_mono {J S : Type} [Zero S] [Add S] [Mul S] [LE S]
    (w f g : J → S) (js : List J)
    (zero_le_zero : (0 : S) ≤ 0)
    (add_mono : ∀ {a b c d : S}, a ≤ b → c ≤ d → a+c ≤ b+d)
    (mul_mono : ∀ {a b c : S}, 0 ≤ a → b ≤ c → a*b ≤ a*c)
    (hw : ∀ j, 0 ≤ w j) (hfg : ∀ j, f j ≤ g j) :
    weighted w f js ≤ weighted w g js := by
  induction js with
  | nil => exact zero_le_zero
  | cons j tail ih =>
    exact add_mono (mul_mono (hw j) (hfg j)) ih

/-- A scheme attaining every component bound also minimizes their mixture. -/
theorem component_minimizer {J S Code : Type} [Zero S] [Add S] [Mul S] [LE S]
    (w target : J → S) (risk : Code → J → S) (js : List J) (winner : Code)
    (zero_le_zero : (0 : S) ≤ 0)
    (add_mono : ∀ {a b c d : S}, a ≤ b → c ≤ d → a+c ≤ b+d)
    (mul_mono : ∀ {a b c : S}, 0 ≤ a → b ≤ c → a*b ≤ a*c)
    (nonnegative : ∀ j, 0 ≤ w j)
    (lower : ∀ code j, target j ≤ risk code j)
    (achieves : ∀ j, risk winner j = target j) :
    weighted w (risk winner) js = weighted w target js ∧
      ∀ code, weighted w target js ≤ weighted w (risk code) js := by
  constructor
  · rw [funext achieves]
  · intro code
    exact weighted_mono w target (risk code) js zero_le_zero add_mono mul_mono nonnegative (lower code)

end FiniteChannel
