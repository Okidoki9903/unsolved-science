import Std

namespace CladeMomentCorrection

/-- True marks a label that is still missing immediately before a draw. -/
def consume {α : Type} [DecidableEq α] (missing : α → Bool) (draw : α) : α → Bool :=
  fun y => if y = draw then false else missing y

def mixed {α : Type} [DecidableEq α] (payoff : (α → Bool) → Int)
    (missing : α → Bool) : List α → Int
  | [] => payoff missing
  | x :: xs => mixed payoff (consume missing x) xs - mixed payoff missing xs

theorem consume_clear {α : Type} [DecidableEq α] {missing : α → Bool} {x : α}
    (h : missing x = false) : consume missing x = missing := by
  funext y
  by_cases hy : y = x
  · subst y
    simp [consume, h]
  · simp [consume, hy]

/-- Any extra draw that was already present annihilates the whole mixed difference. -/
theorem redundant_draw {α : Type} [DecidableEq α] (payoff : (α → Bool) → Int)
    {x : α} (draws : List α) (missing : α → Bool)
    (mem : x ∈ draws) (clear : missing x = false) : mixed payoff missing draws = 0 := by
  induction draws generalizing missing with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst y
      simp [mixed, consume_clear clear]
    · have still : consume missing y x = false := by
        by_cases hy : x = y <;> simp [consume, hy, clear]
      simp [mixed, ih (consume missing y) tail still, ih missing tail clear]

/-- The linear parts of the two child means cancel the linear part of the parent. -/
theorem split_increment {a b mu l r w : Rat} :
    (l + r - w) = (l - a*mu) + (r - b*mu) - (w - (a+b)*mu) := by
  grind

theorem split_increment_bound {x y z : Rat}
    (hx : -6 ≤ x ∧ x ≤ 6) (hy : -6 ≤ y ∧ y ≤ 6) (hz : -6 ≤ z ∧ z ≤ 6) :
    -18 ≤ x + y - z ∧ x + y - z ≤ 18 := by
  grind

def fitTail (previous raw : Rat) : Rat :=
  if raw < 0 then 0 else if raw ≤ previous then raw else previous

theorem fitTail_monotone {previous raw : Rat} (hp : 0 ≤ previous) :
    0 ≤ fitTail previous raw ∧ fitTail previous raw ≤ previous := by
  unfold fitTail
  split <;> (try split) <;> grind

/-- Taking the running minimum and clipping preserves a uniform tail enclosure. -/
theorem fitTail_error {truthBefore truth previous raw eps : Rat}
    (ht : 0 ≤ truth ∧ truth ≤ truthBefore) (he : 0 ≤ eps)
    (hprev : truthBefore - eps ≤ previous) (hr : truth - eps ≤ raw ∧ raw ≤ truth + eps) :
    truth - eps ≤ fitTail previous raw ∧ fitTail previous raw ≤ truth + eps := by
  unfold fitTail
  split <;> (try split) <;> grind

end CladeMomentCorrection
