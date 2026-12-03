-- must be REJECTED: «/-» and «-/» are Lean identifiers, not block-comment delimiters
def «/-» : Unit := ()
opaque hiddenClaim : Prop
theorem bad_guillemet_desync (h : False) : hiddenClaim := False.elim h
def «-/» : Unit := ()
theorem anchor (n : Nat) : n + 0 = n := Nat.add_zero n
