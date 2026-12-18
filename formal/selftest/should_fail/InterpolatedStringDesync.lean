-- must be REJECTED: `dbg_trace` interpolates `{...}` terms, so `{"/-"}` is a string inside code, not a block comment
def openInterpDesync : Unit := dbg_trace "{"/-"}"; ()
theorem bad_interp_desync : True := trivial
def closeInterpDesync : Unit := dbg_trace "{"-/"}"; ()
theorem anchor (n : Nat) : n + 0 = n := Nat.add_zero n
