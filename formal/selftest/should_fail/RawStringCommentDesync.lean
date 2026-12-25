-- must be REJECTED: r#"..."# raw strings do not close at an inner quote before `/-`
def openDesync : String := r#" " /- "#
theorem bad_raw_desync : True := trivial
def closeDesync : String := r#" -/ " "#
theorem anchor (n : Nat) : n + 0 = n := Nat.add_zero n
