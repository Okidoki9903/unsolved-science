"""Constrain equally spaced triples of square positions in every integer arithmetic progression

In a progression a+dj, suppose j,j+h,j+2h all give squares. Their common difference dh must be divisible by 24. Indeed the square residues modulo 48 are 0,1,4,9,16,25,33,36. Inspecting these eight choices for the starting residue shows that three successive terms can all be square residues only for differences 0 or 24 modulo 48. The example 1,25,49 shows the factor 24 is sharp. Therefore the index gap is a multiple of 24/gcd(d,24), even when the progression is not primitive.

If gcd(d,24)=1, every block of 24 consecutive positions visits every residue modulo 24 exactly once. Only six residues are squares, namely 0,1,4,9,12,16, so such a block has at most six square entries. The checker exhausts both finite residue tests and verifies the index-gap implication against all nonnegative progressions with a≤100, 1≤d≤64 and 128 positions. The result supplies modular constraints for Rudin's question, without claiming its conjectured growth rate.

Lean verifies the complete square-residue and three-term gap tables modulo 48, and the general rule for reducing a square to its base residue.

Run with Python 3.10 or later.
"""

from math import gcd,isqrt
from itertools import combinations
res={x*x%48 for x in range(48)}
good={delta for delta in range(48) if any((s+delta)%48 in res and (s+2*delta)%48 in res for s in res)}
assert sorted(res)==[0,1,4,9,16,25,33,36] and good=={0,24}
assert {x*x%24 for x in range(24)}=={0,1,4,9,12,16}
for a in range(101):
    for d in range(1,65):
        pos={i for i in range(128) if isqrt(a+d*i)**2==a+d*i}
        for i,j in combinations(sorted(pos),2):
            if 2*j-i in pos:assert (j-i)%(24//gcd(d,24))==0
        if gcd(d,24)==1:
            assert all(sum(i in pos for i in range(j,j+24))<=6 for j in range(105))
print("Complete residue constraints and 6,464 progressions checked.")
