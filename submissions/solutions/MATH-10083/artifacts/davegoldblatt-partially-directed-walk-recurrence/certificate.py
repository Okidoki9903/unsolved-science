"""Count east–north–south self-avoiding walks exactly and obtain a square-lattice lower bound

Forbid west steps on the square lattice. A walk using E,N,S revisits a vertex precisely when it has an adjacent NS or SN: the horizontal coordinate never decreases, and within a column every vertical reversal immediately backtracks. Write T_n for valid length-n words and E_n for those ending east. Appending east gives E_n=T_(n−1). Appending a vertical step gives two options after east and one after either vertical step, so T_(n+1)=2T_n+E_n for n≥1. Hence T_0=1, T_1=3 and T_(n+1)=2T_n+T_(n−1). The generating function is (1+x)/(1−2x−x²), and this subclass grows with exponential rate 1+√2.

Every such walk is an ordinary self-avoiding walk, so this gives a direct lower bound for the square-lattice counts and their exponential growth rate. The checker separately tests vertex occupancy and the forbidden-subword rule on all ternary step words through length nine.

Lean checks the two-state step recurrence equals the stated second-order count at every length. The bijection with lattice walks is established above.

Run with Python 3.10 or later.
"""

from itertools import product
T=[1,3]
for n in range(2,10):T.append(2*T[-1]+T[-2])
step={'N':(0,1),'S':(0,-1),'E':(1,0)}
for n,target in enumerate(T):
    count=0
    for symbols in product('ENS',repeat=n):
        x=y=0;seen={(0,0)}
        for c in symbols:
            dx,dy=step[c];x+=dx;y+=dy;seen.add((x,y))
        valid=len(seen)==n+1
        assert valid==all((a,b) not in [('N','S'),('S','N')] for a,b in zip(symbols,symbols[1:]))
        count+=valid
    assert count==target
print("Partially directed counts:",T)
