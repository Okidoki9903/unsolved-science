# Identity and repeated relative labels in the exceptional matching

Keep the single exceptional perfect matching and the notation from
paired-corner.md. These exclusions apply to arbitrary B component size
and finite regular groups, even if the labels generate a nonabelian group.

Choose the orientations so the paired leading forms are x,y,x+y.
For any two prescribed orientations this is possible by choosing the
third orientation: the sum of the three leading forms is either zero
or the common form z, and swapping the third adds z. Reorienting the
jth pair inverts its relative translation. In either sector the
equations are
  z=(I+T_1)x=(I+T_2)y=(I+T_3)(x+y).
The underlying coefficient space is W in one sector and W' in the other.

* If exactly one T_i is the identity, set its form to x+y by renaming
  the other two forms x,y. Then z=0 and the solutions are precisely
  x fixed by T_1 and y fixed by T_2. Both translations have order at
  least two, so for a space on mN block/sheet coordinates its solution
  dimension is at most mN/2+mN/2=mN.
* If any two nonidentity relative labels agree up to inverse, prescribe
  the orientations of those two pairs so T_1=T_2=T, and choose the
  last orientation to make the leading forms sum to zero. Set u=x+y.
  The first two equations give u fixed by T. The projection of the
  solution onto u therefore has rank at most the dimension fixed by T.
  Its kernel (u=0) has z=0 and x=y fixed by T, also at most that
  dimension. This proves dependency dimension at most
  2 dim Fix(T) <= mN, without requiring T_3 to commute or agree.
* If at least two relative labels are the identity, set the leading
  form for the possibly nontrivial translation to x+y. A coefficient
  with x=y equal to a single sheet unit and z=0 is a weight-four
  A word, and satisfies both A rules in that sector. The same construction
  exists separately in the dual A sector. If k>0 then at least one of
  the B projection spans S_X,S_Z is proper: their codimensions are
  g0,g1, and k=DX+DZ would otherwise be zero. In that sector, place the
  weight-four A word on a single B color. Its normalizer property
  follows from the A restrictions (each opposite corner generator
  has its local A part in the orthogonal space). Project onto any
  nonzero A coordinate. A B-coordinate unit outside the proper span
  is obtained by choosing the color and translating the A word's
  sheet on the right, which commutes with the A left charts. For
  Z use the B-shifted chart, as in the singleton projection argument.
  The operator is not a stabilizer because its projection is outside
  S_X or S_Z. Thus any positive-k code has d <= 4.

In the first two cases DX<=m1N and DZ<=m0N, so the same
10% high-high ceiling holds at 15% rate and gives O(log n) ideal
distance. Along with paired-corner.md, the only surviving label
pattern in this architecture is the exceptional matching with
three nonidentity shifts pairwise distinct up to inversion, on
components outside the previous bounded screen.
