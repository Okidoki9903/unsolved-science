# All cut paths at orders \(4m+1\)

Every triangular cactus with \(4m+1\) triangles whose cut vertices induce a path has a graceful labeling derived from a Skolem pairing. The cut vertices can have arbitrary degrees. This result is for these orders and this graph family.

For \(m\ge1\), list the cut vertices along their induced path. The triangle containing each edge of this path has its third vertex private. A triangle with three cut vertices would give a cycle in the induced path. Every remaining triangle meets exactly one cut vertex, and these remaining triangles are bare at their respective joints. List the triangles from one end to the other, placing each joint's bare triangles between its incident path triangles. A joint in \(q\) triangles then gives a run of \(q-1\) endpoint moves. The sum of the run lengths is \(4m\). The [opposite-center proof](opposite/README.md) moves one or two late triangles to the final joint after the original four layouts fail. The [equal-center proof](equal/README.md) instead moves as many late triangles as needed to the central joint. Its finite check covers the full small-order inventory by paired half-word counts. Both use [the same reversed Bang pairing and literal checks](support.py). The notes give the original attribution for the pairing to Bang, via Skolem's 1957 paper.

~~~text
python -I -B -O opposite/check.py
python -I -B -O equal/verify_all.py
~~~

These replays need only Python's standard library. The equal-center command accepts the option --literal 5 to include a larger independent literal census. The two small-order inventories certify coverage. The larger literal tests exercise the constructions alongside their analytic proofs. See the [verification record](verified.json) for the exact scope and hashes.
