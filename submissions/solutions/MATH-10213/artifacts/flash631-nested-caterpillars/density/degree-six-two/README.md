# Degree-six cut paths at orders two modulo four

Every triangular cactus with maximum degree at most six whose cut vertices induce a path has a hooked Rosa labeling when its number of triangles is $n=4m+2$. The vertex labels lie in $[0,3n+1]$ and avoid $3n$. The edge lengths are $1,\ldots,3n-1,3n+1$. This result concerns paths of cut vertices.

The proof uses three ranges. The [small census](native.py) covers $m=0,\ldots,10$. The [finite bridge](CORE.md) covers $m=11,\ldots,21$ by eight exact integer queries and three exact residual censuses. For all $m\ge22$, the [front tests](FRONT.md) and [adaptive O'Keefe construction](TRANSPORT.md) give a labeling after relocating at most one triangle. This uses the known Hilton and O'Keefe pairings and the earlier relocation idea from the parent artifact. [Source pairing tables](../DENSITY-ONE-TWO.md) · [Original Hilton rule](../HILTON-WORDS.md) · [O'Keefe rule](../OKEEFE-TWO.md) · [Earlier relocation](../RELOCATED-TWO.md)

## Encoding and finite census

Each run of equal endpoint moves represents a cut vertex. A run of length $r$ makes its cut degree $2(r+1)$, so degree at most six is equivalent to having no three successive equal moves. The shape is determined by the ordered lengths up to reversal. At length $n-1$ the number of compositions with parts 1 and 2 is $F_n$, with $F_0=0,F_1=1$. A reversal-fixed composition has central part 1 because $n-1$ is odd, so there are $F_{n/2}$ such compositions. The census therefore tests $(F_n+F_{n/2})/2$ unlabelled shapes. Every reported match uses a table with the complete required edge inventory and distinct allowed private labels. [Shared native matcher](../degree-six/Small.cs) · [Finite pairing inventory](pairings.py)

## Replay

Run these commands from this directory. The proof replay uses Python 3.12 and Z3 4.13.3, available from the Python package z3-solver 4.13.3.0. The two native modes use the standard library and either .NET Framework's 64-bit C# compiler on Windows or Mono's mcs and mono commands on Linux. The scripts report to standard output. Native compilation and its small input files live only in a temporary directory.

~~~text
python -I -B -O check.py
python -I -B -O check.py --part small
python -I -B -O check.py --part native
python -I -B -O check.py --part hashes
~~~

The default command runs the eight finite integer proofs, all four unbounded obligations, the front inventories and the independent transport controls. The following commands select shorter native checks.

~~~text
python -I -B -O check.py --part small --orders 2 6 10 22 30
python -I -B -O check.py --part native --orders 17
~~~

The small mode uses graph orders. The native bridge mode uses the parameter $m$ and accepts 17, 19 or 20. Any unknown integer status, missing shape, incorrect count or changed frozen input is an error in the corresponding replay. [Verification record](verified.json)
