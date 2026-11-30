# Directed geodesic diameter of a Cartesian power of a complete graph

Protasov’s Problem 7 asks for the directed geodesic diameter of \(K_n^m\), the Cartesian product of \(m\) copies of the complete graph on \(n\) vertices. This is the largest length guaranteed for a directed path that is a geodesic in the underlying undirected graph, over all orientations. For every \(n\ge1\) and \(m\ge1\), the answer is
\[
\boxed{\overrightarrow{\operatorname{diam}}(K_n^m)=\min\{m,n-1\}.}
\]
The same formula gives zero for the empty product, if included. [Protasov, *New chromatic numbers in open problems*, pp. 115 and 117](https://matstud.org.ua/texts/2016/45_2/115-117.pdf)

## Lower bound

Represent a vertex by a tuple in \(\{0,\ldots,n-1\}^m\). An edge changes exactly one coordinate. The undirected distance between two vertices is the number of differing coordinates, since every differing coordinate must change at least once and changing each directly attains that number.

Fix an arbitrary orientation and prescribe any sequence of \(d=\min(m,n-1)\) distinct coordinates. Start with the full vertex set \(S_0\) and let \(S_j\) be the set of vertices reachable from \(S_{j-1}\) by a directed edge changing the \(j\)th prescribed coordinate. For a given step the fibers are obtained by fixing every coordinate other than the coordinate being changed. Each fiber is a tournament on \(n\) vertices. At most one vertex of the previous reached set in each fiber can fail to be reached at this step: if two failed, the directed edge between them would reach one of them. The total number of lost vertices at a step is at most \(n^{m-1}\) when there is a step. Thus \(|S_d|\ge n^m-dn^{m-1}>0\) for \(d>0\). If \(d=0\), a single vertex suffices.

A vertex in \(S_d\) has a directed walk using the prescribed sequence. Each of its changed coordinates changes exactly once, so the endpoints differ in all \(d\) of those coordinates. The walk is a geodesic of length \(d\).

## Upper bound

All undirected geodesics have at most \(m\) edges. To get the other bound, give a vertex the color equal to its coordinate sum modulo \(n\), represented by an integer in \(\{0,\ldots,n-1\}\). Changing exactly one coordinate changes the color because distinct symbols are distinct modulo \(n\). Orient each edge toward the higher color. Colors increase strictly along every directed walk, so it has at most \(n-1\) edges. This orientation gives the desired upper bound.

Protasov’s related *Isometric versions of Ramsey theorem*, Eureka 65, Theorem 1, supplies products of suitably large complete graphs whose orientations always contain a geodesic of prescribed length. Its Problem 1 again asks for the invariant of the equal-factor Cartesian powers. The exact size dependence above uses only the tournament structure in every fiber. [Eureka 65, pp. 25–27](https://tomrocksmaths.com/wp-content/uploads/2019/07/eureka_65.pdf)

## Lean verification

`HammingDiameter.problem_seven` proves both directions for all \(m\) and positive \(n\). It defines orientations as exactly one direction of each edge and defines geodesicity by comparison with every undirected walk between the same endpoints. The proof checks the bound on the number of lost vertices by injecting the set of lost vertices times the alphabet into the whole vertex set. It proves the shortest-walk interpretation directly, including the matching upper bound from changing only the differing coordinates. `HammingDiameter.any_axes` verifies the stronger lower-bound statement for every prescribed sequence of length less than \(n\), and `HammingDiameter.geodesic_of_distinct` proves geodesicity when the axes are distinct.
