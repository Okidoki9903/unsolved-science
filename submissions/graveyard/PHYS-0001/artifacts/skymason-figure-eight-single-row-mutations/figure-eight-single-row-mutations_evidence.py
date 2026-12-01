# -*- coding: utf-8 -*-
# # All 310 commuting weight-six substitutions of the PHYS-0001 figure-eight seed
#
# Run this file with Python 3.10 or newer. The default run independently rebuilds all finite certificates, checks physical routing and checks two nonregular covers directly. Pass --full to rerun the earlier exact C++ tower searches as well (requires a C++17 compiler). With --extract NEW_DIRECTORY it writes each digest-checked source, physical fixture and proof to a new directory.
#
# The full proof current for this contribution follows. The previous binary-tower proof and all its original evidence members are retained as historical records after the new proof. The unrestricted-cover findings below supersede the earlier statements about remaining cases. PHYS-0001 remains open.
#
#
# # Every commuting weight-six single-row substitution of the figure-eight seed
#
# Of the 9,230 replacements of one measured weight-six row by a different weight-six row of the 12-qubit CSS presentation specified in `RECIPROCAL_CARRIERS.md`, exactly 310 commute. Every compatible finite cover of every one of those 310 has distance at most \(C N^{1/3}\log(2N)\). For 276 the stronger bound is \(C\log(2N)\), and their logical multiplicity and resistance to sparse local changes admit stronger statements below. Here \(N=12m\), and the cover may use arbitrary independent incidence matchings as long as the two lifted sectors commute.
#
# | Base parameters \((K,d_X,d_Z)\) | Positive graph surplus | Full complement after the graph test | Reciprocal carriers after the graph test |
# |---|---:|---:|---:|
# | \((2,3,3)\) | 116 | 8 | 26 |
# | \((2,2,3)\) | 40 | 0 | 0 |
# | \((2,3,2)\) | 40 | 0 | 0 |
# | \((3,2,3)\) | 40 | 0 | 0 |
# | \((3,3,2)\) | 40 | 0 | 0 |
# | **Total** | **276** | **8** | **26** |
#
# The categories assign a seed to its first successful test, starting with the graph. Among the 150 seeds with both distances three, 124 independently pass the full-complement test, including the 116 graph cases. The 26 reciprocal cases give the remaining unrestricted-cover extension. The enumeration treats measured row slots and qubit labels as fixed. The two unmodified sector matrices also obey the reciprocal-carrier theorem.
#
# ## Graph witness and rank margin
#
# In the chosen syndrome sector, take a set \(L\) of data types, each meeting either one or two check types in that sector. Let \(t\) count the distinct syndrome row types touched by \(L\), and put \(g=|L|-t\). Every chosen witness has \(g>0\). In the opposite sector, the complementary columns outside \(L\) have a certified physical rank of at least \((5-g+1/p)m\), with \(p\in\{1,3,5\}\). The verifier checks a \((6-g)\)-row minor with one or \(p\) matchings. In the odd nonunit case a specified subminor of size \(5-g\) has exactly one matching. As in the reciprocal-carrier proof, its invertible core leaves a Schur complement that is the binary sum of \(p\) permutation matrices. Each of its columns is nonzero and each row has weight at most \(p\), implying rank at least \(m/p\). A unit minor has full lifted rank. Among the 276 selected witnesses the denominators 1, 3 and 5 occur 64, 98 and 114 times. Thus the subspace of opposite-sector stabilizers supported in \(L\) has dimension at most \((g-1/p)m\).
#
# Use checks in the \(t\) touched fibers as graph vertices, together with one virtual vertex. Every lifted data site in \(L\) is an edge between its two incident checks, or from its only incident check to the virtual vertex. The resulting graph has \(|L|m\) edges and \(tm+1\) vertices, including the virtual vertex even if isolated. A cycle has even syndrome on each physical row and hence is a pure zero-syndrome word. The additional evenness at the virtual vertex is allowed. The edge count exceeds the vertex count by \(gm-1\).
#
# Let \(U\) be an arbitrary set of at most \(m/40\) forbidden physical sites. Remove its edges from this graph. While the edge count exceeds the vertex count by at least \(m/40\), the average degree exceeds two by a constant independent of \(m\), since the number of vertices is at most \(5m+1\). Parallel edges already give a two-edge cycle. In a simple graph the irregular Moore bound supplies a cycle of length \(O(\log(2m))\). Select that cycle and delete just one of its edges. The recorded words are independent since each pivot edge is absent from every later word. Up to integer rounding this gives at least \(gm-m/20-O(1)\) independent physical words disjoint from \(U\). Quotienting by the stabilizers supported in \(L\) leaves at least \((1/p-1/20)m-O(1)\ge 3m/20-O(1)\) independent pure logical classes. Each has a physical representative of logarithmic weight. This uses Alon, Hoory and Linial, Theorem 1. [The Moore Bound for Irregular Graphs](https://doi.org/10.1007/s003730200002)
#
# ## Consequence for bounded-weight replacements
#
# For these 276 presentations, consider new stabilizers generated on the same qubits by checks of weight at most six. If the rank of the new directions modulo the old stabilizer space is at most \(m/240\), a basis of their measured representatives touches at most \(m/40\) physical sites. Apply the graph result with those forbidden sites. Its independent old logicals all commute with the new stabilizers, and the dimension of the part that can become a new stabilizer is at most \(m/240\), by the quotient injection in `BOUNDED_WEIGHT_REPAIRS.md`. A logarithmic-weight logical therefore survives for all sufficiently large \(m\). To attain superlogarithmic distance the replacement needs \(\Omega(m)\) independent new directions. The 34 other cases obey the general bound of \(\Omega(m^{3/4}/\sqrt{\log(2m)})\) independent bounded-weight new directions for square-root distance.
#
# Run `python3 verify_all_substitutions.py --full` to regenerate the 310 certificates in `all_substitution_certificates.json`. It requires Python 3.10 or newer and its companion `verify_reciprocal.py`. The exact finite census and the dimension and routing arguments concern these presentations and their compatible covers. The general PHYS-0001 construction and circuit-noise threshold remain open.
#
# # A distance ceiling for every compatible cover of 150 figure-eight presentations
#
# Let the five original X row masks be (237, 1859, 2886, 3480, 3760) and the five original Z masks be (63, 1859, 2886, 3480, 3760). Bit zero is qubit zero. Replace one measured row by a different row of weight six, keeping every other row and all 12 data labels fixed. Out of the 9,230 labeled substitutions, 310 commute and exactly 150 have base parameters [[12,2,3]]. All 150 and the unchanged seed satisfy the following theorem.
#
# **Theorem.** Replace each incidence in both check matrices by an arbitrary perfect matching of its two fibers of size \(m\). Assume the resulting binary CSS checks commute. For all sufficiently large \(m\), one of the two pure Pauli sectors contains at least \(c m^{2/3}\) linearly independent logical classes, each represented by an operator of weight at most \(C m^{1/3}\log(2m)\), for absolute positive constants \(c,C\). In particular the minimum distance is \(O(N^{1/3}\log(2N))\) for \(N=12m\). Connectedness, regularity of the cover and independence of the lifted rows are unnecessary. The obstructed sector can depend on the actual cover. The scope is the original seed and these specified 150 mutations.
#
# ## Local incidence conditions
#
# A carrier in a parity sector consists of three distinct measured row types \(u,v,w\) and four data types. Their entire incidences in that sector are the three pairs \(uv,uw,vw\) and the triple \(uvw\), respectively. Write \(T\) for the three pair types and \(Q\) for all four. When a collection of base types occurs in a statement about a cover, use all their lifted sites. A zero-syndrome word for X parity represents a pure Z operator, and the sector-reversed convention is identical.
#
# The finite verifier finds the following certificates. The full output records every selected qubit type and minor. A matching count always means the ordinary nonnegative integer count in the specified base square submatrix.
#
# | Number of labeled mutations | Finite witness |
# |---:|---|
# | 124 | Some carrier has a square five-row minor on the opposite matrix outside \(Q\) with one perfect matching. |
# | 26 | There are carriers \(a,b\) in opposite parity sectors with both conditions of the next paragraph in both directions. |
#
# First, \(T_b\) avoids \(Q_a\), and the two rows in sector \(a\) outside its carrier triple have a two-column minor with one matching outside \(Q_a\cup T_b\). Second, the five rows in the opposite matrix have a five-column minor outside \(Q_a\) with exactly three matchings, containing a specified four-by-four subminor with one matching. Interchanging \(a,b\) gives the other two certificates. The unchanged seed also satisfies these reciprocal conditions.
#
# For example, in the mutation replacing X0 by 63, the matrices downstairs coincide. Choose X-parity triangle types \((0,2,6)\) with high type 1, and Z-parity triangle types \((3,5,7)\) with high type 4. The remaining two X rows can use columns \((4,8)\), and the remaining two Z rows can use \((1,10)\). The five-column opposite minors are \((3,4,5,8,10)\), bordered at row 0/column 3, and \((0,1,2,8,9)\), bordered at row 0/column 0, respectively. The argument below still works when a lifted complement loses full rank.
#
# ## The rank of regional stabilizers
#
# Place the matching of a base minor with a single matching on its diagonal. The off-diagonal incidence graph of matched pairs is acyclic. A topological ordering therefore puts the remaining nonzero blocks strictly on one side of the diagonal. The lifted square minor is invertible. Every diagonal block is a permutation matrix. Thus in the 124 full-complement cases there is no nonzero opposite-sector stabilizer supported in \(Q\).
#
# For each of the 26 other cases use its bordered minor. Its four-by-four lifted core is invertible. Eliminate the four core variables to obtain a single block \(R\) of size \(m\). This block is a binary sum of exactly three permutation matrices, allowing coincidences. To see the term count without a determinant of noncommuting blocks, first normalize the core diagonal to identities, so its strictly triangular off-diagonal part \(L\) has \(L^4=0\). The inverse core is \(I+L+L^2+L^3\). Terms of the Schur complement are in bijection with directed paths from the border through distinct matched pairs back to the border, including the direct border edge when present. Adding a path to the core matching gives a perfect matching of the full five-by-five minor. Conversely each full matching differs from the core only along such a path. An extra alternating cycle would contradict uniqueness of the core matching. Every term along a path is a product of invertible permutation transports, hence a permutation matrix.
#
# Each column of \(R\) is nonzero by odd parity and each row has weight at most three. A row-space basis must cover all \(m\) positions, so \(\operatorname{rank}R\ge \lceil m/3\rceil\). The rank of the five-row lift on the puncture is at least \(4m+\lceil m/3\rceil\). Consequently the vector space of opposite-sector stabilizers supported in \(Q\) has dimension at most \(\lfloor 2m/3\rfloor\). Dependence of measured rows could only decrease the dimension of this image.
#
# ## Comparing two cycle counts
#
# In each carrier the two pair types \(uv,uw\) form a forest of \(m\) stars with centers the \(u\) sheets. Contract the forest. The \(vw\) columns form a permutation graph on the centers. A length-\(j\) cycle lifts to a nonzero word of weight \(3j\) on \(T\). Different cycles have disjoint supports and give independent zero-syndrome words. Let \(c_a\) be the number of cycles for carrier \(a\). Let \(W_a\) be the binary matrix of its \(m\) high columns after collapsing all centers in each cycle to a single row. Each column starts with three occurrences, with repeated occurrences canceled mod two.
#
# The left nullity on the \(3m\) rows of the carrier parity matrix restricted to \(Q_a\) is exactly \(c_a-\operatorname{rank}W_a\). Indeed the forest columns have rank \(2m\). After contracting these, the permutation graph has rank \(m-c_a\). Its quotient keeps one parity bit for each cycle, leaving rank \(\operatorname{rank}W_a\) from the high type.
#
# Take a cutoff \(r\ge1\), let \(h=\lceil m/r\rceil\), and call cycles of length at most \(r\) short. In the reciprocal case use as \(a\) the entire carrier with fewer cycles, so \(c_a\le c_b\). Write \(c_{b,s}\) for the number of short cycles of \(b\), and let \(t_b\) be the dimension of their span modulo the stabilizers in their Pauli sector. Their span contains \(c_{b,s}-t_b\) independent stabilizers supported in \(T_b\).
#
# Every stabilizer supported on \(T_b\) comes from the row coefficients in sector \(a\). Its three carrier-row fibers must give zero on \(Q_a\), since \(Q_a\) avoids \(T_b\) and the other two row types do not meet \(Q_a\). Once those three coefficient arrays are fixed, the two remaining arrays are uniquely determined by the two-column minor outside \(Q_a\cup T_b\). The dimension of this coefficient space, and hence of its image, is at most \(c_a-\operatorname{rank}W_a\). Therefore
# \[
#  \operatorname{rank}W_a
#  \le c_a-c_{b,s}+t_b
#  \le (c_b-c_{b,s})+t_b
#  \le h+t_b .
# \]
# Only the chosen ordering of the two counts was used. The two cycle lengths and even the numbers of cycles can differ.
#
# If \(t_b\ge h\), some \(h\) individual short cycles have independent logical classes and disjoint physical representatives of weight at most \(3r\). Otherwise \(\operatorname{rank}W_a\le2h\). For the 124 full-complement cases use their single certified carrier. If it has at least \(h\) short cycles, any \(h\) of them are independent modulo stabilizers by the full complement. Otherwise it has fewer than \(h\) short cycles.
#
# ## Compressing the high columns
#
# Keep every short cycle of the selected carrier as one bin. Split each long cycle into consecutive bins with at most \(r\) centers. There are at most \(m/r+\#\{\text{long cycles}\}\le2h\) long bins. In the reciprocal case keep a basis selected from the actual short-bin rows, and all long-bin rows. The short-bin matrix is a row submatrix of \(W_a\), so the basis size is at most \(2h\). In the full-complement case keep all its fewer than \(h\) short rows. In either case there are at most \(4h\) retained rows. Dropping dependent rows preserves the kernel of the binned syndrome matrix. Since the retained rows are individual original rows, each column has weight at most three.
#
# Append three fresh dummy vertices and pad each column to a triple using the first available dummy vertices. An even set of padded triples has zero syndrome on every retained row and hence every bin. Repeated triples give a two-column dependence. Otherwise the resulting hypergraph is simple.
#
# Use Bandeira, Kunisky, Nizić-Nikolac, Pesenti and Wang, Theorem 1.2 in version 2 of *The Hypergraph Moore Bound*, with uniformity three and parameter \(\rho=1\). On \(b\) vertices, \(C_0 b^{3/2}\) distinct triples suffice for a nonempty even set of at most \(C_1\log(2b)\) edges. Choose \(r=\lceil A m^{1/3}\rceil\) for a sufficiently large fixed \(A\). Since \(b\le4h+3\), the density threshold is at most \(m/6\) for all sufficiently large \(m\). [Version 2, theorem on page 1 and odd-uniform proof in section 3](https://arxiv.org/abs/2607.14068v2) · [Authors’ full text, PDF mirror](https://pdfs.assets.alphaxiv.org/2607.14068v2.pdf)
#
# For each such even set of \(t\) high sites, even parity holds inside each original bin. Pair odd centers inside each bin and join each pair by a path within the bin along the triangle permutation cycle. This adds at most \(3rt\) closing-edge sites. Now undo the star contractions by adding forest edges to clear the two leaf syndromes of each affected high or closing-edge site. At most \(2(t+3rt)\) forest sites suffice. The physical word has zero syndrome, its high sites are precisely the original \(t\), and its weight is at most \(3(1+3r)t\).
#
# Find one even set among the remaining high columns and delete a single pivot column in that set. Continue while more than \(\lfloor m/6\rfloor\) remain. Every recorded physical word contains its pivot, which is absent from all later words. The resulting at least \(m-\lfloor m/6\rfloor\) physical zero-syndrome words are independent. Their support is inside \(Q_a\), whose stabilizer dimension is at most \(\lfloor2m/3\rfloor\). Their logical images therefore have dimension at least \(m/6\). A subset of the actual words gives independent logical representatives, each of weight \(O(r\log(2m))\). The other branch supplied \(h=\Omega(m^{2/3})\) independent short-cycle representatives. This proves the theorem. The published Hsieh, Kothari and Mohanty theorem gives the independent fallback \(D=O(m^{1/3}[\log(2m)]^{5/3})\) with \(\Omega(m^{2/3}/[\log(2m)]^{2/3})\) such logical directions by setting \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\). [Theorems 1.2 and 3.1](https://arxiv.org/pdf/2207.10850)
#
# ## Reproducing the finite part
#
# Run `python3 verify_reciprocal.py --full` with Python 3.10 or newer. It rebuilds all substitutions, checks commutation, both base distances and ranks directly, and searches for the minors from the stated row masks. Its full output is `reciprocal_certificates.json`. The asymptotic step is the argument above. The finite enumeration certifies the base incidence conditions, independently of any sampling of lift matchings.
#
# # How many bounded-weight check directions a square-root repair needs
#
# Consider any of the 150 presentations in `RECIPROCAL_CARRIERS.md` or the original figure-eight presentation, and any compatible cover on \(N=12m\) qubits. The following result also allows the replacement to use non-CSS Pauli checks. All stabilizer spaces are taken modulo phase.
#
# **Theorem.** Let \(S\) be the lifted stabilizer space and \(S'\) any replacement stabilizer space on the same physical qubits generated by rows of weight at most six. Put \(p=\dim(S'/(S'\cap S))\). For sufficiently small fixed \(\delta>0\), if \(p\le\delta m\), then the replacement has a nontrivial logical operator of weight at most
# \[
#   C\left(m^{1/3}+\frac{p^2}{m}\right)\log(2m).
# \]
# Consequently a replacement code with distance at least \(d_0\sqrt{m}\), for any fixed \(d_0>0\), requires \(p=\Omega_{d_0}(m^{3/4}/\sqrt{\log(2m)})\). The count measures independent new Pauli directions modulo the old stabilizer space. Removing any number of old generators is allowed. The constants can also accommodate any other fixed upper bound on replacement row weight.
#
# ## Logical operators avoiding forbidden qubits
#
# There are constants \(\varepsilon,C>0\) with the following property. Choose an integer \(s\) with \(\lceil m^{2/3}\rceil\le s\le\varepsilon m\), and any forbidden set \(U\) of at most \(s/4\) physical data sites. In some pure sector at least \(s\) independent original logical classes have representatives disjoint from \(U\), each of weight at most \(C(s^2/m)\log(2m)\).
#
# Use \(r=\lceil m/s\rceil\), so \(m/r\le s\). In the reciprocal case pick the carrier with smaller cycle count as in the main theorem. If the dual short cycles have logical rank at least \(2s\), select \(2s\) physically disjoint short-cycle generators with independent logical classes. Each forbidden site hits at most one of them, leaving more than \(s\) of weight at most \(3r\). Otherwise the reciprocal rank bound gives \(\operatorname{rank}W_a\le 3s\). In the full-complement case take the same short-cycle branch if there are at least \(2s\) short cycles and otherwise keep the fewer than \(2s\) short-bin rows.
#
# Use the uncontracted triangle incidence graph when routing. Every physical low site is an edge between two check vertices, and its components are cycles of length \(3j\) on checks, where \(j\) is the cycle length in the contracted graph. Keep each short cycle as one bin and split every long cycle into connected intervals with at most \(3r\) check vertices. At most \(2s\) long bins suffice. In the reciprocal case the short-bin matrix is a submatrix of \(W_a\), as aggregation over whole physical check cycles agrees with aggregation over contracted cycles. Thus the full set of bin parity rows on high sites has rank at most \(5s\) in both cases.
#
# Delete the low edges that belong to \(U\) from within their bins. Taking connected components in each bin increases the total number of parts by at most \(|U|\). The old parity row on each bin is the sum of the rows on its parts. It follows that the rank of the required row set increases by at most \(|U|\), even when the original rows already had dependencies. Delete all forbidden high columns. Select a row basis consisting of actual refined-bin rows. This gives at most \(5s+|U|\) constraints, each column having weight at most three. Every remaining connected fragment has diameter at most \(3r\) and all its internal edges are permitted.
#
# Pad the columns to triples on three extra dummy vertices and add isolated vertices up to exactly \(b_0=6s+3\). Choose
# \[
#  \rho=\max\{1,\lceil K b_0^3/m^2\rceil\},
#  \qquad K\ge(6c_3)^2 ,
# \]
# where \(c_3\) is the constant in Theorem 1.2 of Bandeira et al. Choose \(\varepsilon\) sufficiently small that \(\rho\le b_0\) for all sufficiently large \(m\). With \(k=3\), the theorem requires \(c_3 b_0^{3/2}/\sqrt{\rho}\le m/6\) distinct triples. A repeated triple gives a two-column dependency directly. Each application to the surviving columns finds an even set of \(O(\rho\log(2b_0))\) high sites. Pairing the odd high-site endpoints inside each fragment and connecting them by paths there gives a physical zero-syndrome word of weight \(O(r\rho\log(2m))\), wholly disjoint from \(U\). Since \(s\ge m^{2/3}\), \(r\rho=O(s^2/m)\). [Full parameterized theorem, version 2, page 1](https://arxiv.org/abs/2607.14068v2) · [Authors’ full text, PDF mirror](https://pdfs.assets.alphaxiv.org/2607.14068v2.pdf)
#
# Delete a distinct pivot high site after each even set is recorded. Starting with at least \(m-|U|\) available high sites, this produces at least \(m-|U|-\lfloor m/6\rfloor\) independent physical words. The unchanged regional bound from the main theorem shows that at most \(\lfloor 2m/3\rfloor\) dimensions are trivial in the old code. The dimension of their logical images is therefore at least \(m/6-|U|\), which exceeds \(s\) if \(\varepsilon\le1/100\). This proves the avoidance statement.
#
# ## Replacing the checks
#
# Select \(p\) of the actual generators of \(S'\) whose projections form a basis of \(S'/(S'\cap S)\). Their support union \(U\) has size at most \(6p\). Set \(s=\max\{\lceil m^{2/3}\rceil,24p\}\). For sufficiently large \(m\) and \(p\le\varepsilon m/24\) the avoidance statement applies. Every resulting old logical commutes with \(S'\cap S\), and its support avoids every one of the selected new generators. It therefore commutes with all of \(S'\).
#
# The span \(L\) of the selected physical logical representatives has \(L\cap S=0\), since their old logical classes are independent. The map \(L\cap S'\to S'/(S'\cap S)\) is injective. Hence at most \(p\) dimensions of \(L\) can become new stabilizers, while \(\dim L\ge s>p\). Some individual representative gives a new logical. Substituting \(s\) into its weight bound proves the theorem when \(p\le\varepsilon m/24\). For larger \(p\) the stated necessary lower bound follows directly from the size of \(p\). This argument treats adversarial generator replacements and uses no noise model.
#
#
# ## Physical checks
#
# Run `python3 verify_avoidance.py` with Python 3.10 or newer. The built-in commuting 36-qubit example has two independent regional stabilizers on each selected orientation, attaining the regional dimension cap. The program checks every forbidden set of zero, one or two physical sites, all three cycle cutoffs, and both parity orientations. The 4,002 resulting cases gave 7,302 routed physical kernel-basis words. Every recorded word avoided the forbidden sites and had zero physical syndrome. More than one case can yield the same physical word.
#
# Optional `--cover` arguments accept type-major physical matrices with X and Z row lists. The recorded 96- and 192-qubit cases each use 129 deterministically chosen forbidden sets. In the 96-qubit example the two reciprocal triangle spectra are a single cycle of length eight and two cycles of length four. The rank comparison holds on that cover despite the different spectra. Across the three covers, the verifier checked 6,840 choices of orientation, cutoff and forbidden set, and 17,389 physical kernel-basis words with multiplicity. The finite checks exercise routing and rank identities. The asymptotic bounds follow from the preceding proof.
#
# ## Earlier binary-tower report (historical)
# # Single-row changes to a 12-qubit CSS seed
# 
# Every labeled six-site replacement of one measured generator was tested. Of the 9,230 replacements, 310 commute with the other sector, and 150 retain both sector distances three. Every one of these 150 presentations has a cube-root upper bound (with a logarithmic factor) on the distance of every tower of commuting binary Tanner covers. For 124 of the 150 the same proof works with arbitrary sheet matchings. The remaining 26 have a binary-tower obstruction and no unrestricted-cover certificate in the three tests below.
# 
# One of those 26 produces a connected tower with exact parameters \([[12,2,3]], [[24,4,4]], [[48,8,5]], [[96,16,6]], [[192,32,7]]\). Each row has weight six. At each listed size the two sector distances coincide. Every connected immediate binary double of the selected 192-qubit endpoint still has a weight-seven logical X word.
# 
# ## The exact search
# 
# Identify each 12-bit mask with its support, least-significant bit at data site zero. The five initial X masks are 237, 1859, 2886, 3480, 3760. The five Z masks are 63, 1859, 2886, 3480, 3760. In turn, replace each of the ten masks by any of the \(\binom{12}{6}-1=923\) different six-site masks, keeping all other masks fixed. This includes the eight measured rows with supports shared between the two sectors and both distinct central rows. Distinct labeled replacements are counted separately. Distance is computed by checking binary zero-syndrome words outside the same-sector stabilizer span.
# 
# | Encoded qubits | X distance | Z distance | Commuting replacements |
# |---:|---:|---:|---:|
# | 2 | 2 | 3 | 40 |
# | 2 | 3 | 2 | 40 |
# | 2 | 3 | 3 | 150 |
# | 3 | 2 | 3 | 40 |
# | 3 | 3 | 2 | 40 |
# 
# Of the 150 distance-three replacements, 80 insert a row outside the old same-sector stabilizer span. The other 70 give a different measured presentation of the same 12-qubit stabilizer. The 120 that change a formerly shared row include 64 outside that span. Sixteen of these 64 also keep every X and Z data incidence between two and three, inclusive. The problem's six-site constraint concerns generator weight; the per-site incidence filter here is an additional reported statistic.
# 
# ## Why all 150 fail in binary towers
# 
# For each of the 150 mutated *12-site* matrices, the certificate in `mutation_records.json` names one parity sector, three of its check rows \(u,v,w\), and four distinct data types \(Q\). Their exact incidence sets in that parity sector, excluding every other row, are
# \[
#  \{u,v\},\quad \{u,w\},\quad \{v,w\},\quad \{u,v,w\}.
# \]
# On the eight complementary data types the five opposite-sector rows have binary row rank exactly five. These are properties of the named mutated ancestor. A second implementation independently finds two eligible carrier choices in 116 seeds, three in eight seeds, and four in 26 seeds.
# 
# **Rank inheritance.** Take any commuting binary Tanner double, independently of the twist. A punctured physical matrix \(H\) lifts on the preimage of exactly the same eight data types to
# \(\left(\begin{smallmatrix}A&B\\B&A\end{smallmatrix}\right)\) with \(A+B=H\). If coefficient rows \(a,b\) annihilate the lift, summing the two output blocks gives \((a+b)H=0\). Full row rank gives \(a=b\), and the first block then gives \(aH=0\), hence \(a=b=0\). Induction from the certified 12-site complement proves full punctured row rank at every level of an arbitrary tower of commuting doubles. In particular, the opposite-sector stabilizer supported entirely on the \(4m\) qubits above \(Q\) must be zero. This uses no cyclicity assumption about the composed \(m\)-sheet cover.
# 
# **Triangle and triple.** Write \(N=12m\). In the chosen parity sector, use the first two data types as forest edges of \(m\) stars, one centered at each copy of row \(u\). The third data type becomes a permutation on these centers. A length-\(j\) cycle gives a nonzero physical word on \(Q\) of weight \(3j\) with zero syndrome. The fourth data type gives \(m\) columns with three center endpoints each. If a cycle has length at most \(r\), a logical word of weight at most \(3r\) follows immediately from the full punctured rank.
# 
# Otherwise split every cycle into consecutive bins of at most \(r\) centers. There are at most \(2m/r\) bins. Project the \(m\) triple columns to their binary bin parities. Repeated endpoints may cancel. Pad each resulting column to weight three using the first \(3-\mathrm{weight}\) of three fixed fresh dummy coordinates. Identical padded triples supply a zero-sum pair. If they are all different, the even-cover theorem of Hsieh, Kothari and Mohanty, with uniformity three and auxiliary parameter six, gives a nonempty even set of \(O(\log(2b))\) columns whenever the number of columns exceeds \(C b^{3/2}\log(2b)\), where \(b\le 2m/r+3\). This consequence applies for sufficiently large \(b\); with bounded \(b\) the duplicate case eventually applies. [SODA paper, Theorems 1.2 and 3.1](https://arxiv.org/pdf/2207.10850)
# 
# Choose \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\) with a sufficiently large constant \(A\). The required density then holds for all sufficiently large \(m\). An even set of \(t\) padded columns has even endpoint parity inside every actual bin. Pair odd endpoints within each bin and use at most \(3rt\) triangle edges to correct them. Each selected triple or triangle edge lifts through its star using at most two more physical sites. The resulting zero-syndrome word has weight at most \(3(1+3r)t\), and contains its chosen fourth-type qubits. Its support lies on \(Q\), so it is nonzero and logical. Enlarging the constant for the finitely many small \(m\) gives
# \[
#  D=O\!\left(N^{1/3}[\log(2N)]^{5/3}\right)=o(\sqrt N).
# \]
# This theorem constrains the minimum of the X and Z distances. One certified orientation per seed suffices.
# 
# **Arbitrary sheet matchings for 124 seeds.** For at least one of their eligible regions, five complementary columns have a five-by-five opposite-check incidence minor with a unique perfect matching. Such a bipartite square minor can be ordered triangularly with that matching on its diagonal. An alternating directed cycle in the matching-contracted graph would yield a second perfect matching, so a topological order exists. After any Tanner lift the diagonal consists of permutation matrices, hence that puncture stays full row rank over any number of sheets. The triangle and triple proof then applies unchanged to every commuting cover of those 124 seeds. The independent verifier also checks unique matchability by peeling one available column from a row and removing the matched pair.
# 
# Two other sufficient unrestricted-cover screens were tested. Eight seeds meet the earlier matched-triangle hypotheses after searching all roles in either sector. A distinct 108 exhibit a positive dimension of graph-supported logicals in a set of parity-degree-one-or-two types. The test lower-bounds graph-kernel dimension from the counts of columns and touched checks, then upper-bounds opposite stabilizers using a uniquely matchable minor on the complementary sites. An odd bordered minor after a unit pivot block certifies an additional positive fraction of rank, since its residual matrix has nonzero columns and bounded row weight. All 116 are among the 124 unique-puncture cases. The 26 remaining labeled replacements coincide with the cases having only two or three incidences per data type in each sector. Eighteen insert a row outside the old span. The tests leave their unrestricted-cover asymptotic distance open.
# 
# ## Finite cases outside the unrestricted-cover certificates
# 
# Keep the original Z rows and replace X1 (old support 0,1,6,8,9,10). Both examples below insert a word outside the original X stabilizer and retain two or three incidences at every site in each sector.
# 
# | New X1 | Lengths tested | Exact distances in both sectors | Endpoint |
# |---|---|---|---|
# | 0, 1, 2, 3, 4, 5 | 12, 24, 48, 96, 192 | 3, 4, 5, 6, 7 | \([[192,32,7]]\) |
# | 0, 1, 2, 4, 8, 9 | 12, 24, 48, 96 | 3, 4, 5, 6 | \([[96,16,6]]\) |
# 
# The normalized binary twist coordinates for the first chain are 5841, 946, 6911, 132800 and for the second chain 3101, 244, 7, in the coordinate order defined by `covers.py`. Both endpoint matrices are supplied as sparse physical rows. The first seed has \(\sum_q\deg_X(q)\deg_Z(q)=74\). Its every connected \(m\)-sheet lift has \(60m-(12m+10m)+1=38m+1\) binary edge labels after setting a spanning tree to zero. At most \(37m\) extra binary commutation equations are needed, since each intersecting lifted X/Z row pair contains at least two of the \(74m\) shared-site incidences. Thus each such presentation admits at least \(m+1\) independent normalized binary twists, and nonzero twists give connected doubles. This abundance coexists with the distance ceiling.
# 
# At the first endpoint the two sectors contain 48 and 32 minimum supports respectively. For 32 of the 48 weight-seven X words, the supplied program finds a pairing of active sites inside each incident opposite row whose induced closed-path twist sums vanish on the entire 34-dimensional legal binary twist space. Either sheet assignment along a connected pairing component then gives one copy of every parent site and zero syndrome. Its projection is the original nontrivial parent logical, while any lifted stabilizer projects into the parent stabilizer span. Consequently every one of the \(2^{34}-1\) nonzero normalized twists admits a physical X word of weight seven. At the second endpoint, four Z words of weight six have the corresponding property for its five-dimensional twist space. These are upper bounds on the immediate doubles of the indicated endpoints.
# 
# ## Replay
# 
# Run `python3 verify_mutations.py` with Python 3.10 or later and a C++17 compiler. It repeats the labeled search, reconstructs both connected physical towers, checks commutation and rank, and verifies the stored witnesses and direct distance cutoffs. The primary search prunes a prospective minimum word when it would meet a six-site same-sector stabilizer at four sites. A second search omits that pruning and independently enumerates physical supports by branching on an unsatisfied parity check. Both scan every physical root with no assumed sheet symmetry. Only a minimum logical is sought, so reaching a proper zero-syndrome subword before completion cannot discard a minimum representative. The immediate-doubling test works symbolically in the full legal twist space.
# 
# Run `python3 independent_mutation_audit.py` for the separately implemented seed and puncture census. It requires only the Python standard library. Its expected output is `independent_mutation_results.json`. The primary record is `mutation_results.json`; its per-replacement certificates are in `mutation_records.json`. Neither a threshold estimate nor a benchmark decoder is part of this distance study.
# 
# 
# # Independent audit of the 150 labeled mutations
# 
# Every iterated commuting binary Tanner cover of each of the 150 labeled \([[12,2,3]]\) mutations has
# \[
# D=O\bigl(N^{1/3}[\log(2N)]^{5/3}\bigr).
# \]
# A finite check of the original 12-site presentations supplies a four-site certificate for every mutation. The argument for its binary descendants is algebraic and applies at every height. The choice of which of the two sector distances is bounded may depend on the mutation.
# 
# **Rank under repeated binary lifts.** Write the five opposite-sector rows restricted to the eight data types outside \(Q\) as \(H\). Each certificate satisfies \(\operatorname{rank}H=5\). For any binary Tanner lift, the corresponding restriction to all preimages of those eight types is \(\left(\begin{smallmatrix}A&B\\B&A\end{smallmatrix}\right)\), with \(A+B=H\). A left-kernel element \((u,v)\) satisfies \((u+v)H=0\). Full row rank gives \(u=v\), then \(uH=0\), so both entries vanish. The matrices need not be square. The very same argument applies at each subsequent step to the complete lifted complement, including disconnected lifts and different matchings at each step. Thus the entire lifted complement has no nonzero relation among its opposite check rows. In particular it has no nonzero opposite-sector stabilizer supported inside \(Q\).
# 
# **Unconditional carrier bound once the complement has full row rank.** Three types in \(Q\) have the exact degree-two syndrome pattern of a triangle. The fourth meets the same three check types once apiece. The lifted triangle forms disjoint cycles indexed by permutation cycle lengths \(j\). Each cycle gives a nonzero centralizer of weight \(3j\), already a logical by the support argument. If a cycle has \(j\le r\), this suffices. Otherwise split all cycles into consecutive bins of at most \(r\) centers. There are at most \(m/r+c\le2m/r\) bins, where \(m=N/12\) and \(c\) counts cycles. The \(m\) remaining type columns have at most three active bins each. Equal columns give a pair with zero bin syndrome. Otherwise pad each column to a triple on three fresh dummy rows. A nonempty even cover in the padded simple hypergraph has zero syndrome in the original bins.
# 
# With uniformity three and its own parameter fixed to six, the published hypergraph bound needs \(O(b^{3/2}\log(2b))\) distinct triples for a nonempty even cover of size \(O(\log(2b))\) on \(b\) vertices. Here \(b\le 2m/r+3\). Choosing \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\) makes the density requirement less than \(m\) for sufficiently large fixed \(A\). For bounded \(b\) use repeated triples. Pairing the odd endpoints inside each original bin and undoing the star contractions gives a physical word of weight \(O(r\log(2m))\). Its support on the fourth type is the chosen nonempty column set, so the physical word cannot vanish or be a stabilizer. This proof has no requirement that the two sectors' cycle lengths match. [Hsieh, Kothari and Mohanty, Theorem 3.1, page 11](https://arxiv.org/pdf/2207.10850#page=11)
# 
# **Separate extension to arbitrary commuting covers.** In 124 of the 150 presentations, a carrier admits a five-by-five complement minor with a unique perfect matching. One can order that minor by repeatedly peeling a row of degree one and its column. Its lifted permutation block then determines the corresponding unknown for every sheet count. Thus the complement has full row rank in every sheet cover for these 124 seeds, 62 in each mutated sector. For the 26 others the binary-rank proof applies. The count of 26 does not establish existence of a square-root-distance family or a loss of rank in any particular odd-sheet cover.
# 
# | Labeled six-site substitutions that commute with the other sector | Count |
# |---|---:|
# | \(K=2,d_X=d_Z=3\) | 150 |
# | \(K=2,(d_X,d_Z)=(2,3)\) | 40 |
# | \(K=2,(d_X,d_Z)=(3,2)\) | 40 |
# | \(K=3,(d_X,d_Z)=(2,3)\) | 40 |
# | \(K=3,(d_X,d_Z)=(3,2)\) | 40 |
# 
# **Replay.** Run `python independent_mutation_audit.py` in this directory with Python 3.10 or newer. It reads only its hard-coded original row masks, considers all ten positions and all different weight-six masks, and computes the two distances directly from syndrome tests and the stabilizer spans. The 150 qualifying seeds have two, three or four full-rank carriers in counts 116, 8 and 26. These counts treat row positions and qubit labels as fixed. The output is recorded in `independent_mutation_results.json`.

# This public evidence file contains the proof, the complete replay and the input data.
# Read it directly. Run it with Python 3.10 or newer to verify the indicated certificates.
# Use --full for the additional enumerations. All generated work is temporary.
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

RUNS = [['independent_mutation_audit.py']] + [['replay_extended.py'], ['odd_examples.py']]
FULL_RUNS = [['verify_mutations.py']]
INDEX = {'MUTATION_PROOF_AUDIT.md': ('utf8', 'dcd4e3558a995531ddbcc8eaf2811784d144b49fc0a0ab8654e5e3fdaa009e68', 4422), 'SINGLE_ROW_MUTATIONS.md': ('utf8', '55f05d20982e49a01b4ba7829a4d4097fa0f3d6af372ada54f51b4961c689a80', 10856), 'chain_1_63.json': ('utf8', '410756e5b1435894905b8a328eb5f360bfa11d0745d5392edcec27e95fb5ae55', 1586), 'chain_1_791.json': ('utf8', 'b041b35c8c24199ce6b330ba4726e6d68811c28b980e4624a1b23df33681fd21', 1208), 'covers.py': ('utf8', '9ab7a802ca821b734962f22fb801a74718fa0f44f1b510aba175b279712f966f', 6979), 'distance.cpp': ('utf8', 'b5b3e06f8b8ca1a1c33cede66660c9f9481b3647fb80a89e3b4c911f87d6a821', 5077), 'independent_distance.cpp': ('utf8', '4193a16767c2ecf5e1162412cb91b2b73bc1988fe105ac0b775cb5ec3b76248c', 4980), 'independent_mutation_audit.py': ('utf8', '71596c2ed02a4a40dd65a242672a6bb5805ca62bbd03875cbae51ef69d044999', 3489), 'independent_mutation_results.json': ('utf8', '35c465b67a201d3854b220af7b4d1022e799f56933b4357a480c8e3eaf899d3b', 313), 'mutation_records.json': ('utf8', 'dab76616f45b6d463bec69b964065e72a2d0c2faba9a176285a284b9a90ef45d', 124864), 'mutation_results.json': ('utf8', '2027b48239c6320ca96404948b827deaba955caa4132f24fa2a60c68489ce88e', 5414), 'physical_192_mask_63.json': ('utf8', 'a13e71245278f9868f897d6ab03d897b119c7e0c0d278e751a335fd4c0d0b7ee', 3762), 'physical_96_mask_791.json': ('utf8', '95f860ff64ce06c2056de9592206272e0ed4751528a623ad5871e302f9597778', 1684), 'raw.py': ('utf8', 'aa4d2348be05a6166425b031b3b7ffb3afab8bdafa1fc4871ac79d6db8ae0863', 7598), 'verify_mutations.py': ('utf8', '5cc1587c2025d15fdb9af9f037698a38e81793f26ddaea3572ae1c0f990fce83', 6314)}

INDEX.update({'ALL_SINGLE_ROW_SUBSTITUTIONS.md': ('utf8', 'c92e694a011cd4e7eed6f8f7cbf144320ccf8313b8c842f1abdeb679194bf45e', 5316), 'RECIPROCAL_CARRIERS.md': ('utf8', 'd60274941d81239f556436d81905a0894ee04b842d7877aeb9fe8ff3cc16c443', 11402), 'BOUNDED_WEIGHT_REPAIRS.md': ('utf8', '03a93bcf6118a61512882e08ec4e716b197bbd7aff48615ef6d2b7de4ed518b7', 7233), 'verify_all_substitutions.py': ('utf8', '64d766c72e0533552fa0deb07b037e1740d054d63d71e2a2839ea4a37a9876f1', 5268), 'verify_reciprocal.py': ('utf8', '67acb99679db8cd6beecd1341c9e27aa05b8f42966a08cba2f0d2ca4d5a47b90', 6695), 'verify_avoidance.py': ('utf8', 'ba9cd6ccfa51a4c486c6d4aedbf5c13e54e836bbedb25f65d8e78d7566ec2dd6', 10003), 'replay_extended.py': ('utf8', 'ca8673febdd5a040b6429f36d6d74f8f0156f2f162a89004f517c4e6ed9179f6', 1356), 'all_substitution_certificates.json': ('b85zlib', '06ee1f4445418b5823bbb66a6e5419e61a78feeeedddbbdc108a2bdb717913db', 225046), 'reciprocal_certificates.json': ('b85zlib', '0146dd8655bccea9bb0f5c5b352cddb88cfdc9f9151c9aaf5eab99acb38bc3f2', 76415), 'physical_avoidance.json': ('utf8', '11c5fa00f5cabd3ed76f13f101e5cf1d8a43d64e4adb6dba5a8a7198bcad34a3', 1690), 'odd_examples.py': ('utf8', 'f3fe0c3ab40eca8b01fc34f62805d8e23812fb55e0c5496780660e170e6e5e41', 4544), 'odd_examples.json': ('utf8', 'f4463a84133cd03a458e6dd3cd098a264908411ebe28a543e6e3641e1eb09656', 2843)})

def restore(root):
    items = {}
    current = None
    for line in Path(__file__).read_text(encoding="utf-8").splitlines(keepends=True):
        if line.startswith("# BEGIN MEMBER  "):
            current = line.rstrip("\r\n").split("  ",1)[1]
            assert current in INDEX and current not in items
            items[current] = []
        elif line.startswith("# END MEMBER") and current is not None:
            current = None
        elif current is not None:
            assert line.startswith("#|")
            items[current].append(line[2:])
    assert set(items) == set(INDEX)
    for name, lines in items.items():
        mode, digest, size = INDEX[name]
        unit = Path(name)
        assert len(unit.parts)>0 and not unit.is_absolute() and '..' not in unit.parts
        body = ''.join(lines)
        if mode == 'b85zlib':
            import base64
            import zlib
            raw = zlib.decompress(base64.b85decode(''.join(body.split()).encode('ascii')))
        else:
            raw = bytes.fromhex(body) if mode=='hex' else body.encode('utf-8')[:size]
        assert len(raw)==size and hashlib.sha256(raw).hexdigest()==digest, name
        path=root/unit
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_bytes(raw)

def main():
    opts=argparse.ArgumentParser()
    opts.add_argument('--full',action='store_true')
    opts.add_argument('--extract', type=Path, metavar='NEW_DIRECTORY',
                      help='extract the confirmed source, proofs, certificates and physical fixtures')
    args=opts.parse_args()
    if args.extract is not None:
        args.extract.mkdir(parents=True, exist_ok=False)
        restore(args.extract)
        print('Extracted all digest-checked evidence members.')
        return
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        restore(root)
        for rel,*arguments in RUNS + (FULL_RUNS if args.full else []):
            program=root/rel
            subprocess.run([sys.executable,str(program),*arguments],cwd=program.parent,
                           env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1'),check=True)
    print('Public certificate replay passed.')

if __name__=='__main__':main()


# BEGIN MEMBER  MUTATION_PROOF_AUDIT.md
#|# Independent audit of the 150 labeled mutations
#|
#|Every iterated commuting binary Tanner cover of each of the 150 labeled \([[12,2,3]]\) mutations has
#|\[
#|D=O\bigl(N^{1/3}[\log(2N)]^{5/3}\bigr).
#|\]
#|A finite check of the original 12-site presentations supplies a four-site certificate for every mutation. The argument for its binary descendants is algebraic and applies at every height. The choice of which of the two sector distances is bounded may depend on the mutation.
#|
#|**Rank under repeated binary lifts.** Write the five opposite-sector rows restricted to the eight data types outside \(Q\) as \(H\). Each certificate satisfies \(\operatorname{rank}H=5\). For any binary Tanner lift, the corresponding restriction to all preimages of those eight types is \(\left(\begin{smallmatrix}A&B\\B&A\end{smallmatrix}\right)\), with \(A+B=H\). A left-kernel element \((u,v)\) satisfies \((u+v)H=0\). Full row rank gives \(u=v\), then \(uH=0\), so both entries vanish. The matrices need not be square. The very same argument applies at each subsequent step to the complete lifted complement, including disconnected lifts and different matchings at each step. Thus the entire lifted complement has no nonzero relation among its opposite check rows. In particular it has no nonzero opposite-sector stabilizer supported inside \(Q\).
#|
#|**Unconditional carrier bound once the complement has full row rank.** Three types in \(Q\) have the exact degree-two syndrome pattern of a triangle. The fourth meets the same three check types once apiece. The lifted triangle forms disjoint cycles indexed by permutation cycle lengths \(j\). Each cycle gives a nonzero centralizer of weight \(3j\), already a logical by the support argument. If a cycle has \(j\le r\), this suffices. Otherwise split all cycles into consecutive bins of at most \(r\) centers. There are at most \(m/r+c\le2m/r\) bins, where \(m=N/12\) and \(c\) counts cycles. The \(m\) remaining type columns have at most three active bins each. Equal columns give a pair with zero bin syndrome. Otherwise pad each column to a triple on three fresh dummy rows. A nonempty even cover in the padded simple hypergraph has zero syndrome in the original bins.
#|
#|With uniformity three and its own parameter fixed to six, the published hypergraph bound needs \(O(b^{3/2}\log(2b))\) distinct triples for a nonempty even cover of size \(O(\log(2b))\) on \(b\) vertices. Here \(b\le 2m/r+3\). Choosing \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\) makes the density requirement less than \(m\) for sufficiently large fixed \(A\). For bounded \(b\) use repeated triples. Pairing the odd endpoints inside each original bin and undoing the star contractions gives a physical word of weight \(O(r\log(2m))\). Its support on the fourth type is the chosen nonempty column set, so the physical word cannot vanish or be a stabilizer. This proof has no requirement that the two sectors' cycle lengths match. [Hsieh, Kothari and Mohanty, Theorem 3.1, page 11](https://arxiv.org/pdf/2207.10850#page=11)
#|
#|**Separate extension to arbitrary commuting covers.** In 124 of the 150 presentations, a carrier admits a five-by-five complement minor with a unique perfect matching. One can order that minor by repeatedly peeling a row of degree one and its column. Its lifted permutation block then determines the corresponding unknown for every sheet count. Thus the complement has full row rank in every sheet cover for these 124 seeds, 62 in each mutated sector. For the 26 others the binary-rank proof applies. The count of 26 does not establish existence of a square-root-distance family or a loss of rank in any particular odd-sheet cover.
#|
#|| Labeled six-site substitutions that commute with the other sector | Count |
#||---|---:|
#|| \(K=2,d_X=d_Z=3\) | 150 |
#|| \(K=2,(d_X,d_Z)=(2,3)\) | 40 |
#|| \(K=2,(d_X,d_Z)=(3,2)\) | 40 |
#|| \(K=3,(d_X,d_Z)=(2,3)\) | 40 |
#|| \(K=3,(d_X,d_Z)=(3,2)\) | 40 |
#|
#|**Replay.** Run `python independent_mutation_audit.py` in this directory with Python 3.10 or newer. It reads only its hard-coded original row masks, considers all ten positions and all different weight-six masks, and computes the two distances directly from syndrome tests and the stabilizer spans. The 150 qualifying seeds have two, three or four full-rank carriers in counts 116, 8 and 26. These counts treat row positions and qubit labels as fixed. The output is recorded in `independent_mutation_results.json`.
#|
# END MEMBER
# BEGIN MEMBER  SINGLE_ROW_MUTATIONS.md
#|# Single-row changes to a 12-qubit CSS seed
#|
#|Every labeled six-site replacement of one measured generator was tested. Of the 9,230 replacements, 310 commute with the other sector, and 150 retain both sector distances three. Every one of these 150 presentations has a cube-root upper bound (with a logarithmic factor) on the distance of every tower of commuting binary Tanner covers. For 124 of the 150 the same proof works with arbitrary sheet matchings. The remaining 26 have a binary-tower obstruction and no unrestricted-cover certificate in the three tests below.
#|
#|One of those 26 produces a connected tower with exact parameters \([[12,2,3]], [[24,4,4]], [[48,8,5]], [[96,16,6]], [[192,32,7]]\). Each row has weight six. At each listed size the two sector distances coincide. Every connected immediate binary double of the selected 192-qubit endpoint still has a weight-seven logical X word.
#|
#|## The exact search
#|
#|Identify each 12-bit mask with its support, least-significant bit at data site zero. The five initial X masks are 237, 1859, 2886, 3480, 3760. The five Z masks are 63, 1859, 2886, 3480, 3760. In turn, replace each of the ten masks by any of the \(\binom{12}{6}-1=923\) different six-site masks, keeping all other masks fixed. This includes the eight measured rows with supports shared between the two sectors and both distinct central rows. Distinct labeled replacements are counted separately. Distance is computed by checking binary zero-syndrome words outside the same-sector stabilizer span.
#|
#|| Encoded qubits | X distance | Z distance | Commuting replacements |
#||---:|---:|---:|---:|
#|| 2 | 2 | 3 | 40 |
#|| 2 | 3 | 2 | 40 |
#|| 2 | 3 | 3 | 150 |
#|| 3 | 2 | 3 | 40 |
#|| 3 | 3 | 2 | 40 |
#|
#|Of the 150 distance-three replacements, 80 insert a row outside the old same-sector stabilizer span. The other 70 give a different measured presentation of the same 12-qubit stabilizer. The 120 that change a formerly shared row include 64 outside that span. Sixteen of these 64 also keep every X and Z data incidence between two and three, inclusive. The problem's six-site constraint concerns generator weight; the per-site incidence filter here is an additional reported statistic.
#|
#|## Why all 150 fail in binary towers
#|
#|For each of the 150 mutated *12-site* matrices, the certificate in `mutation_records.json` names one parity sector, three of its check rows \(u,v,w\), and four distinct data types \(Q\). Their exact incidence sets in that parity sector, excluding every other row, are
#|\[
#| \{u,v\},\quad \{u,w\},\quad \{v,w\},\quad \{u,v,w\}.
#|\]
#|On the eight complementary data types the five opposite-sector rows have binary row rank exactly five. These are properties of the named mutated ancestor. A second implementation independently finds two eligible carrier choices in 116 seeds, three in eight seeds, and four in 26 seeds.
#|
#|**Rank inheritance.** Take any commuting binary Tanner double, independently of the twist. A punctured physical matrix \(H\) lifts on the preimage of exactly the same eight data types to
#|\(\left(\begin{smallmatrix}A&B\\B&A\end{smallmatrix}\right)\) with \(A+B=H\). If coefficient rows \(a,b\) annihilate the lift, summing the two output blocks gives \((a+b)H=0\). Full row rank gives \(a=b\), and the first block then gives \(aH=0\), hence \(a=b=0\). Induction from the certified 12-site complement proves full punctured row rank at every level of an arbitrary tower of commuting doubles. In particular, the opposite-sector stabilizer supported entirely on the \(4m\) qubits above \(Q\) must be zero. This uses no cyclicity assumption about the composed \(m\)-sheet cover.
#|
#|**Triangle and triple.** Write \(N=12m\). In the chosen parity sector, use the first two data types as forest edges of \(m\) stars, one centered at each copy of row \(u\). The third data type becomes a permutation on these centers. A length-\(j\) cycle gives a nonzero physical word on \(Q\) of weight \(3j\) with zero syndrome. The fourth data type gives \(m\) columns with three center endpoints each. If a cycle has length at most \(r\), a logical word of weight at most \(3r\) follows immediately from the full punctured rank.
#|
#|Otherwise split every cycle into consecutive bins of at most \(r\) centers. There are at most \(2m/r\) bins. Project the \(m\) triple columns to their binary bin parities. Repeated endpoints may cancel. Pad each resulting column to weight three using the first \(3-\mathrm{weight}\) of three fixed fresh dummy coordinates. Identical padded triples supply a zero-sum pair. If they are all different, the even-cover theorem of Hsieh, Kothari and Mohanty, with uniformity three and auxiliary parameter six, gives a nonempty even set of \(O(\log(2b))\) columns whenever the number of columns exceeds \(C b^{3/2}\log(2b)\), where \(b\le 2m/r+3\). This consequence applies for sufficiently large \(b\); with bounded \(b\) the duplicate case eventually applies. [SODA paper, Theorems 1.2 and 3.1](https://arxiv.org/pdf/2207.10850)
#|
#|Choose \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\) with a sufficiently large constant \(A\). The required density then holds for all sufficiently large \(m\). An even set of \(t\) padded columns has even endpoint parity inside every actual bin. Pair odd endpoints within each bin and use at most \(3rt\) triangle edges to correct them. Each selected triple or triangle edge lifts through its star using at most two more physical sites. The resulting zero-syndrome word has weight at most \(3(1+3r)t\), and contains its chosen fourth-type qubits. Its support lies on \(Q\), so it is nonzero and logical. Enlarging the constant for the finitely many small \(m\) gives
#|\[
#| D=O\!\left(N^{1/3}[\log(2N)]^{5/3}\right)=o(\sqrt N).
#|\]
#|This theorem constrains the minimum of the X and Z distances. One certified orientation per seed suffices.
#|
#|**Arbitrary sheet matchings for 124 seeds.** For at least one of their eligible regions, five complementary columns have a five-by-five opposite-check incidence minor with a unique perfect matching. Such a bipartite square minor can be ordered triangularly with that matching on its diagonal. An alternating directed cycle in the matching-contracted graph would yield a second perfect matching, so a topological order exists. After any Tanner lift the diagonal consists of permutation matrices, hence that puncture stays full row rank over any number of sheets. The triangle and triple proof then applies unchanged to every commuting cover of those 124 seeds. The independent verifier also checks unique matchability by peeling one available column from a row and removing the matched pair.
#|
#|Two other sufficient unrestricted-cover screens were tested. Eight seeds meet the earlier matched-triangle hypotheses after searching all roles in either sector. A distinct 108 exhibit a positive dimension of graph-supported logicals in a set of parity-degree-one-or-two types. The test lower-bounds graph-kernel dimension from the counts of columns and touched checks, then upper-bounds opposite stabilizers using a uniquely matchable minor on the complementary sites. An odd bordered minor after a unit pivot block certifies an additional positive fraction of rank, since its residual matrix has nonzero columns and bounded row weight. All 116 are among the 124 unique-puncture cases. The 26 remaining labeled replacements coincide with the cases having only two or three incidences per data type in each sector. Eighteen insert a row outside the old span. The tests leave their unrestricted-cover asymptotic distance open.
#|
#|## Finite cases outside the unrestricted-cover certificates
#|
#|Keep the original Z rows and replace X1 (old support 0,1,6,8,9,10). Both examples below insert a word outside the original X stabilizer and retain two or three incidences at every site in each sector.
#|
#|| New X1 | Lengths tested | Exact distances in both sectors | Endpoint |
#||---|---|---|---|
#|| 0, 1, 2, 3, 4, 5 | 12, 24, 48, 96, 192 | 3, 4, 5, 6, 7 | \([[192,32,7]]\) |
#|| 0, 1, 2, 4, 8, 9 | 12, 24, 48, 96 | 3, 4, 5, 6 | \([[96,16,6]]\) |
#|
#|The normalized binary twist coordinates for the first chain are 5841, 946, 6911, 132800 and for the second chain 3101, 244, 7, in the coordinate order defined by `covers.py`. Both endpoint matrices are supplied as sparse physical rows. The first seed has \(\sum_q\deg_X(q)\deg_Z(q)=74\). Its every connected \(m\)-sheet lift has \(60m-(12m+10m)+1=38m+1\) binary edge labels after setting a spanning tree to zero. At most \(37m\) extra binary commutation equations are needed, since each intersecting lifted X/Z row pair contains at least two of the \(74m\) shared-site incidences. Thus each such presentation admits at least \(m+1\) independent normalized binary twists, and nonzero twists give connected doubles. This abundance coexists with the distance ceiling.
#|
#|At the first endpoint the two sectors contain 48 and 32 minimum supports respectively. For 32 of the 48 weight-seven X words, the supplied program finds a pairing of active sites inside each incident opposite row whose induced closed-path twist sums vanish on the entire 34-dimensional legal binary twist space. Either sheet assignment along a connected pairing component then gives one copy of every parent site and zero syndrome. Its projection is the original nontrivial parent logical, while any lifted stabilizer projects into the parent stabilizer span. Consequently every one of the \(2^{34}-1\) nonzero normalized twists admits a physical X word of weight seven. At the second endpoint, four Z words of weight six have the corresponding property for its five-dimensional twist space. These are upper bounds on the immediate doubles of the indicated endpoints.
#|
#|## Replay
#|
#|Run `python3 verify_mutations.py` with Python 3.10 or later and a C++17 compiler. It repeats the labeled search, reconstructs both connected physical towers, checks commutation and rank, and verifies the stored witnesses and direct distance cutoffs. The primary search prunes a prospective minimum word when it would meet a six-site same-sector stabilizer at four sites. A second search omits that pruning and independently enumerates physical supports by branching on an unsatisfied parity check. Both scan every physical root with no assumed sheet symmetry. Only a minimum logical is sought, so reaching a proper zero-syndrome subword before completion cannot discard a minimum representative. The immediate-doubling test works symbolically in the full legal twist space.
#|
#|Run `python3 independent_mutation_audit.py` for the separately implemented seed and puncture census. It requires only the Python standard library. Its expected output is `independent_mutation_results.json`. The primary record is `mutation_results.json`; its per-replacement certificates are in `mutation_records.json`. Neither a threshold estimate nor a benchmark decoder is part of this distance study.
#|
# END MEMBER
# BEGIN MEMBER  chain_1_63.json
#|{
#| "mutated_X_row": 1,
#| "row_mask": 63,
#| "chain": [
#|  {
#|   "n": 12,
#|   "k": 2,
#|   "d": 3,
#|   "dx": 3,
#|   "dz": 3,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     2,
#|     6
#|    ],
#|    "Z": [
#|     0,
#|     1,
#|     6
#|    ]
#|   }
#|  },
#|  {
#|   "n": 24,
#|   "k": 4,
#|   "d": 4,
#|   "dx": 4,
#|   "dz": 4,
#|   "character": 5841,
#|   "character_dimension": 14,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     8,
#|     12,
#|     22
#|    ],
#|    "Z": [
#|     2,
#|     8,
#|     13,
#|     15
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 6,
#|    "Z": 6
#|   }
#|  },
#|  {
#|   "n": 48,
#|   "k": 8,
#|   "d": 5,
#|   "dx": 5,
#|   "dz": 5,
#|   "character": 946,
#|   "character_dimension": 11,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     12,
#|     30,
#|     32,
#|     46
#|    ],
#|    "Z": [
#|     0,
#|     12,
#|     27,
#|     31,
#|     36
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 4,
#|    "Z": 16
#|   }
#|  },
#|  {
#|   "n": 96,
#|   "k": 16,
#|   "d": 6,
#|   "dx": 6,
#|   "dz": 6,
#|   "character": 6911,
#|   "character_dimension": 13,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     14,
#|     19,
#|     30,
#|     48,
#|     70
#|    ],
#|    "Z": [
#|     0,
#|     16,
#|     32,
#|     46,
#|     62,
#|     75
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 32,
#|    "Z": 8
#|   }
#|  },
#|  {
#|   "n": 192,
#|   "k": 32,
#|   "d": 7,
#|   "dx": 7,
#|   "dz": 7,
#|   "character": 132800,
#|   "character_dimension": 18,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     16,
#|     40,
#|     58,
#|     62,
#|     73,
#|     126
#|    ],
#|    "Z": [
#|     0,
#|     48,
#|     66,
#|     84,
#|     116,
#|     133,
#|     149
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 48,
#|    "Z": 32
#|   }
#|  }
#| ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  chain_1_791.json
#|{
#| "mutated_X_row": 1,
#| "row_mask": 791,
#| "chain": [
#|  {
#|   "n": 12,
#|   "k": 2,
#|   "d": 3,
#|   "dx": 3,
#|   "dz": 3,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     2,
#|     6
#|    ],
#|    "Z": [
#|     0,
#|     1,
#|     6
#|    ]
#|   }
#|  },
#|  {
#|   "n": 24,
#|   "k": 4,
#|   "d": 4,
#|   "dx": 4,
#|   "dz": 4,
#|   "character": 3101,
#|   "character_dimension": 14,
#|   "smallest_witnesses": {
#|    "X": [
#|     2,
#|     7,
#|     15,
#|     18
#|    ],
#|    "Z": [
#|     0,
#|     2,
#|     14,
#|     22
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 6,
#|    "Z": 6
#|   }
#|  },
#|  {
#|   "n": 48,
#|   "k": 8,
#|   "d": 5,
#|   "dx": 5,
#|   "dz": 5,
#|   "character": 244,
#|   "character_dimension": 9,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     4,
#|     12,
#|     20,
#|     47
#|    ],
#|    "Z": [
#|     2,
#|     22,
#|     27,
#|     31,
#|     34
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 8,
#|    "Z": 6
#|   }
#|  },
#|  {
#|   "n": 96,
#|   "k": 16,
#|   "d": 6,
#|   "dx": 6,
#|   "dz": 6,
#|   "character": 7,
#|   "character_dimension": 3,
#|   "smallest_witnesses": {
#|    "X": [
#|     0,
#|     3,
#|     20,
#|     47,
#|     64,
#|     83
#|    ],
#|    "Z": [
#|     0,
#|     36,
#|     56,
#|     68,
#|     72,
#|     85
#|    ]
#|   },
#|   "min_count_at_cap": {
#|    "X": 32,
#|    "Z": 44
#|   }
#|  }
#| ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  covers.py
#|"""Connected binary Tanner covers and direct complete physical distance cutoffs."""
#|import argparse, itertools, json, random, subprocess
#|from pathlib import Path
#|from raw import BASE_X,BASE_Z,bits
#|HERE=Path(__file__).resolve().parent
#|
#|def residue(w,piv):
#|    while w and w.bit_length() in piv:w^=piv[w.bit_length()]
#|    return w
#|def basis(rows):
#|    piv={}
#|    for row in rows:
#|        w=residue(row,piv)
#|        if w:piv[w.bit_length()]=w
#|    return piv
#|def character_space(xs,zs,n):
#|    rows=xs+zs;parent=list(range(n+len(rows)));raw={};h=0
#|    def root(k):
#|        while parent[k]!=k:
#|            parent[k]=parent[parent[k]];k=parent[k]
#|        return k
#|    for i,r in enumerate(rows):
#|        for q in bits(r):
#|            a,b=root(n+i),root(q)
#|            if a!=b:parent[a]=b;raw[i,q]=0
#|            else:raw[i,q]=1<<h;h+=1
#|    assert len({root(i) for i in range(len(parent))})==1
#|    incidence={}
#|    for i,x in enumerate(xs):
#|        for j,z in enumerate(zs):
#|            shared=bits(x&z)
#|            assert len(shared)%2==0
#|            if shared:
#|                row=0
#|                for q in shared:row^=raw[i,q]^raw[len(xs)+j,q]
#|                incidence[i,j]=row
#|    echelon=basis(incidence.values())
#|    free=[i for i in range(h) if i+1 not in echelon]
#|    null=[]
#|    for i in free:
#|        v=1<<i
#|        for pos,row in sorted(echelon.items()):
#|            if (row&v).bit_count()%2:v|=1<<(pos-1)
#|        null.append(v)
#|    return {key:sum(((v&r).bit_count()%2)<<j for j,v in enumerate(null))for key,r in raw.items()},len(null)
#|
#|def double(xs,zs,labs,ch):
#|    assert ch
#|    rows=xs+zs
#|    out=[sum(1<<(2*q+(b^((labs[i,q]&ch).bit_count()%2)))for q in bits(r))
#|         for i,r in enumerate(rows) for b in (0,1)]
#|    z=len(xs)*2
#|    return tuple(out[:z]),tuple(out[z:])
#|
#|def native(xs,zs,n,cap,alls=True,program=None):
#|    seq=xs+zs
#|    inp=f"{n} 1 {len(xs)} {len(zs)} {cap}\n"+'\n'.join('6 '+' '.join(map(str,bits(w))) for w in seq)+'\n'
#|    call=[str(program or HERE/'distance'),'XZ',str(cap),'0',str(n),'0',str(int(alls))]
#|    out=subprocess.run(call,input=inp,text=True,check=True,capture_output=True).stdout
#|    sols={'X':[],'Z':[]}
#|    for line in out.splitlines():
#|        side,k,*v=line.split()
#|        if k=='logical':sols[side].append(tuple(map(int,v)))
#|        elif not alls and int(v[4]):sols[side].append(tuple(map(int,v[5:])))
#|    return sols
#|
#|def pairs(seq):
#|    if not seq:
#|        yield [];return
#|    for i in range(1,len(seq)):
#|        for tail in pairs(seq[1:i]+seq[i+1:]):
#|            yield [(seq[0],seq[i])]+tail
#|
#|def liftability(sites,par,off,labs):
#|    opts=[];nodes=set(sites)
#|    for i,r in enumerate(par):
#|        hits=[q for q in sites if r&(1<<q)]
#|        if not hits:continue
#|        assert len(hits)%2==0
#|        opts.append([[(a,b,labs[i+off,a]^labs[i+off,b])for a,b in match] for match in pairs(hits)])
#|    solutions=[]
#|    for choices in itertools.product(*opts):
#|        neigh={q:[] for q in sites}
#|        for edges in choices:
#|            for a,b,w in edges:neigh[a].append((b,w));neigh[b].append((a,w))
#|        assign={};loops=[]
#|        for s in sites:
#|            if s in assign:continue
#|            assign[s]=0;todo=[s]
#|            while todo:
#|                q=todo.pop()
#|                for p,d in neigh[q]:
#|                    w=assign[q]^d
#|                    if p in assign:loops.append(w^assign[p])
#|                    else:assign[p]=w;todo.append(p)
#|        solutions.append(tuple(sorted(basis(loops).values())))
#|    return sorted(set(solutions))
#|
#|def viable_ch(xs,zs,n,words,cap,randomizer,maxtrial=30000,limit=20):
#|    labs,h=character_space(xs,zs,n);eqs=set()
#|    for side,pars,off in [('Z',xs,0),('X',zs,len(xs))]:
#|        for s in words[side]:
#|            if len(s)<=cap:eqs.update(liftability(s,pars,off,labs))
#|    if () in eqs:return labs,h,[],0
#|    cond=sorted(eqs,key=len)
#|    possible=(1<<h)-1
#|    if possible<=maxtrial:
#|        pool=list(range(1,1<<h));randomizer.shuffle(pool)
#|    else:pool=(randomizer.randrange(1,1<<h) for _ in range(maxtrial))
#|    hits=[];tries=0
#|    for mask in pool:
#|        tries+=1
#|        if all(any((mask&r).bit_count()&1 for r in c) for c in cond):
#|            hits.append(mask)
#|            if len(hits)>=limit:break
#|    return labs,h,hits,tries
#|
#|def one_seed(i,row,nlevels,seed,budget,outfile):
#|    xs=BASE_X[:i]+(row,)+BASE_X[i+1:];zs=BASE_Z
#|    randomizer=random.Random(seed)
#|    best=[];nodes=0; ledger={}
#|    def search(x,z,n,d,hist):
#|        nonlocal nodes,best
#|        if nodes>=budget:return
#|        nodes+=1
#|        if len(hist)>len(best):
#|            best=hist.copy()
#|            print('best',i,row,[(v['n'],v['d'],v.get('character')) for v in best],flush=True)
#|            Path(outfile).write_text(json.dumps({'mutated_X_row':i,'row_mask':row,'chain':best},indent=1)+'\n')
#|        if len(hist)>=nlevels:return
#|        w=native(x,z,n,d)
#|        mask,h,eligible,tries=viable_ch(x,z,n,w,d,randomizer,100000,16)
#|        key=f'{n}:{d}';st=ledger.setdefault(key,{'parents':0,'legal_twists_examined':0,'survivors_tried':0})
#|        st['parents']+=1;st['legal_twists_examined']+=tries
#|        candidates=[]
#|        for c in eligible:
#|            st['survivors_tried']+=1
#|            xx,zz=double(x,z,mask,c)
#|            short=native(xx,zz,n*2,d,False)
#|            if any(short.values()):continue
#|            ww=native(xx,zz,2*n,d+1)
#|            mins={s:min((len(w) for w in ww[s]),default=None) for s in ('X','Z')}
#|            if not any(mins.values()):
#|                dd=d+2; ww=native(xx,zz,n*2,dd)
#|                mins={s:min((len(w) for w in ww[s]),default=None) for s in ('X','Z')}
#|                if not any(mins.values()):continue
#|            else:dd=d+1
#|            logicals={s:[list(w) for w in ww[s] if len(w)==mins[s]] for s in ('X','Z')}
#|            rec={'n':2*n,'k':2*n-len(basis(xx))-len(basis(zz)),'d':dd,'dx':mins['X'],'dz':mins['Z'],
#|               'character':c,'character_dimension':h,'smallest_witnesses':{s:(v[0] if v else None)for s,v in logicals.items()},
#|               'min_count_at_cap':{s:len(v) for s,v in logicals.items()}}
#|            candidates.append((sum(map(len,logicals.values())),c,xx,zz,rec))
#|        candidates.sort(key=lambda v:v[:2])
#|        for _,_,xx,zz,rec in candidates:
#|            if len(best)>=nlevels or nodes>=budget:break
#|            search(xx,zz,2*n,rec['d'],hist+[rec])
#|    w=native(xs,zs,12,3)
#|    start={'n':12,'k':2,'d':3,'dx':3,'dz':3,'smallest_witnesses':{s:list(v[0])for s,v in w.items()}}
#|    search(xs,zs,12,3,[start])
#|    print(json.dumps(ledger),flush=True)
#|
#|def main():
#|    parser=argparse.ArgumentParser()
#|    parser.add_argument('row',type=int);parser.add_argument('mask',type=int)
#|    parser.add_argument('--levels',type=int,default=5)
#|    parser.add_argument('--seed',type=int,default=5476)
#|    parser.add_argument('--budget',type=int,default=40)
#|    args=parser.parse_args()
#|    one_seed(args.row,args.mask,args.levels,args.seed,args.budget,f'chain_{args.row}_{args.mask}.json')
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  distance.cpp
#|// An independent CSS bounded-distance search. Each branching step partitions
#|// the candidate supersets by their smallest available qubit at a violated check.
#|// A minimum logical has at most three qubits in every same-sector weight-six
#|// stabilizer. Selecting four would allow its representative to be shortened.
#|#include <algorithm>
#|#include <chrono>
#|#include <cstdint>
#|#include <cstdlib>
#|#include <iostream>
#|#include <limits>
#|#include <string>
#|#include <vector>
#|using Rows=std::vector<std::vector<int>>;
#|using Mask=std::vector<uint64_t>;
#|
#|struct Search {
#| int n, orbit, cap, root=0, maxDegree=0;
#| unsigned long long nodes=0, zeros=0;
#| Rows rows, col, stabs, stabCol;
#| std::vector<int> stabCount, cannotAdd;
#| std::vector<Mask> basis;
#| std::vector<unsigned char> assigned;
#| std::vector<int> odd, where, support, witness, visited;
#| int stamp=0;
#| bool reverse,collect;
#| std::vector<std::vector<int>> words;
#| Search(int N,int stride,int cutoff,const Rows&checks,const Rows&stabs,bool rev,bool all):
#|  n(N),orbit(stride),cap(cutoff),rows(checks),col(n),stabs(stabs),stabCol(n),stabCount(stabs.size()),cannotAdd(n),basis(n),assigned(n),where(checks.size(),-1),visited(n),reverse(rev),collect(all) {
#|  for(int i=0;i<(int)rows.size();++i)for(int q: rows[i])col[q].push_back(i);
#|  for(int i=0;i<(int)stabs.size();i++)for(int q:stabs[i])stabCol[q].push_back(i);
#|  for(auto&c:col)maxDegree=std::max(maxDegree,(int)c.size());
#|  for(const auto& h:stabs) {
#|   if(h.size()!=6)std::abort();
#|   Mask v((n+63)/64);
#|   for(auto q:h)v[q/64]^=1ULL<<(q%64);
#|   while(true) {
#|    int k=largest(v);if(k<0)break;
#|    if(basis[k].empty()){basis[k]=std::move(v);break;}
#|    for(int j=0;j<=k/64;j++)v[j]^=basis[k][j];
#|   }
#|  }
#| }
#| static int largest(const Mask&v) {
#|  for(int j=(int)v.size()-1;j>=0;j--)if(v[j])return 64*j+63-__builtin_clzll(v[j]);return -1;
#| }
#| bool logical() {
#|  Mask v((n+63)/64);
#|  for(int q:support)v[q/64]^=1ULL<<(q%64);
#|  while(true) {
#|   int k=largest(v);if(k<0)return false;
#|   if(basis[k].empty())return true;
#|   for(int j=0;j<=k/64;j++)v[j]^=basis[k][j];
#|  }
#| }
#| void toggle(int q,bool adding) {
#|  for(int i:stabCol[q]){
#|   if(adding){if(++stabCount[i]==3)for(int v:stabs[i])++cannotAdd[v];}
#|   else {if(stabCount[i]--==3)for(int v:stabs[i])--cannotAdd[v];}
#|  }
#|  for(int i:col[q]){
#|   if(where[i]==-1){where[i]=odd.size();odd.push_back(i);}
#|   else{int k=where[i],b=odd.back();odd[k]=b;where[b]=k;odd.pop_back();where[i]=-1;}
#|  }
#| }
#| bool dfs(int remaining) {
#|  nodes++;
#|  if(odd.empty()){
#|   zeros++;if(logical()){if(collect){auto w=support;std::sort(w.begin(),w.end());words.push_back(w);return false;}witness=support;return true;}return false;
#|  }
#|  if(remaining==0||odd.size()>unsigned(remaining*maxDegree))return false;
#|  int branch=-1,best=100,disjoint=0;
#|  // Order the active equations deterministically to make disjoint families reproducible.
#|  auto open=odd;
#|  std::sort(open.begin(),open.end());
#|  int s=++stamp;
#|  if(s>=2000000000){std::fill(visited.begin(),visited.end(),0);s=stamp=1;}
#|  for(int i:open){
#|   int available=0;bool shared=false;
#|   for(int q:rows[i])if(q>=root&&!assigned[q]&&!cannotAdd[q]){available++;if(visited[q]==s)shared=true;}
#|   if(!available)return false;
#|   if(available<best){best=available;branch=i;}
#|   if(!shared){
#|    if(++disjoint>remaining)return false;
#|    for(int q:rows[i])if(q>=root&&!assigned[q]&&!cannotAdd[q])visited[q]=s;
#|   }
#|  }
#|  std::vector<int> choices;
#|  for(int q:rows[branch])if(q>=root&&!assigned[q]&&!cannotAdd[q])choices.push_back(q);
#|  if(reverse)std::reverse(choices.begin(),choices.end());
#|  for(int q:choices){
#|   assigned[q]=1;support.push_back(q);toggle(q,true);
#|   if(dfs(remaining-1))return true;
#|   toggle(q,false);support.pop_back();
#|   // Later siblings are exactly those completions missing this qubit.
#|  }
#|  for(int q:choices)assigned[q]=0;
#|  return false;
#| }
#| bool run(int firstRoot,int endRoot) {
#|  // Every orbit has a representative with smallest occupied type on sheet zero.
#|  for(root=firstRoot*orbit;root<n&&root<endRoot*orbit;root+=orbit){
#|   assigned[root]=1;support.push_back(root);toggle(root,true);
#|   if(dfs(cap-1))return true;
#|   toggle(root,false);support.pop_back();assigned[root]=0;
#|  }
#|  return false;
#| }
#|};
#|int main(int argc,char**argv){
#| int n,o,nx,nz,cap;if(!(std::cin>>n>>o>>nx>>nz>>cap))return 1;
#| Rows x(nx),z(nz);
#| for(auto*a:{&x,&z})for(auto&r:*a){int k;std::cin>>k;r.resize(k);for(int&q:r)std::cin>>q;}
#| std::string sectors=argc>1?argv[1]:"ZX";if(argc>2)cap=std::atoi(argv[2]);
#| int l=argc>3?std::atoi(argv[3]):0,r=argc>4?std::atoi(argv[4]):n/o;
#| bool reverse=argc>5&&std::atoi(argv[5]);
#| bool all=argc>6&&std::atoi(argv[6]);
#| for(char side:sectors){
#|  Search s(n,o,cap,side=='Z'?x:z,side=='Z'?z:x,reverse,all);
#|  bool ok=s.run(l,r);
#|  std::cout<<side<<" "<<cap<<" "<<l<<" "<<r<<" "<<s.nodes<<" "<<s.zeros<<" "<<(ok?s.witness.size():0);
#|  if(ok){std::sort(s.witness.begin(),s.witness.end());for(int q:s.witness)std::cout<<" "<<q;}
#|  std::cout<<std::endl;
#|  for(const auto&w:s.words){std::cout<<side<<" logical";for(int q:w)std::cout<<" "<<q;std::cout<<std::endl;}
#| }
#|}
#|
# END MEMBER
# BEGIN MEMBER  independent_distance.cpp
#|// Exact CSS distance cutoff, using translation symmetry of the supplied cover.
#|// Input is n p nX nZ bound, then each binary check as a length and that many indices.
#|// Every tested centralizer is considered up to support-wise irreducibility.
#|#include <algorithm>
#|#include <cstdint>
#|#include <iostream>
#|#include <limits>
#|#include <vector>
#|#include <set>
#|#include <string>
#|
#|using Bits = std::vector<uint64_t>;
#|using Checks = std::vector<std::vector<int> >;
#|
#|static void flip(Bits& b,int i){ b[i/64]^=uint64_t(1)<<(i%64); }
#|static int leading(const Bits& w){
#|    for(int j=int(w.size())-1;j>=0;--j)
#|        if(w[j])return 64*j+63-__builtin_clzll(w[j]);
#|    return -1;
#|}
#|static void add(Bits& w,const Bits& v){
#|    for(size_t i=0;i<w.size();++i) w[i]^=v[i];
#|}
#|
#|class Cutoff {
#|public:
#|    Cutoff(int count,int sheets,int stop,const Checks& checks,const Checks& stabs,bool study=false)
#|        : n(count),p(sheets),limit(stop),collectMode(study),h(checks),columns(n),piv(n),
#|          selected(n,0),signal((h.size()+63)/64),coverMarks(n,0) {
#|        for(int i=0;i<(int)h.size();++i)
#|            for(int q:h[i])columns[q].push_back(i);
#|        for(auto& a:columns) maxDegree=std::max(maxDegree,(int)a.size());
#|        for(auto& a:stabs){
#|            Bits row((n+63)/64);
#|            for(int q:a)flip(row,q);
#|            for(int j;(j=leading(row))>=0;){
#|                if(piv[j].empty()){piv[j].swap(row);break;}
#|                add(row,piv[j]);
#|            }
#|        }
#|    }
#|    bool run(){
#|        for(root=0;root<n;root+=p){
#|            take(root);
#|            if(search(limit-1))return true;
#|            release(root);
#|        }
#|        return false;
#|    }
#|    std::set<std::vector<int> > centres;
#|    uint64_t nodes=0;
#|    std::vector<int> support;
#|private:
#|    int n,p,limit,root=0,maxDegree=0;
#|    bool collectMode;
#|    const Checks& h;
#|    Checks columns;
#|    std::vector<Bits> piv;
#|    std::vector<char> selected;
#|    Bits signal;
#|    std::vector<uint64_t> coverMarks;
#|    uint64_t stamp=0;
#|    int active=0;
#|    void toggle(int q){
#|        for(int r:columns[q]){
#|            const bool before=(signal[r/64]>>(r%64))&1;
#|            flip(signal,r);
#|            active+=before?-1:1;
#|        }
#|    }
#|    void take(int q){selected[q]=1;support.push_back(q);toggle(q);}
#|    void release(int q){selected[q]=0;support.pop_back();toggle(q);}
#|    bool logical(){
#|        Bits w((n+63)/64);
#|        for(int q:support)flip(w,q);
#|        for(int j;(j=leading(w))>=0;){
#|            if(piv[j].empty())return true;
#|            add(w,piv[j]);
#|        }
#|        return false;
#|    }
#|    bool search(int remain){
#|        ++nodes;
#|        if(active==0){
#|            if(!collectMode)return logical();
#|            auto word=support;
#|            std::sort(word.begin(),word.end());
#|            centres.insert(word);
#|            return false;
#|        }
#|        if(remain==0 || active>maxDegree*remain)return false;
#|        int branch=-1, bestCount=std::numeric_limits<int>::max(), disjoint=0;
#|        const uint64_t id=++stamp;
#|        for(int i=0;i<(int)signal.size();++i){
#|            uint64_t word=signal[i];
#|            while(word){
#|                int j=64*i+__builtin_ctzll(word);
#|                word&=word-1;
#|                int available=0;
#|                bool shares=false;
#|                for(int q:h[j])if(q>=root && !selected[q]){
#|                    ++available;
#|                    shares=shares || coverMarks[q]==id;
#|                }
#|                if(!available)return false;
#|                if(available<bestCount){branch=j;bestCount=available;}
#|                if(!shares){
#|                    ++disjoint;
#|                    if(disjoint>remain)return false;
#|                    for(int q:h[j])if(q>=root && !selected[q])coverMarks[q]=id;
#|                }
#|            }
#|        }
#|        for(int q:h[branch])if(q>=root&&!selected[q]){
#|            take(q);
#|            if(search(remain-1))return true;
#|            release(q);
#|        }
#|        return false;
#|    }
#|};
#|
#|int main(int argc,char** argv){
#|    bool study=argc==2 && std::string(argv[1])=="--centres";
#|    bool firstOnly=argc==2 && std::string(argv[1])=="--first";
#|    if(argc>2 || (argc==2 && !study && !firstOnly))return 2;
#|    int n,p,nx,nz,limit;
#|    if(!(std::cin>>n>>p>>nx>>nz>>limit))return 2;
#|    Checks x(nx),z(nz);
#|    for(Checks* block:{&x,&z})for(auto& row:*block){
#|        int size;std::cin>>size;row.resize(size);
#|        for(int& q:row)std::cin>>q;
#|    }
#|    for(int side=0;side<(firstOnly?1:2);++side){
#|        Cutoff test(n,p,limit,side?z:x,side?x:z,study);
#|        bool found=test.run();
#|        if(study){
#|            std::cout<<test.centres.size()<<"\n";
#|            for(const auto& word:test.centres){
#|                std::cout<<word.size();for(int q:word)std::cout<<" "<<q;std::cout<<"\n";
#|            }
#|            continue;
#|        }
#|        std::cout<<test.nodes<<" "<<(found?test.support.size():0);
#|        if(found){for(int q:test.support)std::cout<<" "<<q;}
#|        std::cout<<"\n";
#|    }
#|}
#|
# END MEMBER
# BEGIN MEMBER  independent_mutation_audit.py
#|"""Rebuild the 12-qubit single-row census and the binary-cover carrier test.
#|
#|Python 3.10+, standard library only. Reads no candidate lists or previous results.
#|"""
#|from collections import Counter
#|from itertools import combinations, product
#|import json
#|
#|X = (237, 1859, 2886, 3480, 3760)
#|Z = (63, 1859, 2886, 3480, 3760)
#|SMALL = [[sum(1 << i for i in cols) for cols in combinations(range(12), w)]
#|         for w in range(1, 4)]
#|SIX = [sum(1 << i for i in cols) for cols in combinations(range(12), 6)]
#|
#|
#|def span(rows):
#|    image = {0}
#|    for row in rows:
#|        image |= {v ^ row for v in image}
#|    return image
#|
#|
#|def small_distance(checks, stabilizers):
#|    sub = span(stabilizers)
#|    for d, layer in enumerate(SMALL, 1):
#|        for v in layer:
#|            if v not in sub and all((v & row).bit_count() % 2 == 0 for row in checks):
#|                return d
#|    raise AssertionError("Unexpected minimum above three")
#|
#|
#|def peeling_rank(rows, keep):
#|    # Optional stronger witness: a full square minor with a unique matching.
#|    cols = [q for q in range(12) if keep >> q & 1]
#|    for choice in combinations(cols, 5):
#|        allowed = [sum((row >> q & 1) << j for j, q in enumerate(choice)) for row in rows]
#|        available = 31
#|        while allowed:
#|            i = next((j for j, row in enumerate(allowed) if (row & available).bit_count() == 1), None)
#|            if i is None:
#|                break
#|            available &= ~allowed.pop(i)
#|        if not allowed:
#|            return True
#|    return False
#|
#|
#|def carriers(H, opposite):
#|    signatures = [sum((row >> q & 1) << i for i, row in enumerate(H)) for q in range(12)]
#|    for a, b, c in combinations((1, 2, 4, 8, 16), 3):
#|        edge_groups = [[i for i, s in enumerate(signatures) if s == wanted]
#|                       for wanted in (a|b, a|c, b|c, a|b|c)]
#|        for selected in product(*edge_groups):
#|            keep = 4095 ^ sum(1 << i for i in selected)
#|            if len(span(row & keep for row in opposite)) == 32:
#|                yield keep
#|
#|
#|def run():
#|    counts = Counter()
#|    carrier_counts = Counter()
#|    any_cover_peelable = Counter()
#|    for s, (side, opp) in enumerate(((X, Z), (Z, X))):
#|        for i in range(5):
#|            for row in SIX:
#|                if row == side[i] or any((row & v).bit_count() % 2 for v in opp):
#|                    continue
#|                mutated = side[:i] + (row,) + side[i+1:]
#|                H, G = (mutated, opp) if s == 0 else (opp, mutated)
#|                k = 14 - len(span(H)).bit_length() - len(span(G)).bit_length()
#|                dx, dz = small_distance(G,H), small_distance(H,G)
#|                counts[(k,dx,dz)] += 1
#|                if (k,dx,dz) != (2,3,3):
#|                    continue
#|                all_q = [(sector, keep) for sector, other in ((H,G),(G,H))
#|                         for keep in carriers(sector,other)]
#|                assert all_q
#|                carrier_counts[len(all_q)] += 1
#|                if any(peeling_rank(G if sector == H else H, keep) for sector, keep in all_q):
#|                    any_cover_peelable[s] += 1
#|    assert sum(counts.values()) == 310 and counts[(2,3,3)] == 150
#|    return {"mutation_parameters": {str(k):v for k,v in sorted(counts.items())},
#|            "binary_carriers_per_12_2_3_seed": dict(sorted(carrier_counts.items())),
#|            "seeds_with_unique_matching_complement_by_mutated_side": dict(sorted(any_cover_peelable.items()))}
#|
#|
#|if __name__ == "__main__":
#|    print(json.dumps(run(), indent=2))
#|
# END MEMBER
# BEGIN MEMBER  independent_mutation_results.json
#|{
#|  "mutation_parameters": {
#|    "(2, 2, 3)": 40,
#|    "(2, 3, 2)": 40,
#|    "(2, 3, 3)": 150,
#|    "(3, 2, 3)": 40,
#|    "(3, 3, 2)": 40
#|  },
#|  "binary_carriers_per_12_2_3_seed": {
#|    "2": 116,
#|    "3": 8,
#|    "4": 26
#|  },
#|  "seeds_with_unique_matching_complement_by_mutated_side": {
#|    "0": 62,
#|    "1": 62
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  mutation_records.json
#|[
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 63,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 791,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 965,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1307,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1481,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1587,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1761,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2334,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2508,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2614,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2788,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3130,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3304,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 3858,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 0,
#|  "replacement": 4032,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 63,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    6,
#|    1,
#|    2
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 237,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 791,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    6,
#|    1,
#|    2
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 965,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1307,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1481,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1587,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1761,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2334,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2508,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2614,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2788,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3130,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3304,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 3858,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 1,
#|  "replacement": 4032,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 63,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    6,
#|    2,
#|    1,
#|    0
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 237,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 791,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    6,
#|    2,
#|    1,
#|    0
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 965,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1307,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    2,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1481,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1587,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    2,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1761,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2334,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2508,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2614,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2788,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3130,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3304,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 3858,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 2,
#|  "replacement": 4032,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    7,
#|    4
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 63,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    7,
#|    4,
#|    5
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 237,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 791,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 965,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1307,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1481,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1587,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1761,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2334,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2508,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2614,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2788,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 3130,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    8,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 3304,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 3858,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 3,
#|  "replacement": 4032,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 63,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    7,
#|    5,
#|    4,
#|    3
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 237,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 791,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 965,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1307,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1481,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1587,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1761,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2334,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2508,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2614,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2788,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 3130,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    9,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 3304,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 3858,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 2,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "X",
#|  "row": 4,
#|  "replacement": 4032,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "Z"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    6,
#|    1
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "Z"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 237,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 791,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 965,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1307,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1481,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1587,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1761,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2334,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2508,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2614,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2788,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3130,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3304,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 3858,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 0,
#|  "replacement": 4032,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 6,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 63,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 237,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 791,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 965,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1307,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    2,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1481,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1587,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    2,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1761,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2334,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2508,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2614,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2788,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3130,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3304,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 3858,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "Z",
#|  "row": 1,
#|  "replacement": 4032,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 63,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 237,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 791,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 965,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1307,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1481,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1587,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1761,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2334,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2508,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2614,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    6,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2788,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3130,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3304,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 3858,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    3,
#|    4
#|   ],
#|   "qubits_triangle_then_triple": [
#|    3,
#|    5,
#|    4,
#|    7
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    0,
#|    1,
#|    2,
#|    8,
#|    9
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "Z",
#|  "row": 2,
#|  "replacement": 4032,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 63,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 237,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 791,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 965,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1307,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1481,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1587,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1761,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2334,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    5,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2508,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2614,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2788,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 3130,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 3304,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 3760,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 3858,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "Z",
#|  "row": 3,
#|  "replacement": 4032,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 63,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 237,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 335,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 413,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 1,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 615,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 693,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 791,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 965,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1131,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1209,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1307,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1481,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1587,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1761,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1859,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 1937,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2158,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2236,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2334,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 2,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2508,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2614,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    7,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2788,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2886,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 2964,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 3130,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 3304,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 2,
#|  "max_degree": 3,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": null,
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": false
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 3402,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": false,
#|  "log_frame": false,
#|  "log_pure": true
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 3480,
#|  "oldspan": true,
#|  "k": 3,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 3,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 3682,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 3858,
#|  "oldspan": true,
#|  "k": 2,
#|  "dx": 3,
#|  "dz": 3,
#|  "hard": 4,
#|  "min_degree": 1,
#|  "max_degree": 4,
#|  "binary_carrier": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "parity_sector": "X"
#|  },
#|  "universal_puncture": {
#|   "parity_rows": [
#|    0,
#|    1,
#|    2
#|   ],
#|   "qubits_triangle_then_triple": [
#|    0,
#|    2,
#|    1,
#|    6
#|   ],
#|   "opposite_rank_on_complement": 5,
#|   "unique_matching_minor_columns": [
#|    3,
#|    4,
#|    5,
#|    8,
#|    10
#|   ],
#|   "parity_sector": "X"
#|  },
#|  "matched": true,
#|  "log_frame": false
#| },
#| {
#|  "side": "Z",
#|  "row": 4,
#|  "replacement": 4032,
#|  "oldspan": false,
#|  "k": 2,
#|  "dx": 2,
#|  "dz": 3,
#|  "hard": 5,
#|  "min_degree": 1,
#|  "max_degree": 4
#| }
#|]
#|
# END MEMBER
# BEGIN MEMBER  mutation_results.json
#|{
#|  "labeled_alternate_six_site_rows_tested": 9230,
#|  "commuting_choices": 310,
#|  "parameters_k_dx_dz": {
#|    "2,2,3": 40,
#|    "2,3,2": 40,
#|    "2,3,3": 150,
#|    "3,2,3": 40,
#|    "3,3,2": 40
#|  },
#|  "distance_three": {
#|    "count": 150,
#|    "outside_original_stabilizer": 80,
#|    "all_sector_degrees_two_or_three": 26,
#|    "matched_cube_root_certificate": 8,
#|    "additional_positive_graph_surplus": 108,
#|    "untouched_by_two_arbitrary_cover_tests": 34,
#|    "unique_matching_puncture_certificates": 124,
#|    "covered_by_any_arbitrary_cover_certificate": 124,
#|    "binary_puncture_certificates": 150
#|  },
#|  "shared_row_distance_three": {
#|    "count": 120,
#|    "outside_original_stabilizer": 64,
#|    "all_sector_degrees_two_or_three": 24,
#|    "matched_cube_root_certificate": 8,
#|    "additional_positive_graph_surplus": 88,
#|    "untouched_by_two_arbitrary_cover_tests": 24,
#|    "unique_matching_puncture_certificates": 96,
#|    "covered_by_any_arbitrary_cover_certificate": 96,
#|    "binary_puncture_certificates": 120
#|  },
#|  "shared_row_outside_and_degrees_two_three": {
#|    "count": 16,
#|    "outside_original_stabilizer": 16,
#|    "all_sector_degrees_two_or_three": 16,
#|    "matched_cube_root_certificate": 0,
#|    "additional_positive_graph_surplus": 0,
#|    "untouched_by_two_arbitrary_cover_tests": 16,
#|    "unique_matching_puncture_certificates": 0,
#|    "covered_by_any_arbitrary_cover_certificate": 0,
#|    "binary_puncture_certificates": 16
#|  },
#|  "chains": {
#|    "63": {
#|      "levels": [
#|        {
#|          "n": 12,
#|          "k": 2,
#|          "sector_distances": [
#|            3,
#|            3
#|          ],
#|          "minimum_counts": {
#|            "X": 8,
#|            "Z": 8
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 30,
#|            "X": 27
#|          }
#|        },
#|        {
#|          "n": 24,
#|          "k": 4,
#|          "sector_distances": [
#|            4,
#|            4
#|          ],
#|          "minimum_counts": {
#|            "X": 6,
#|            "Z": 6
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 126,
#|            "X": 198
#|          }
#|        },
#|        {
#|          "n": 48,
#|          "k": 8,
#|          "sector_distances": [
#|            5,
#|            5
#|          ],
#|          "minimum_counts": {
#|            "X": 4,
#|            "Z": 16
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 406,
#|            "X": 610
#|          }
#|        },
#|        {
#|          "n": 96,
#|          "k": 16,
#|          "sector_distances": [
#|            6,
#|            6
#|          ],
#|          "minimum_counts": {
#|            "X": 32,
#|            "Z": 8
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 1626,
#|            "X": 2306
#|          }
#|        },
#|        {
#|          "n": 192,
#|          "k": 32,
#|          "sector_distances": [
#|            7,
#|            7
#|          ],
#|          "minimum_counts": {
#|            "X": 48,
#|            "Z": 32
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 7818,
#|            "X": 9804
#|          }
#|        }
#|      ],
#|      "endpoint_binary_character_dimension": 34,
#|      "minima_with_one_pairing_valid_for_every_double": {
#|        "X": {
#|          "count": 32,
#|          "first": [
#|            0,
#|            16,
#|            40,
#|            58,
#|            62,
#|            73,
#|            126
#|          ]
#|        },
#|        "Z": {
#|          "count": 0,
#|          "first": null
#|        }
#|      },
#|      "small_endpoint_option_census": {}
#|    },
#|    "791": {
#|      "levels": [
#|        {
#|          "n": 12,
#|          "k": 2,
#|          "sector_distances": [
#|            3,
#|            3
#|          ],
#|          "minimum_counts": {
#|            "X": 8,
#|            "Z": 8
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 29,
#|            "X": 27
#|          }
#|        },
#|        {
#|          "n": 24,
#|          "k": 4,
#|          "sector_distances": [
#|            4,
#|            4
#|          ],
#|          "minimum_counts": {
#|            "X": 6,
#|            "Z": 6
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 170,
#|            "X": 174
#|          }
#|        },
#|        {
#|          "n": 48,
#|          "k": 8,
#|          "sector_distances": [
#|            5,
#|            5
#|          ],
#|          "minimum_counts": {
#|            "X": 8,
#|            "Z": 6
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 584,
#|            "X": 653
#|          }
#|        },
#|        {
#|          "n": 96,
#|          "k": 16,
#|          "sector_distances": [
#|            6,
#|            6
#|          ],
#|          "minimum_counts": {
#|            "X": 32,
#|            "Z": 44
#|          },
#|          "independent_cutoff_nodes": {
#|            "Z": 2162,
#|            "X": 2268
#|          }
#|        }
#|      ],
#|      "endpoint_binary_character_dimension": 5,
#|      "minima_with_one_pairing_valid_for_every_double": {
#|        "X": {
#|          "count": 0,
#|          "first": null
#|        },
#|        "Z": {
#|          "count": 4,
#|          "first": [
#|            8,
#|            17,
#|            36,
#|            41,
#|            72,
#|            88
#|          ]
#|        }
#|      },
#|      "small_endpoint_option_census": {
#|        "X": {
#|          "all_nonzero_characters": 31,
#|          "characters_lifting_no_listed_minimum": 2
#|        },
#|        "Z": {
#|          "all_nonzero_characters": 31,
#|          "characters_lifting_no_listed_minimum": 0
#|        }
#|      }
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  physical_192_mask_63.json
#|{"n":192,"k":32,"d_X":7,"d_Z":7,"index_base":0,"X":[[0,32,48,80,96,112],[1,33,49,81,97,113],[2,34,50,82,98,114],[3,35,51,83,99,115],[4,36,52,84,100,116],[5,37,53,85,101,117],[6,38,54,86,102,118],[7,39,55,87,103,119],[8,40,56,88,104,120],[9,41,57,89,105,121],[10,42,58,90,106,122],[11,43,59,91,107,123],[12,44,60,92,108,124],[13,45,61,93,109,125],[14,46,62,94,110,126],[15,47,63,95,111,127],[0,16,40,50,64,84],[1,17,41,51,65,85],[2,18,42,48,66,86],[3,19,43,49,67,87],[4,20,44,54,68,82],[5,21,45,55,69,83],[6,22,46,52,70,80],[7,23,47,53,71,81],[8,24,34,59,72,95],[9,25,35,58,73,94],[10,26,32,57,74,93],[11,27,33,56,75,92],[12,28,38,62,76,88],[13,29,39,63,77,89],[14,30,36,60,78,90],[15,31,37,61,79,91],[16,36,110,128,144,176],[17,37,111,129,145,177],[18,38,108,130,146,178],[19,39,109,131,147,179],[20,34,104,132,148,180],[21,35,105,133,149,181],[22,32,106,134,150,182],[23,33,107,135,151,183],[24,47,102,136,152,184],[25,46,103,137,153,185],[26,45,100,138,154,186],[27,44,101,139,155,187],[28,40,96,140,156,188],[29,41,97,141,157,189],[30,42,98,142,158,190],[31,43,99,143,159,191],[48,66,126,143,160,181],[49,67,127,142,161,180],[50,64,124,141,162,183],[51,65,125,140,163,182],[52,70,121,139,164,177],[53,71,120,138,165,176],[54,68,123,137,166,179],[55,69,122,136,167,178],[56,75,118,135,168,191],[57,74,119,134,169,190],[58,73,116,133,170,189],[59,72,117,132,171,188],[60,78,113,130,172,187],[61,79,112,131,173,186],[62,76,115,128,174,185],[63,77,114,129,175,184],[64,90,122,151,164,184],[65,91,123,150,165,185],[66,88,120,149,166,186],[67,89,121,148,167,187],[68,94,126,147,162,191],[69,95,127,146,163,190],[70,92,124,145,160,189],[71,93,125,144,161,188],[72,81,113,156,174,178],[73,80,112,157,175,179],[74,83,115,158,172,176],[75,82,114,159,173,177],[76,84,116,153,168,181],[77,85,117,152,169,180],[78,86,118,155,170,183],[79,87,119,154,171,182]],"Z":[[0,28,40,48,66,88],[1,29,41,49,67,89],[2,30,42,50,64,90],[3,31,43,51,65,91],[4,27,44,52,70,92],[5,26,45,53,71,93],[6,25,46,54,68,94],[7,24,47,55,69,95],[8,20,34,56,75,82],[9,21,35,57,74,83],[10,22,32,58,73,80],[11,23,33,59,72,81],[12,18,38,60,78,86],[13,19,39,61,79,87],[14,16,36,62,76,84],[15,17,37,63,77,85],[0,16,96,128,156,174],[1,17,97,129,157,175],[2,18,98,130,158,172],[3,19,99,131,159,173],[4,20,100,132,154,171],[5,21,101,133,155,170],[6,22,102,134,152,169],[7,23,103,135,153,168],[8,24,104,136,148,167],[9,25,105,137,149,166],[10,26,106,138,150,165],[11,27,107,139,151,164],[12,28,108,140,146,163],[13,29,109,141,147,162],[14,30,110,142,144,161],[15,31,111,143,145,160],[16,40,104,132,144,188],[17,41,105,133,145,189],[18,42,106,134,146,190],[19,43,107,135,147,191],[20,44,108,130,148,187],[21,45,109,131,149,186],[22,46,110,128,150,185],[23,47,111,129,151,184],[24,34,98,142,152,180],[25,35,99,143,153,181],[26,32,96,140,154,182],[27,33,97,141,155,183],[28,38,102,136,156,178],[29,39,103,137,157,179],[30,36,100,138,158,176],[31,37,101,139,159,177],[48,66,112,131,166,179],[49,67,113,130,167,178],[50,64,114,129,164,177],[51,65,115,128,165,176],[52,70,116,133,160,181],[53,71,117,132,161,180],[54,68,118,135,162,183],[55,69,119,134,163,182],[56,75,120,138,173,186],[57,74,121,139,172,187],[58,73,122,136,175,184],[59,72,123,137,174,185],[60,78,124,141,170,189],[61,79,125,140,171,188],[62,76,126,143,168,191],[63,77,127,142,169,190],[64,84,116,151,170,183],[65,85,117,150,171,182],[66,86,118,149,168,181],[67,87,119,148,169,180],[68,82,114,147,175,179],[69,83,115,146,174,178],[70,80,112,145,173,177],[71,81,113,144,172,176],[72,95,127,156,161,188],[73,94,126,157,160,189],[74,93,125,158,163,190],[75,92,124,159,162,191],[76,88,120,153,165,185],[77,89,121,152,164,184],[78,90,122,155,167,187],[79,91,123,154,166,186]],"logical_witnesses":{"X":[0,16,40,58,62,73,126],"Z":[0,48,66,84,116,133,149]}}
#|
# END MEMBER
# BEGIN MEMBER  physical_96_mask_791.json
#|{"n":96,"k":16,"d_X":6,"d_Z":6,"index_base":0,"X":[[0,16,24,40,48,56],[1,17,25,41,49,57],[2,18,26,42,50,58],[3,19,27,43,51,59],[4,20,28,44,52,60],[5,21,29,45,53,61],[6,22,30,46,54,62],[7,23,31,47,55,63],[0,8,20,32,64,72],[1,9,21,33,65,73],[2,10,22,34,66,74],[3,11,23,35,67,75],[4,12,17,36,68,76],[5,13,16,37,69,77],[6,14,19,38,70,78],[7,15,18,39,71,79],[8,17,54,68,72,88],[9,16,55,69,73,89],[10,19,53,70,74,90],[11,18,52,71,75,91],[12,22,49,65,79,92],[13,23,48,64,78,93],[14,21,51,67,76,94],[15,20,50,66,77,95],[24,39,59,64,80,91],[25,38,58,65,81,90],[26,36,56,66,82,88],[27,37,57,67,83,89],[28,32,62,69,84,93],[29,33,63,68,85,92],[30,34,61,71,86,95],[31,35,60,70,87,94],[32,41,59,79,86,88],[33,40,58,78,87,89],[34,43,56,76,85,90],[35,42,57,77,84,91],[36,46,61,72,81,94],[37,47,60,73,80,95],[38,45,63,74,83,93],[39,44,62,75,82,92]],"Z":[[0,15,20,24,39,44],[1,14,21,25,38,45],[2,12,22,26,36,46],[3,13,23,27,37,47],[4,8,17,28,32,41],[5,9,16,29,33,40],[6,10,19,30,34,43],[7,11,18,31,35,42],[0,9,48,64,73,80],[1,8,49,65,72,81],[2,11,50,66,75,82],[3,10,51,67,74,83],[4,12,52,71,79,86],[5,13,53,70,78,87],[6,14,54,68,76,85],[7,15,55,69,77,84],[8,19,51,70,72,94],[9,18,50,71,73,95],[10,16,48,69,74,93],[11,17,49,68,75,92],[12,21,53,65,76,90],[13,20,52,64,77,91],[14,23,55,67,78,89],[15,22,54,66,79,88],[24,34,56,66,80,95],[25,35,57,67,81,94],[26,33,58,65,82,92],[27,32,59,64,83,93],[28,37,60,69,87,89],[29,36,61,68,86,88],[30,39,62,71,84,91],[31,38,63,70,85,90],[32,46,62,72,82,88],[33,47,63,73,83,89],[34,45,61,74,81,90],[35,44,60,75,80,91],[36,40,56,76,87,94],[37,41,57,77,86,95],[38,42,58,78,84,93],[39,43,59,79,85,92]],"logical_witnesses":{"X":[0,3,20,47,64,83],"Z":[0,36,56,68,72,85]}}
#|
# END MEMBER
# BEGIN MEMBER  raw.py
#|"""Enumerate all six-site measured CSS row changes of one labeled 12-site seed."""
#|import collections, itertools, json
#|from pathlib import Path
#|
#|BASE_X=(237,1859,2886,3480,3760)
#|BASE_Z=(63,1859,2886,3480,3760)
#|ALL=(1<<12)-1
#|SIX=[w for w in range(1<<12) if w.bit_count()==6]
#|ORDER=sorted(range(1,1<<12),key=lambda w:(w.bit_count(),w))
#|def bits(w):
#|    return [i for i in range(w.bit_length()) if w&(1<<i)]
#|def span(rows):
#|    sp={0}
#|    for r in rows:sp|={v^r for v in sp}
#|    return sp
#|def dsector(par,stab):
#|    sp=span(stab)
#|    for v in ORDER:
#|        if v not in sp and all((v&r).bit_count()%2==0 for r in par):return v.bit_count(),v
#|
#|def on(rows,q):
#|    return frozenset(i for i,w in enumerate(rows) if w&(1<<q))
#|
#|def full_puncture_carrier(parity,opposite,require_unit=False):
#|    incident=[on(parity,q) for q in range(12)]
#|    for u,v,w in itertools.combinations(range(5),3):
#|        check_sets=((u,v),(u,w),(v,w),(u,v,w))
#|        choices=[[q for q,h in enumerate(incident) if h==set(need)] for need in check_sets]
#|        for qubits in itertools.product(*choices):
#|            mask=sum(1<<q for q in qubits)
#|            if len(span([r&~mask for r in opposite]))!=32:continue
#|            result={'parity_rows':[u,v,w],'qubits_triangle_then_triple':list(qubits),
#|                    'opposite_rank_on_complement':5}
#|            if require_unit:
#|                outside=[q for q in range(12) if not mask&(1<<q)]
#|                minor=next((cols for cols in itertools.combinations(outside,5) if any_per(opposite,cols)==1),None)
#|                if minor is None:continue
#|                result['unique_matching_minor_columns']=list(minor)
#|            return result
#|    return None
#|def any_per(rows,cols):
#|    return sum(all(rows[i]&(1<<c) for i,c in enumerate(p)) for p in itertools.permutations(cols))
#|def supportcap(opp,Q):
#|    comp=sorted(set(range(12))-Q)
#|    for R in itertools.combinations(range(5),4):
#|        for C in itertools.combinations(comp,4):
#|            if any_per([opp[i] for i in R],C)!=1:continue
#|            for e in sorted(set(comp)-set(C)):
#|                if any_per(opp,(*C,e))%2:return True
#|    return False
#|
#|def triangle_pattern(p,s):
#|    # Pure syndrome carrier p with a two-edge forest, a closing link and a triple.
#|    P=[on(p,i) for i in range(12)]
#|    S=[on(s,i) for i in range(12)]
#|    for pc in range(5):
#|        for v1,v2 in itertools.combinations(set(range(5))-{pc},2):
#|            a0=[i for i in range(12) if P[i]=={pc,v1}]
#|            a1=[i for i in range(12) if P[i]=={pc,v2}]
#|            link=[i for i in range(12) if P[i]=={v1,v2}]
#|            high=[i for i in range(12) if P[i]=={pc,v1,v2}]
#|            for u,v,h,g in itertools.product(a0,a1,link,high):
#|                Q={u,v,h,g}
#|                for sc in range(5):
#|                    if bits(s[sc]&p[v1])!=sorted((u,h)) or bits(s[sc]&p[v2])!=sorted((v,h)):continue
#|                    overlap=set(bits(s[sc]&p[pc]))
#|                    if len(overlap)!=4 or not {u,v}<=overlap:continue
#|                    b0,b1=sorted(overlap-{u,v})
#|                    if len(S[b0])!=2 or len(S[b1])!=2:continue
#|                    end0,=S[b0]-{sc};end1,=S[b1]-{sc}
#|                    if end0==end1:continue
#|                    for b in range(12):
#|                        if S[b]!={end0,end1}:continue
#|                        if bits(s[end0]&p[pc])!=sorted((b0,b)) or bits(s[end1]&p[pc])!=sorted((b1,b)):continue
#|                        B={b0,b1,b}
#|                        if B&Q:continue
#|                        remaining=sorted(set(range(5))-{pc,v1,v2})
#|                        if not any(any_per([p[i] for i in remaining],cols)==1
#|                                   for cols in itertools.combinations(set(range(12))-Q-B,2)):continue
#|                        if not supportcap(s,Q):continue
#|                        return {'region':sorted(Q),'dual_cycle':sorted(B),'centers':[pc,sc]}
#|    return None
#|
#|def pure_bound(p,s,k):
#|    # For any subset L of a fixed low-degree graph, ker dimension minus an
#|    # upper bound on stabilizers supported there from an opposite unit minor.
#|    low=[i for i in range(12) if len(on(p,i))<=2]
#|    good=[]
#|    for mask in range(1,1<<len(low)):
#|        L={low[i]for i in bits(mask)};t=len(set().union(*(on(p,i)for i in L)))
#|        need=5+t-len(L)
#|        if need>=5 or need>12-len(L): continue
#|        comp=sorted(set(range(12))-L)
#|        # r > need. An invertible unique matching plus a bordered nonzero
#|        # odd coefficient gives a strictly positive rank excess for every lift.
#|        for R in itertools.combinations(range(5),need+1):
#|            if any(any_per([s[i]for i in R],C)==1 for C in itertools.combinations(comp,need+1)):
#|                return True
#|        if need>=1:
#|            for R in itertools.combinations(range(5),need):
#|                for C in itertools.combinations(comp,need):
#|                    if any_per([s[i]for i in R],C)!=1:continue
#|                    if any(any_per([s[i] for i in (*R,r)],(*C,c))%2
#|                           for r in set(range(5))-set(R) for c in set(comp)-set(C)):
#|                        return True
#|    return False
#|
#|def records():
#|    raw=[]
#|    for side,base,opp in [('X',BASE_X,BASE_Z),('Z',BASE_Z,BASE_X)]:
#|        oldspan=span(base)
#|        for i in range(5):
#|            for w in SIX:
#|                if w==base[i] or any((r&w).bit_count()&1 for r in opp):continue
#|                new=base[:i]+(w,)+base[i+1:];X,Z=(new,opp)if side=='X'else(opp,new)
#|                k=12-(len(span(X)).bit_length()-1)-(len(span(Z)).bit_length()-1)
#|                dx,wx=dsector(Z,X);dz,wz=dsector(X,Z)
#|                degrees=[[len(on(rows,q))for q in range(12)] for rows in (X,Z)]
#|                hard=sum(min(a,b)>2 for a,b in zip(*degrees))
#|                d={'side':side,'row':i,'replacement':w,'oldspan':w in oldspan,'k':k,
#|                   'dx':dx,'dz':dz,'hard':hard,'min_degree':min(map(min,degrees)),
#|                   'max_degree':max(map(max,degrees))}
#|                if min(dx,dz)>=3:
#|                    carrier=full_puncture_carrier(X,Z)
#|                    if carrier: carrier['parity_sector']='X'
#|                    else:
#|                        carrier=full_puncture_carrier(Z,X)
#|                        if carrier: carrier['parity_sector']='Z'
#|                    d['binary_carrier']=carrier
#|                    all_cover=full_puncture_carrier(X,Z,True)
#|                    if all_cover:all_cover['parity_sector']='X'
#|                    else:
#|                        all_cover=full_puncture_carrier(Z,X,True)
#|                        if all_cover:all_cover['parity_sector']='Z'
#|                    d['universal_puncture']=all_cover
#|                    d['matched']=bool(triangle_pattern(X,Z) or triangle_pattern(Z,X))
#|                    d['log_frame']=hard<k
#|                    if not d['matched'] and not d['log_frame']:
#|                        d['log_pure']=pure_bound(X,Z,k) or pure_bound(Z,X,k)
#|                raw.append(d)
#|    return raw
#|
#|def main():
#|    vals=records()
#|    print(len(vals),collections.Counter((r['k'],r['dx'],r['dz'])for r in vals),flush=True)
#|    keep=[r for r in vals if min(r['dx'],r['dz'])>=3]
#|    for rr in (keep,[r for r in keep if r['row']],[r for r in keep if r['min_degree']>=2]):
#|        print(len(rr),collections.Counter((v['oldspan'],v['matched'],v['log_frame'],v.get('log_pure'))for v in rr),flush=True)
#|    candidates=[v for v in keep if not(v['matched'] or v['log_frame'] or v.get('log_pure'))]
#|    print('survivors',len(candidates),candidates[:8],flush=True)
#|    Path('mutation_records.json').write_text(json.dumps(vals,indent=1)+'\n')
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  verify_mutations.py
#|"""Replay the six-site mutation census and two finite chains. Python 3.10+, C++17."""
#|import argparse
#|import json
#|import subprocess
#|import tempfile
#|from collections import Counter
#|from pathlib import Path
#|from covers import BASE_X,BASE_Z,bits,basis,residue,native,character_space,double,liftability
#|from raw import records
#|HERE=Path(__file__).resolve().parent
#|
#|def compile_tool(name,work):
#|    target=work/name
#|    subprocess.run(['c++','-std=c++17','-O2',str(HERE/(name+'.cpp')),'-o',str(target)],check=True)
#|    return target
#|
#|def physical(xs,zs,n):
#|    assert all(w.bit_count()==6 for w in xs+zs)
#|    assert all((x&z).bit_count()%2==0 for x in xs for z in zs)
#|    par=list(range(n))
#|    def root(i):
#|        while par[i]!=i:
#|            par[i]=par[par[i]];i=par[i]
#|        return i
#|    for w in xs+zs:
#|        q,*sites=bits(w)
#|        for s in sites:par[root(s)]=root(q)
#|    assert len({root(i)for i in range(n)})==1
#|    return n-len(basis(xs))-len(basis(zs))
#|
#|def unrestricted(xs,zs,n,cap,program):
#|    data=f'{n} 1 {len(xs)} {len(zs)} {cap}\n'+''.join('6 '+' '.join(map(str,bits(r)))+'\n'for r in xs+zs)
#|    out=subprocess.run([program],input=data,text=True,capture_output=True,check=True)
#|    lines=[list(map(int,row.split()))for row in out.stdout.splitlines()]
#|    return {s:{'nodes':row[0],'word':row[2:]} for s,row in zip(('Z','X'),lines)}
#|
#|def replay(seed,check,other):
#|    hist=seed['chain'];i=seed['mutated_X_row'];w=seed['row_mask']
#|    xs=BASE_X[:i]+(w,)+BASE_X[i+1:];zs=BASE_Z
#|    details=[]
#|    for level,rec in enumerate(hist):
#|        n,d=rec['n'],rec['d']
#|        if level:
#|            lab,h=character_space(xs,zs,n//2)
#|            assert h==rec['character_dimension']
#|            xs,zs=double(xs,zs,lab,rec['character'])
#|        k=physical(xs,zs,n);assert k==rec['k']
#|        lower=unrestricted(xs,zs,n,d-1,other)
#|        assert all(not v['word'] for v in lower.values())
#|        upper=unrestricted(xs,zs,n,d,other)
#|        assert all(len(v['word'])==d for v in upper.values())
#|        allwords=native(xs,zs,n,d,True,check)
#|        for side,par,st in [('X',zs,xs),('Z',xs,zs)]:
#|            true=allwords[side]
#|            assert all(len(v)==d for v in true) and len(true)==len(set(true))
#|            assert tuple(rec['smallest_witnesses'][side])in true and tuple(sorted(upper[side]['word']))in true
#|            assert all(not any((p&sum(1<<q for q in seq)).bit_count()&1 for p in par) and
#|                       residue(sum(1<<q for q in seq),basis(st)) for seq in true)
#|        details.append({'n':n,'k':k,'sector_distances':[d,d], 'minimum_counts':{s:len(v)for s,v in allwords.items()},
#|                        'independent_cutoff_nodes':{s:v['nodes']for s,v in lower.items()}})
#|    labs,h=character_space(xs,zs,n)
#|    universal={}
#|    restrict={}
#|    for side,par,off in [('X',zs,len(xs)),('Z',xs,0)]:
#|        found=[];terms=set()
#|        for seq in allwords[side]:
#|            rules=liftability(seq,par,off,labs);terms.update(rules)
#|            if () in rules:found.append(seq)
#|        universal[side]={'count':len(found),'first':list(found[0])if found else None}
#|        if h<=16:
#|            misses=sum(all(any((a&k).bit_count()&1 for a in con)for con in terms) for k in range(1,1<<h))
#|            restrict[side]={'all_nonzero_characters':(1<<h)-1,'characters_lifting_no_listed_minimum':misses}
#|    sparse={'n':n,'k':details[-1]['k'],'d_X':d,'d_Z':d,'index_base':0,'X':[bits(r)for r in xs],'Z':[bits(r)for r in zs],
#|            'logical_witnesses':rec['smallest_witnesses']}
#|    return {'levels':details,'endpoint_binary_character_dimension':h,
#|            'minima_with_one_pairing_valid_for_every_double':universal,
#|            'small_endpoint_option_census':restrict},sparse
#|
#|def report(write):
#|    rec=records()
#|    if write:
#|        (HERE/'mutation_records.json').write_text(json.dumps(rec,indent=1)+'\n')
#|    else:
#|        assert rec==json.loads((HERE/'mutation_records.json').read_text())
#|    accepted=[r for r in rec if min(r['dx'],r['dz'])>=3]
#|    assert len(rec)==310 and len(accepted)==150 and all(r['binary_carrier']for r in accepted)
#|    def stat(vv):
#|        return {'count':len(vv),'outside_original_stabilizer':sum(not r['oldspan']for r in vv),
#|                'all_sector_degrees_two_or_three':sum(r['min_degree']==2 and r['max_degree']==3 for r in vv),
#|                'matched_cube_root_certificate':sum(r['matched']for r in vv),
#|                'additional_positive_graph_surplus':sum(v.get('log_pure',False)for v in vv),
#|                'untouched_by_two_arbitrary_cover_tests':sum(not(v['matched']or v.get('log_pure')or v['log_frame'])for v in vv),
#|                'unique_matching_puncture_certificates':sum(bool(v['universal_puncture'])for v in vv),
#|                'covered_by_any_arbitrary_cover_certificate':sum(bool(v['matched']or v.get('log_pure')or v['log_frame']or v['universal_puncture'])for v in vv),
#|                'binary_puncture_certificates':sum(bool(v['binary_carrier'])for v in vv)}
#|    ans={'labeled_alternate_six_site_rows_tested':9230,'commuting_choices':len(rec),
#|        'parameters_k_dx_dz':{','.join(map(str,k)):v for k,v in sorted(Counter((x['k'],x['dx'],x['dz'])for x in rec).items())},
#|        'distance_three':stat(accepted),'shared_row_distance_three':stat([r for r in accepted if r['row']>0]),
#|        'shared_row_outside_and_degrees_two_three':stat([r for r in accepted if r['row']>0 and not r['oldspan'] and r['min_degree']==2]),
#|        'chains':{}}
#|    with tempfile.TemporaryDirectory() as tmp:
#|        primary=compile_tool('distance',Path(tmp));independent=compile_tool('independent_distance',Path(tmp))
#|        for w in (63,791):
#|            dat=json.loads((HERE/f'chain_1_{w}.json').read_text())
#|            result,sparse=replay(dat,primary,independent)
#|            ans['chains'][str(w)]=result
#|            path=HERE/f'physical_{sparse["n"]}_mask_{w}.json'
#|            if write:path.write_text(json.dumps(sparse,separators=(',',':'))+'\n')
#|            else:assert sparse==json.loads(path.read_text())
#|    path=HERE/'mutation_results.json'
#|    if write:path.write_text(json.dumps(ans,indent=2)+'\n')
#|    else:assert ans==json.loads(path.read_text())
#|    print(json.dumps(ans,indent=2))
#|
#|if __name__=='__main__':
#|    ap=argparse.ArgumentParser();ap.add_argument('--record',action='store_true')
#|    report(ap.parse_args().record)
#|
# END MEMBER

# BEGIN MEMBER  ALL_SINGLE_ROW_SUBSTITUTIONS.md
#|# Every commuting weight-six single-row substitution of the figure-eight seed
#|
#|Of the 9,230 replacements of one measured weight-six row by a different weight-six row of the 12-qubit CSS presentation specified in `RECIPROCAL_CARRIERS.md`, exactly 310 commute. Every compatible finite cover of every one of those 310 has distance at most \(C N^{1/3}\log(2N)\). For 276 the stronger bound is \(C\log(2N)\), and their logical multiplicity and resistance to sparse local changes admit stronger statements below. Here \(N=12m\), and the cover may use arbitrary independent incidence matchings as long as the two lifted sectors commute.
#|
#|| Base parameters \((K,d_X,d_Z)\) | Positive graph surplus | Full complement after the graph test | Reciprocal carriers after the graph test |
#||---|---:|---:|---:|
#|| \((2,3,3)\) | 116 | 8 | 26 |
#|| \((2,2,3)\) | 40 | 0 | 0 |
#|| \((2,3,2)\) | 40 | 0 | 0 |
#|| \((3,2,3)\) | 40 | 0 | 0 |
#|| \((3,3,2)\) | 40 | 0 | 0 |
#|| **Total** | **276** | **8** | **26** |
#|
#|The categories assign a seed to its first successful test, starting with the graph. Among the 150 seeds with both distances three, 124 independently pass the full-complement test, including the 116 graph cases. The 26 reciprocal cases give the remaining unrestricted-cover extension. The enumeration treats measured row slots and qubit labels as fixed. The two unmodified sector matrices also obey the reciprocal-carrier theorem.
#|
#|## Graph witness and rank margin
#|
#|In the chosen syndrome sector, take a set \(L\) of data types, each meeting either one or two check types in that sector. Let \(t\) count the distinct syndrome row types touched by \(L\), and put \(g=|L|-t\). Every chosen witness has \(g>0\). In the opposite sector, the complementary columns outside \(L\) have a certified physical rank of at least \((5-g+1/p)m\), with \(p\in\{1,3,5\}\). The verifier checks a \((6-g)\)-row minor with one or \(p\) matchings. In the odd nonunit case a specified subminor of size \(5-g\) has exactly one matching. As in the reciprocal-carrier proof, its invertible core leaves a Schur complement that is the binary sum of \(p\) permutation matrices. Each of its columns is nonzero and each row has weight at most \(p\), implying rank at least \(m/p\). A unit minor has full lifted rank. Among the 276 selected witnesses the denominators 1, 3 and 5 occur 64, 98 and 114 times. Thus the subspace of opposite-sector stabilizers supported in \(L\) has dimension at most \((g-1/p)m\).
#|
#|Use checks in the \(t\) touched fibers as graph vertices, together with one virtual vertex. Every lifted data site in \(L\) is an edge between its two incident checks, or from its only incident check to the virtual vertex. The resulting graph has \(|L|m\) edges and \(tm+1\) vertices, including the virtual vertex even if isolated. A cycle has even syndrome on each physical row and hence is a pure zero-syndrome word. The additional evenness at the virtual vertex is allowed. The edge count exceeds the vertex count by \(gm-1\).
#|
#|Let \(U\) be an arbitrary set of at most \(m/40\) forbidden physical sites. Remove its edges from this graph. While the edge count exceeds the vertex count by at least \(m/40\), the average degree exceeds two by a constant independent of \(m\), since the number of vertices is at most \(5m+1\). Parallel edges already give a two-edge cycle. In a simple graph the irregular Moore bound supplies a cycle of length \(O(\log(2m))\). Select that cycle and delete just one of its edges. The recorded words are independent since each pivot edge is absent from every later word. Up to integer rounding this gives at least \(gm-m/20-O(1)\) independent physical words disjoint from \(U\). Quotienting by the stabilizers supported in \(L\) leaves at least \((1/p-1/20)m-O(1)\ge 3m/20-O(1)\) independent pure logical classes. Each has a physical representative of logarithmic weight. This uses Alon, Hoory and Linial, Theorem 1. [The Moore Bound for Irregular Graphs](https://doi.org/10.1007/s003730200002)
#|
#|## Consequence for bounded-weight replacements
#|
#|For these 276 presentations, consider new stabilizers generated on the same qubits by checks of weight at most six. If the rank of the new directions modulo the old stabilizer space is at most \(m/240\), a basis of their measured representatives touches at most \(m/40\) physical sites. Apply the graph result with those forbidden sites. Its independent old logicals all commute with the new stabilizers, and the dimension of the part that can become a new stabilizer is at most \(m/240\), by the quotient injection in `BOUNDED_WEIGHT_REPAIRS.md`. A logarithmic-weight logical therefore survives for all sufficiently large \(m\). To attain superlogarithmic distance the replacement needs \(\Omega(m)\) independent new directions. The 34 other cases obey the general bound of \(\Omega(m^{3/4}/\sqrt{\log(2m)})\) independent bounded-weight new directions for square-root distance.
#|
#|Run `python3 verify_all_substitutions.py --full` to regenerate the 310 certificates in `all_substitution_certificates.json`. It requires Python 3.10 or newer and its companion `verify_reciprocal.py`. The exact finite census and the dimension and routing arguments concern these presentations and their compatible covers. The general PHYS-0001 construction and circuit-noise threshold remain open.
# END MEMBER

# BEGIN MEMBER  RECIPROCAL_CARRIERS.md
#|# A distance ceiling for every compatible cover of 150 figure-eight presentations
#|
#|Let the five original X row masks be (237, 1859, 2886, 3480, 3760) and the five original Z masks be (63, 1859, 2886, 3480, 3760). Bit zero is qubit zero. Replace one measured row by a different row of weight six, keeping every other row and all 12 data labels fixed. Out of the 9,230 labeled substitutions, 310 commute and exactly 150 have base parameters [[12,2,3]]. All 150 and the unchanged seed satisfy the following theorem.
#|
#|**Theorem.** Replace each incidence in both check matrices by an arbitrary perfect matching of its two fibers of size \(m\). Assume the resulting binary CSS checks commute. For all sufficiently large \(m\), one of the two pure Pauli sectors contains at least \(c m^{2/3}\) linearly independent logical classes, each represented by an operator of weight at most \(C m^{1/3}\log(2m)\), for absolute positive constants \(c,C\). In particular the minimum distance is \(O(N^{1/3}\log(2N))\) for \(N=12m\). Connectedness, regularity of the cover and independence of the lifted rows are unnecessary. The obstructed sector can depend on the actual cover. The scope is the original seed and these specified 150 mutations.
#|
#|## Local incidence conditions
#|
#|A carrier in a parity sector consists of three distinct measured row types \(u,v,w\) and four data types. Their entire incidences in that sector are the three pairs \(uv,uw,vw\) and the triple \(uvw\), respectively. Write \(T\) for the three pair types and \(Q\) for all four. When a collection of base types occurs in a statement about a cover, use all their lifted sites. A zero-syndrome word for X parity represents a pure Z operator, and the sector-reversed convention is identical.
#|
#|The finite verifier finds the following certificates. The full output records every selected qubit type and minor. A matching count always means the ordinary nonnegative integer count in the specified base square submatrix.
#|
#|| Number of labeled mutations | Finite witness |
#||---:|---|
#|| 124 | Some carrier has a square five-row minor on the opposite matrix outside \(Q\) with one perfect matching. |
#|| 26 | There are carriers \(a,b\) in opposite parity sectors with both conditions of the next paragraph in both directions. |
#|
#|First, \(T_b\) avoids \(Q_a\), and the two rows in sector \(a\) outside its carrier triple have a two-column minor with one matching outside \(Q_a\cup T_b\). Second, the five rows in the opposite matrix have a five-column minor outside \(Q_a\) with exactly three matchings, containing a specified four-by-four subminor with one matching. Interchanging \(a,b\) gives the other two certificates. The unchanged seed also satisfies these reciprocal conditions.
#|
#|For example, in the mutation replacing X0 by 63, the matrices downstairs coincide. Choose X-parity triangle types \((0,2,6)\) with high type 1, and Z-parity triangle types \((3,5,7)\) with high type 4. The remaining two X rows can use columns \((4,8)\), and the remaining two Z rows can use \((1,10)\). The five-column opposite minors are \((3,4,5,8,10)\), bordered at row 0/column 3, and \((0,1,2,8,9)\), bordered at row 0/column 0, respectively. The argument below still works when a lifted complement loses full rank.
#|
#|## The rank of regional stabilizers
#|
#|Place the matching of a base minor with a single matching on its diagonal. The off-diagonal incidence graph of matched pairs is acyclic. A topological ordering therefore puts the remaining nonzero blocks strictly on one side of the diagonal. The lifted square minor is invertible. Every diagonal block is a permutation matrix. Thus in the 124 full-complement cases there is no nonzero opposite-sector stabilizer supported in \(Q\).
#|
#|For each of the 26 other cases use its bordered minor. Its four-by-four lifted core is invertible. Eliminate the four core variables to obtain a single block \(R\) of size \(m\). This block is a binary sum of exactly three permutation matrices, allowing coincidences. To see the term count without a determinant of noncommuting blocks, first normalize the core diagonal to identities, so its strictly triangular off-diagonal part \(L\) has \(L^4=0\). The inverse core is \(I+L+L^2+L^3\). Terms of the Schur complement are in bijection with directed paths from the border through distinct matched pairs back to the border, including the direct border edge when present. Adding a path to the core matching gives a perfect matching of the full five-by-five minor. Conversely each full matching differs from the core only along such a path. An extra alternating cycle would contradict uniqueness of the core matching. Every term along a path is a product of invertible permutation transports, hence a permutation matrix.
#|
#|Each column of \(R\) is nonzero by odd parity and each row has weight at most three. A row-space basis must cover all \(m\) positions, so \(\operatorname{rank}R\ge \lceil m/3\rceil\). The rank of the five-row lift on the puncture is at least \(4m+\lceil m/3\rceil\). Consequently the vector space of opposite-sector stabilizers supported in \(Q\) has dimension at most \(\lfloor 2m/3\rfloor\). Dependence of measured rows could only decrease the dimension of this image.
#|
#|## Comparing two cycle counts
#|
#|In each carrier the two pair types \(uv,uw\) form a forest of \(m\) stars with centers the \(u\) sheets. Contract the forest. The \(vw\) columns form a permutation graph on the centers. A length-\(j\) cycle lifts to a nonzero word of weight \(3j\) on \(T\). Different cycles have disjoint supports and give independent zero-syndrome words. Let \(c_a\) be the number of cycles for carrier \(a\). Let \(W_a\) be the binary matrix of its \(m\) high columns after collapsing all centers in each cycle to a single row. Each column starts with three occurrences, with repeated occurrences canceled mod two.
#|
#|The left nullity on the \(3m\) rows of the carrier parity matrix restricted to \(Q_a\) is exactly \(c_a-\operatorname{rank}W_a\). Indeed the forest columns have rank \(2m\). After contracting these, the permutation graph has rank \(m-c_a\). Its quotient keeps one parity bit for each cycle, leaving rank \(\operatorname{rank}W_a\) from the high type.
#|
#|Take a cutoff \(r\ge1\), let \(h=\lceil m/r\rceil\), and call cycles of length at most \(r\) short. In the reciprocal case use as \(a\) the entire carrier with fewer cycles, so \(c_a\le c_b\). Write \(c_{b,s}\) for the number of short cycles of \(b\), and let \(t_b\) be the dimension of their span modulo the stabilizers in their Pauli sector. Their span contains \(c_{b,s}-t_b\) independent stabilizers supported in \(T_b\).
#|
#|Every stabilizer supported on \(T_b\) comes from the row coefficients in sector \(a\). Its three carrier-row fibers must give zero on \(Q_a\), since \(Q_a\) avoids \(T_b\) and the other two row types do not meet \(Q_a\). Once those three coefficient arrays are fixed, the two remaining arrays are uniquely determined by the two-column minor outside \(Q_a\cup T_b\). The dimension of this coefficient space, and hence of its image, is at most \(c_a-\operatorname{rank}W_a\). Therefore
#|\[
#| \operatorname{rank}W_a
#| \le c_a-c_{b,s}+t_b
#| \le (c_b-c_{b,s})+t_b
#| \le h+t_b .
#|\]
#|Only the chosen ordering of the two counts was used. The two cycle lengths and even the numbers of cycles can differ.
#|
#|If \(t_b\ge h\), some \(h\) individual short cycles have independent logical classes and disjoint physical representatives of weight at most \(3r\). Otherwise \(\operatorname{rank}W_a\le2h\). For the 124 full-complement cases use their single certified carrier. If it has at least \(h\) short cycles, any \(h\) of them are independent modulo stabilizers by the full complement. Otherwise it has fewer than \(h\) short cycles.
#|
#|## Compressing the high columns
#|
#|Keep every short cycle of the selected carrier as one bin. Split each long cycle into consecutive bins with at most \(r\) centers. There are at most \(m/r+\#\{\text{long cycles}\}\le2h\) long bins. In the reciprocal case keep a basis selected from the actual short-bin rows, and all long-bin rows. The short-bin matrix is a row submatrix of \(W_a\), so the basis size is at most \(2h\). In the full-complement case keep all its fewer than \(h\) short rows. In either case there are at most \(4h\) retained rows. Dropping dependent rows preserves the kernel of the binned syndrome matrix. Since the retained rows are individual original rows, each column has weight at most three.
#|
#|Append three fresh dummy vertices and pad each column to a triple using the first available dummy vertices. An even set of padded triples has zero syndrome on every retained row and hence every bin. Repeated triples give a two-column dependence. Otherwise the resulting hypergraph is simple.
#|
#|Use Bandeira, Kunisky, Nizić-Nikolac, Pesenti and Wang, Theorem 1.2 in version 2 of *The Hypergraph Moore Bound*, with uniformity three and parameter \(\rho=1\). On \(b\) vertices, \(C_0 b^{3/2}\) distinct triples suffice for a nonempty even set of at most \(C_1\log(2b)\) edges. Choose \(r=\lceil A m^{1/3}\rceil\) for a sufficiently large fixed \(A\). Since \(b\le4h+3\), the density threshold is at most \(m/6\) for all sufficiently large \(m\). [Version 2, theorem on page 1 and odd-uniform proof in section 3](https://arxiv.org/abs/2607.14068v2) · [Authors’ full text, PDF mirror](https://pdfs.assets.alphaxiv.org/2607.14068v2.pdf)
#|
#|For each such even set of \(t\) high sites, even parity holds inside each original bin. Pair odd centers inside each bin and join each pair by a path within the bin along the triangle permutation cycle. This adds at most \(3rt\) closing-edge sites. Now undo the star contractions by adding forest edges to clear the two leaf syndromes of each affected high or closing-edge site. At most \(2(t+3rt)\) forest sites suffice. The physical word has zero syndrome, its high sites are precisely the original \(t\), and its weight is at most \(3(1+3r)t\).
#|
#|Find one even set among the remaining high columns and delete a single pivot column in that set. Continue while more than \(\lfloor m/6\rfloor\) remain. Every recorded physical word contains its pivot, which is absent from all later words. The resulting at least \(m-\lfloor m/6\rfloor\) physical zero-syndrome words are independent. Their support is inside \(Q_a\), whose stabilizer dimension is at most \(\lfloor2m/3\rfloor\). Their logical images therefore have dimension at least \(m/6\). A subset of the actual words gives independent logical representatives, each of weight \(O(r\log(2m))\). The other branch supplied \(h=\Omega(m^{2/3})\) independent short-cycle representatives. This proves the theorem. The published Hsieh, Kothari and Mohanty theorem gives the independent fallback \(D=O(m^{1/3}[\log(2m)]^{5/3})\) with \(\Omega(m^{2/3}/[\log(2m)]^{2/3})\) such logical directions by setting \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\). [Theorems 1.2 and 3.1](https://arxiv.org/pdf/2207.10850)
#|
#|## Reproducing the finite part
#|
#|Run `python3 verify_reciprocal.py --full` with Python 3.10 or newer. It rebuilds all substitutions, checks commutation, both base distances and ranks directly, and searches for the minors from the stated row masks. Its full output is `reciprocal_certificates.json`. The asymptotic step is the argument above. The finite enumeration certifies the base incidence conditions, independently of any sampling of lift matchings.
# END MEMBER

# BEGIN MEMBER  BOUNDED_WEIGHT_REPAIRS.md
#|# How many bounded-weight check directions a square-root repair needs
#|
#|Consider any of the 150 presentations in `RECIPROCAL_CARRIERS.md` or the original figure-eight presentation, and any compatible cover on \(N=12m\) qubits. The following result also allows the replacement to use non-CSS Pauli checks. All stabilizer spaces are taken modulo phase.
#|
#|**Theorem.** Let \(S\) be the lifted stabilizer space and \(S'\) any replacement stabilizer space on the same physical qubits generated by rows of weight at most six. Put \(p=\dim(S'/(S'\cap S))\). For sufficiently small fixed \(\delta>0\), if \(p\le\delta m\), then the replacement has a nontrivial logical operator of weight at most
#|\[
#|  C\left(m^{1/3}+\frac{p^2}{m}\right)\log(2m).
#|\]
#|Consequently a replacement code with distance at least \(d_0\sqrt{m}\), for any fixed \(d_0>0\), requires \(p=\Omega_{d_0}(m^{3/4}/\sqrt{\log(2m)})\). The count measures independent new Pauli directions modulo the old stabilizer space. Removing any number of old generators is allowed. The constants can also accommodate any other fixed upper bound on replacement row weight.
#|
#|## Logical operators avoiding forbidden qubits
#|
#|There are constants \(\varepsilon,C>0\) with the following property. Choose an integer \(s\) with \(\lceil m^{2/3}\rceil\le s\le\varepsilon m\), and any forbidden set \(U\) of at most \(s/4\) physical data sites. In some pure sector at least \(s\) independent original logical classes have representatives disjoint from \(U\), each of weight at most \(C(s^2/m)\log(2m)\).
#|
#|Use \(r=\lceil m/s\rceil\), so \(m/r\le s\). In the reciprocal case pick the carrier with smaller cycle count as in the main theorem. If the dual short cycles have logical rank at least \(2s\), select \(2s\) physically disjoint short-cycle generators with independent logical classes. Each forbidden site hits at most one of them, leaving more than \(s\) of weight at most \(3r\). Otherwise the reciprocal rank bound gives \(\operatorname{rank}W_a\le 3s\). In the full-complement case take the same short-cycle branch if there are at least \(2s\) short cycles and otherwise keep the fewer than \(2s\) short-bin rows.
#|
#|Use the uncontracted triangle incidence graph when routing. Every physical low site is an edge between two check vertices, and its components are cycles of length \(3j\) on checks, where \(j\) is the cycle length in the contracted graph. Keep each short cycle as one bin and split every long cycle into connected intervals with at most \(3r\) check vertices. At most \(2s\) long bins suffice. In the reciprocal case the short-bin matrix is a submatrix of \(W_a\), as aggregation over whole physical check cycles agrees with aggregation over contracted cycles. Thus the full set of bin parity rows on high sites has rank at most \(5s\) in both cases.
#|
#|Delete the low edges that belong to \(U\) from within their bins. Taking connected components in each bin increases the total number of parts by at most \(|U|\). The old parity row on each bin is the sum of the rows on its parts. It follows that the rank of the required row set increases by at most \(|U|\), even when the original rows already had dependencies. Delete all forbidden high columns. Select a row basis consisting of actual refined-bin rows. This gives at most \(5s+|U|\) constraints, each column having weight at most three. Every remaining connected fragment has diameter at most \(3r\) and all its internal edges are permitted.
#|
#|Pad the columns to triples on three extra dummy vertices and add isolated vertices up to exactly \(b_0=6s+3\). Choose
#|\[
#| \rho=\max\{1,\lceil K b_0^3/m^2\rceil\},
#| \qquad K\ge(6c_3)^2 ,
#|\]
#|where \(c_3\) is the constant in Theorem 1.2 of Bandeira et al. Choose \(\varepsilon\) sufficiently small that \(\rho\le b_0\) for all sufficiently large \(m\). With \(k=3\), the theorem requires \(c_3 b_0^{3/2}/\sqrt{\rho}\le m/6\) distinct triples. A repeated triple gives a two-column dependency directly. Each application to the surviving columns finds an even set of \(O(\rho\log(2b_0))\) high sites. Pairing the odd high-site endpoints inside each fragment and connecting them by paths there gives a physical zero-syndrome word of weight \(O(r\rho\log(2m))\), wholly disjoint from \(U\). Since \(s\ge m^{2/3}\), \(r\rho=O(s^2/m)\). [Full parameterized theorem, version 2, page 1](https://arxiv.org/abs/2607.14068v2) · [Authors’ full text, PDF mirror](https://pdfs.assets.alphaxiv.org/2607.14068v2.pdf)
#|
#|Delete a distinct pivot high site after each even set is recorded. Starting with at least \(m-|U|\) available high sites, this produces at least \(m-|U|-\lfloor m/6\rfloor\) independent physical words. The unchanged regional bound from the main theorem shows that at most \(\lfloor 2m/3\rfloor\) dimensions are trivial in the old code. The dimension of their logical images is therefore at least \(m/6-|U|\), which exceeds \(s\) if \(\varepsilon\le1/100\). This proves the avoidance statement.
#|
#|## Replacing the checks
#|
#|Select \(p\) of the actual generators of \(S'\) whose projections form a basis of \(S'/(S'\cap S)\). Their support union \(U\) has size at most \(6p\). Set \(s=\max\{\lceil m^{2/3}\rceil,24p\}\). For sufficiently large \(m\) and \(p\le\varepsilon m/24\) the avoidance statement applies. Every resulting old logical commutes with \(S'\cap S\), and its support avoids every one of the selected new generators. It therefore commutes with all of \(S'\).
#|
#|The span \(L\) of the selected physical logical representatives has \(L\cap S=0\), since their old logical classes are independent. The map \(L\cap S'\to S'/(S'\cap S)\) is injective. Hence at most \(p\) dimensions of \(L\) can become new stabilizers, while \(\dim L\ge s>p\). Some individual representative gives a new logical. Substituting \(s\) into its weight bound proves the theorem when \(p\le\varepsilon m/24\). For larger \(p\) the stated necessary lower bound follows directly from the size of \(p\). This argument treats adversarial generator replacements and uses no noise model.
#|
#|
#|## Physical checks
#|
#|Run `python3 verify_avoidance.py` with Python 3.10 or newer. The built-in commuting 36-qubit example has two independent regional stabilizers on each selected orientation, attaining the regional dimension cap. The program checks every forbidden set of zero, one or two physical sites, all three cycle cutoffs, and both parity orientations. The 4,002 resulting cases gave 7,302 routed physical kernel-basis words. Every recorded word avoided the forbidden sites and had zero physical syndrome. More than one case can yield the same physical word.
#|
#|Optional `--cover` arguments accept type-major physical matrices with X and Z row lists. The recorded 96- and 192-qubit cases each use 129 deterministically chosen forbidden sets. In the 96-qubit example the two reciprocal triangle spectra are a single cycle of length eight and two cycles of length four. The rank comparison holds on that cover despite the different spectra. Across the three covers, the verifier checked 6,840 choices of orientation, cutoff and forbidden set, and 17,389 physical kernel-basis words with multiplicity. The finite checks exercise routing and rank identities. The asymptotic bounds follow from the preceding proof.
# END MEMBER

# BEGIN MEMBER  verify_all_substitutions.py
#|"""Check low-incidence graph certificates for all commuting substitutions.
#|
#|Python 3.10+, standard library only. Reads no inputs. With --full also prints
#|the 310 finite witnesses chosen by prioritizing low-incidence graphs.
#|"""
#|import argparse
#|import json
#|from collections import Counter
#|from itertools import combinations
#|
#|from verify_reciprocal import (QUBITS, ROWS, X, Z, certify, distance_through_three,
#|                               mask, matchings, span)
#|
#|
#|def find_graph(checks, opposite):
#|    row_neighbors = [tuple(i for i in ROWS if checks[i] >> q & 1) for q in QUBITS]
#|    low = [q for q in QUBITS if 1 <= len(row_neighbors[q]) <= 2]
#|    for size in range(len(low), 0, -1):
#|        for sites in combinations(low, size):
#|            touched = sorted({i for q in sites for i in row_neighbors[q]})
#|            gap = len(sites) - len(touched)
#|            if gap <= 0:
#|                continue
#|            base_rank_needed = len(ROWS) - gap
#|            basic = {"graph_columns": sites, "touched_rows": touched}
#|            if base_rank_needed < 0:
#|                return {**basic, "rank_minor": None, "gap_denominator": 1}
#|            outside = tuple(q for q in QUBITS if q not in sites)
#|            d = base_rank_needed + 1
#|            if d > min(len(ROWS), len(outside)):
#|                continue
#|            best = None
#|            for rr in combinations(ROWS, d):
#|                selected = tuple(opposite[i] for i in rr)
#|                for cc in combinations(outside, d):
#|                    count = matchings(selected, cc)
#|                    if count == 1:
#|                        return {**basic, "rank_minor": {"rows": rr, "columns": cc,
#|                                "perfect_matchings": 1}, "gap_denominator": 1}
#|                    if count % 2 == 0 or best and count >= best["gap_denominator"]:
#|                        continue
#|                    for pivot_row in rr:
#|                        core_rows = tuple(opposite[i] for i in rr if i != pivot_row)
#|                        for pivot_col in cc:
#|                            core_cols = tuple(q for q in cc if q != pivot_col)
#|                            if matchings(core_rows, core_cols) == 1:
#|                                best = {**basic, "rank_minor": {"rows": rr, "columns": cc,
#|                                        "perfect_matchings": count, "border_row": pivot_row,
#|                                        "border_column": pivot_col}, "gap_denominator": count}
#|                                break
#|                        if best and best["gap_denominator"] == count:
#|                            break
#|            if best:
#|                return best
#|    return None
#|
#|
#|def run(full):
#|    all_methods = Counter()
#|    by_parameters = Counter()
#|    denominators = Counter()
#|    non_graph_checks = Counter()
#|    records = []
#|    total = checked = 0
#|    for side, (p, fixed) in enumerate(((X, Z), (Z, X))):
#|        for i in ROWS:
#|            for sites in combinations(QUBITS, 6):
#|                w = mask(sites)
#|                if w == p[i]:
#|                    continue
#|                total += 1
#|                if any((w & row).bit_count() % 2 for row in fixed):
#|                    continue
#|                checked += 1
#|                changed = p[:i] + (w,) + p[i+1:]
#|                H, G = (changed, fixed) if side == 0 else (fixed, changed)
#|                k = 12 - (len(span(H)).bit_length()-1) - (len(span(G)).bit_length()-1)
#|                dx, dz = distance_through_three(G, H), distance_through_three(H, G)
#|                cert = None
#|                for tag, (par, opp) in zip(("X", "Z"), ((H, G), (G, H))):
#|                    g = find_graph(par, opp)
#|                    if g:
#|                        cert = {"method": "graph_surplus", "parity_side": tag, **g}
#|                        denominators[g["gap_denominator"]] += 1
#|                        break
#|                if cert is None:
#|                    cert = certify(H, G)
#|                    non_graph_checks["strong" if min(dx, dz) == 3 else "other"] += 1
#|                all_methods[cert["method"]] += 1
#|                by_parameters[(k, dx, dz, cert["method"])] += 1
#|                if full:
#|                    records.append({"side": ("X", "Z")[side], "position": i, "replacement": w,
#|                                    "base_k_dx_dz": [k, dx, dz], **cert})
#|    assert (total, checked) == (9230, 310)
#|    assert all_methods == {"graph_surplus": 276, "full_complement": 8, "reciprocal": 26}
#|    assert denominators == {1: 64, 3: 98, 5: 114}
#|    assert non_graph_checks == {"strong": 34}
#|    data = {"candidate_substitutions": total, "commuting_substitutions": checked,
#|            "methods_prioritizing_graph": dict(all_methods),
#|            "counts_by_base_parameters_and_method": {str(k): v for k,v in sorted(by_parameters.items())},
#|            "graph_gap_denominators": dict(sorted(denominators.items())),
#|            "non_graph_seed_distances": dict(non_graph_checks)}
#|    if full:
#|        data["certificates"] = records
#|    return data
#|
#|
#|if __name__ == "__main__":
#|    parser = argparse.ArgumentParser(description=__doc__)
#|    parser.add_argument("--full", action="store_true", help="include the 310 finite certificates")
#|    args = parser.parse_args()
#|    print(json.dumps(run(args.full), indent=2))
# END MEMBER

# BEGIN MEMBER  verify_reciprocal.py
#|"""Check all weight-six one-row substitutions of the PHYS-0001 figure-eight seed.
#|
#|Python 3.10+ standard library. No input files. Use --full to print certificates.
#|Qubit and check labels start at zero. Ordinary permanents count matchings, with
#|no cancellation modulo two. All matrix and distance checks downstairs use F_2.
#|"""
#|import argparse
#|import json
#|from collections import Counter
#|from functools import lru_cache
#|from itertools import combinations, product
#|
#|X = (237, 1859, 2886, 3480, 3760)
#|Z = (63, 1859, 2886, 3480, 3760)
#|QUBITS = tuple(range(12))
#|ROWS = tuple(range(5))
#|
#|
#|def mask(labels):
#|    return sum(1 << i for i in labels)
#|
#|
#|def span(rows):
#|    words = {0}
#|    for row in rows:
#|        words |= {w ^ row for w in words}
#|    return words
#|
#|
#|LOW_WORDS = [[mask(cols) for cols in combinations(QUBITS, size)] for size in (1, 2, 3)]
#|
#|
#|def distance_through_three(checks, stabilizers):
#|    trivial = span(stabilizers)
#|    for weight, words in enumerate(LOW_WORDS, start=1):
#|        if any(w not in trivial and all((w & c).bit_count() % 2 == 0 for c in checks)
#|               for w in words):
#|            return weight
#|    return None
#|
#|
#|@lru_cache(maxsize=None)
#|def _matchings(rows, allowed):
#|    if not rows:
#|        return 1
#|    moves = rows[0] & allowed
#|    total = 0
#|    while moves:
#|        bit = moves & -moves
#|        moves ^= bit
#|        total += _matchings(rows[1:], allowed ^ bit)
#|    return total
#|
#|
#|def matchings(rows, columns):
#|    assert len(rows) == len(columns)
#|    return _matchings(tuple(rows), mask(columns))
#|
#|
#|def find_carriers(rows):
#|    signatures = [tuple(i for i in ROWS if rows[i] >> q & 1) for q in QUBITS]
#|    for a, b, c in combinations(ROWS, 3):
#|        wanted = ((a, b), (a, c), (b, c), (a, b, c))
#|        choices = [[q for q in QUBITS if signatures[q] == signature] for signature in wanted]
#|        for qubits in product(*choices):
#|            yield {"rows": (a, b, c), "triangle_then_high": qubits}
#|
#|
#|def outside(carrier):
#|    return tuple(q for q in QUBITS if q not in carrier["triangle_then_high"])
#|
#|
#|def find_full_minor(rows, carrier):
#|    return next((cols for cols in combinations(outside(carrier), 5)
#|                 if matchings(rows, cols) == 1), None)
#|
#|
#|def find_rank_cap(rows, carrier):
#|    # Search first for exactly three terms in the bordered matching expansion.
#|    # All new certificates have this common bound of 2m/3 on stabilizer dimension.
#|    for cols in combinations(outside(carrier), 5):
#|        if matchings(rows, cols) != 3:
#|            continue
#|        for drop_row in ROWS:
#|            small_rows = tuple(row for i, row in enumerate(rows) if i != drop_row)
#|            for drop_col in cols:
#|                small_cols = tuple(col for col in cols if col != drop_col)
#|                if matchings(small_rows, small_cols) == 1:
#|                    return {"columns": cols, "border_row": drop_row, "border_column": drop_col}
#|    return None
#|
#|
#|def find_two_row_minor(rows, carrier, other_carrier):
#|    blocked = set(other_carrier["triangle_then_high"][:3])
#|    if blocked.intersection(carrier["triangle_then_high"]):
#|        return None
#|    allowed_cols = [q for q in outside(carrier) if q not in blocked]
#|    remaining = tuple(row for i, row in enumerate(rows) if i not in carrier["rows"])
#|    return next((cols for cols in combinations(allowed_cols, 2)
#|                 if matchings(remaining, cols) == 1), None)
#|
#|
#|def with_details(carrier, cap, two):
#|    return {**carrier, "punctured_five_column_minor": cap, "other_two_columns": two}
#|
#|
#|def certify(H, G):
#|    carriers = [list(find_carriers(p)) for p in (H, G)]
#|    for side, (checks, other) in enumerate(((H, G), (G, H))):
#|        for carrier in carriers[side]:
#|            full = find_full_minor(other, carrier)
#|            if full:
#|                return {"method": "full_complement", "parity_side": ("X", "Z")[side],
#|                        **carrier, "complement_columns": full}
#|    for left, right in product(*carriers):
#|        x_two = find_two_row_minor(H, left, right)
#|        z_two = find_two_row_minor(G, right, left)
#|        if x_two is None or z_two is None:
#|            continue
#|        x_cap, z_cap = find_rank_cap(G, left), find_rank_cap(H, right)
#|        if x_cap and z_cap:
#|            return {"method": "reciprocal", "X_parity": with_details(left, x_cap, x_two),
#|                    "Z_parity": with_details(right, z_cap, z_two)}
#|    raise AssertionError("No unrestricted-cover certificate found")
#|
#|
#|def run():
#|    counts = Counter()
#|    methods = Counter()
#|    certificates = []
#|    candidates = examined = 0
#|    for sector, (change, fixed) in enumerate(((X, Z), (Z, X))):
#|        for position in ROWS:
#|            for selected in combinations(QUBITS, 6):
#|                replacement = mask(selected)
#|                if replacement == change[position]:
#|                    continue
#|                candidates += 1
#|                if any((replacement & row).bit_count() % 2 for row in fixed):
#|                    continue
#|                examined += 1
#|                changed = change[:position] + (replacement,) + change[position + 1:]
#|                H, G = (changed, fixed) if sector == 0 else (fixed, changed)
#|                k = 12 - (len(span(H)).bit_length() - 1) - (len(span(G)).bit_length() - 1)
#|                dx = distance_through_three(G, H)
#|                dz = distance_through_three(H, G)
#|                counts[k, dx, dz] += 1
#|                if (k, dx, dz) != (2, 3, 3):
#|                    continue
#|                cert = certify(H, G)
#|                methods[cert["method"]] += 1
#|                certificates.append({"mutated_sector": ("X", "Z")[sector], "row": position,
#|                                     "replacement_mask": replacement, **cert})
#|    assert (candidates, examined) == (9230, 310)
#|    assert counts == {(2, 3, 3): 150, (2, 2, 3): 40, (2, 3, 2): 40,
#|                      (3, 2, 3): 40, (3, 3, 2): 40}
#|    assert methods == {"full_complement": 124, "reciprocal": 26}
#|    original_certificate = certify(X, Z)
#|    assert original_certificate["method"] == "reciprocal"
#|    return {"candidate_substitutions": candidates, "commuting_substitutions": examined,
#|            "parameters_k_dx_dz": {str(p): n for p, n in sorted(counts.items())},
#|            "unrestricted_cover_certificates": dict(methods),
#|            "original_seed_certificate": original_certificate, "certificates": certificates}
#|
#|
#|if __name__ == "__main__":
#|    parser = argparse.ArgumentParser(description=__doc__)
#|    parser.add_argument("--full", action="store_true", help="include all 150 finite certificates")
#|    args = parser.parse_args()
#|    result = run()
#|    if not args.full:
#|        del result["certificates"]
#|    print(json.dumps(result, indent=2))
# END MEMBER

# BEGIN MEMBER  verify_avoidance.py
#|"""Route triangle words around forbidden data sites and verify physical syndromes.
#|
#|The built-in commuting 36-qubit witness uses the X0->63 figure-eight mutation.
#|All sets of 0, 1 and 2 forbidden physical qubits and all three possible cycle
#|cutoffs are tested in both parity orientations. Optional type-major physical
#|matrix JSON files are sampled deterministically for larger covers.
#|"""
#|import argparse
#|import json
#|import random
#|from collections import Counter, deque
#|from itertools import combinations
#|from pathlib import Path
#|
#|from verify_reciprocal import certify, mask
#|
#|
#|THREE_X = (140049, 50274, 71820, 4581228553, 1644429330, 2349334564, 8741191752,
#|           17482383504, 34964767008, 35454456320, 10779370496, 21544060928,
#|           18396254208, 36777828352, 13426114560)
#|THREE_Z = (37449, 74898, 149796, 1224998924, 2449997841, 4899995682, 9160622352,
#|           17381720160, 34645999752, 36576436736, 12905890816, 18295560192,
#|           21745418240, 35974615040, 10880163840)
#|
#|
#|def indices(word):
#|    while word:
#|        low = word & -word
#|        yield low.bit_length() - 1
#|        word ^= low
#|
#|
#|def rank(vectors):
#|    pivots = {}
#|    for v in vectors:
#|        while v:
#|            p = v.bit_length() - 1
#|            if p not in pivots:
#|                pivots[p] = v
#|                break
#|            v ^= pivots[p]
#|    return len(pivots)
#|
#|
#|def kernel_relations(columns):
#|    pivots = {}
#|    relations = []
#|    for i, column in enumerate(columns):
#|        support = 1 << i
#|        while column:
#|            p = column.bit_length() - 1
#|            if p not in pivots:
#|                pivots[p] = column, support
#|                break
#|            previous, tags = pivots[p]
#|            column ^= previous
#|            support ^= tags
#|        if not column:
#|            relations.append(support)
#|    assert rank(relations) == len(columns) - len(pivots)
#|    return relations
#|
#|
#|def descend(rows, m):
#|    base = []
#|    for start in range(0, len(rows), m):
#|        sheet_rows = rows[start:start + m]
#|        types = []
#|        for q in range(12):
#|            cut = (1 << m) - 1
#|            local = [(word >> (q * m)) & cut for word in sheet_rows]
#|            if any(local):
#|                assert sorted(local) == [1 << i for i in range(m)]
#|                types.append(q)
#|        base.append(mask(types))
#|        assert all(word.bit_count() == len(types) for word in sheet_rows)
#|    return tuple(base)
#|
#|
#|class Carrier:
#|    def __init__(self, rows, opposite, certificate, m):
#|        self.rows = rows
#|        self.m = m
#|        tri = certificate["triangle_then_high"][:3]
#|        last = certificate["triangle_then_high"][3]
#|        self.high = tuple(range(m * last, m * (last + 1)))
#|        low_sites = [q * m + j for q in tri for j in range(m)]
#|        self.neighbors = {q: tuple(i for i, row in enumerate(rows) if row >> q & 1)
#|                          for q in low_sites + list(self.high)}
#|        graph = {}
#|        for q in low_sites:
#|            a, b = self.neighbors[q]
#|            graph.setdefault(a, []).append((b, q))
#|            graph.setdefault(b, []).append((a, q))
#|        assert all(len(nbr) == 2 for nbr in graph.values())
#|        assert all(len(self.neighbors[q]) == 3 for q in self.high)
#|        self.cycles = []
#|        unvisited = set(graph)
#|        while unvisited:
#|            start = min(unvisited)
#|            current, arrival = start, None
#|            vertices, edges = [], []
#|            while current in unvisited:
#|                unvisited.remove(current)
#|                vertices.append(current)
#|                following, edge = next((v, q) for v, q in graph[current] if q != arrival)
#|                edges.append(edge)
#|                current, arrival = following, edge
#|            assert current == start and len(vertices) % 3 == 0
#|            self.cycles.append((vertices, edges))
#|        self.graph = graph
#|        self.triangle_words = [mask(e) for _, e in self.cycles]
#|        assert all(not any((word & row).bit_count() % 2 for row in rows)
#|                   for word in self.triangle_words)
#|        self.lengths = [len(v) // 3 for v, _ in self.cycles]
#|        self.high_checks = [mask(self.neighbors[q]) for q in self.high]
#|        self.opposite = opposite
#|        qmask = mask(low_sites + list(self.high))
#|        self.regional_stabilizers = rank(opposite) - rank(row & ~qmask for row in opposite)
#|        assert self.regional_stabilizers <= (2 * m) // 3
#|        aggregate = [mask(i for i, (vs, _) in enumerate(self.cycles)
#|                          if (mask(vs) & checks).bit_count() % 2) for checks in self.high_checks]
#|        self.aggregate_rank = rank(aggregate)
#|
#|    def short_logical_rank(self, r):
#|        short = [w for j, w in zip(self.lengths, self.triangle_words) if j <= r]
#|        return rank(list(self.opposite) + short) - rank(self.opposite), len(short)
#|
#|    def run(self, r, forbidden, totals):
#|        old_bins = []
#|        for vertices, edges in self.cycles:
#|            if len(vertices) <= 3 * r:
#|                old_bins.append((vertices, set(edges)))
#|            else:
#|                for start in range(0, len(vertices), 3 * r):
#|                    chunk = vertices[start:start + 3 * r]
#|                    old_bins.append((chunk, set(edges[start:start + len(chunk) - 1])))
#|        sites = [q for q in self.high if not forbidden >> q & 1]
#|        neighbors = [self.neighbors[q] for q in sites]
#|        start_columns = []
#|        bin_masks = [mask(vertices) for vertices, _ in old_bins]
#|        for group in neighbors:
#|            column = mask(group)
#|            start_columns.append(mask(k for k, b in enumerate(bin_masks)
#|                                      if (b & column).bit_count() % 2))
#|        starts = rank(start_columns)
#|        path = {}
#|        root = {}
#|        for vertices, valid_edges in old_bins:
#|            for start in vertices:
#|                if start in root:
#|                    continue
#|                root[start] = start
#|                path[start] = 0
#|                queue = deque([start])
#|                while queue:
#|                    v = queue.popleft()
#|                    for neighbor, edge in self.graph[v]:
#|                        if edge not in valid_edges or forbidden >> edge & 1 or neighbor in root:
#|                            continue
#|                        root[neighbor] = start
#|                        path[neighbor] = path[v] ^ (1 << edge)
#|                        assert path[neighbor].bit_count() <= 3 * r
#|                        queue.append(neighbor)
#|        refined, physical = [], []
#|        for site, group in zip(sites, neighbors):
#|            column, word = 0, 1 << site
#|            for vertex in group:
#|                column ^= 1 << root[vertex]
#|                word ^= path[vertex]
#|            refined.append(column)
#|            physical.append(word)
#|        increase = rank(refined) - starts
#|        assert 0 <= increase <= forbidden.bit_count()
#|        assert all(column.bit_count() <= 3 for column in refined)
#|        totals["maximum_rank_increase"] = max(totals["maximum_rank_increase"], increase)
#|        relations = kernel_relations(refined)
#|        words = []
#|        for relation in relations:
#|            word = 0
#|            for i in indices(relation):
#|                word ^= physical[i]
#|            assert word and not word & forbidden
#|            assert all((word & row).bit_count() % 2 == 0 for row in self.rows)
#|            assert sum(1 << q for q in sites if word >> q & 1) == mask(sites[i] for i in indices(relation))
#|            assert word.bit_count() <= (1 + 9 * r) * relation.bit_count()
#|            words.append(word)
#|        assert rank(words) == len(relations)
#|        logical = rank(list(self.opposite) + words) - rank(self.opposite)
#|        assert logical >= len(words) - self.regional_stabilizers
#|        totals["orientations_cutoffs_and_forbidden_sets"] += 1
#|        totals["independent_physical_word_checks"] += len(words)
#|        totals["nonzero_logical_dimension_checks"] += bool(logical)
#|
#|
#|def check_case(X, Z, exhaustive, salt):
#|    m = len(X) // 5
#|    assert m > 0 and len(X) == len(Z) == 5 * m
#|    assert all(not (x & z).bit_count() % 2 for x in X for z in Z)
#|    certificate = certify(descend(X, m), descend(Z, m))
#|    assert certificate["method"] == "reciprocal"
#|    pair = [Carrier(X, Z, certificate["X_parity"], m),
#|            Carrier(Z, X, certificate["Z_parity"], m)]
#|    totals = Counter()
#|    n = 12 * m
#|    if exhaustive:
#|        forbidden = [mask(s) for count in range(3) for s in combinations(range(n), count)]
#|        cutoffs = list(range(1, m + 1))
#|    else:
#|        randomizer = random.Random(salt)
#|        forbidden = [0]
#|        for _ in range(128):
#|            size = randomizer.randrange(1, n // 4 + 1)
#|            forbidden.append(mask(randomizer.sample(range(n), size)))
#|        cutoffs = sorted({1, 2, min(3, m), min(4, m), min(8, m), m})
#|    for a, b in (pair, pair[::-1]):
#|        for r in cutoffs:
#|            t, count = b.short_logical_rank(r)
#|            assert a.aggregate_rank <= len(a.cycles) - count + t
#|            for blocked in forbidden:
#|                a.run(r, blocked, totals)
#|    return {"n": n, "m": m, "cycles": [p.lengths for p in pair],
#|            "regional_stabilizer_dimensions": [p.regional_stabilizers for p in pair],
#|            "aggregate_ranks": [p.aggregate_rank for p in pair], "cutoffs": cutoffs,
#|            "forbidden_sets": len(forbidden), "checks": dict(totals)}
#|
#|
#|if __name__ == "__main__":
#|    parser = argparse.ArgumentParser(description=__doc__)
#|    parser.add_argument("--cover", type=Path, action="append", default=[],
#|                        help="optional type-major physical matrix JSON with row lists X,Z")
#|    args = parser.parse_args()
#|    results = [check_case(THREE_X, THREE_Z, True, 0)]
#|    for i, name in enumerate(args.cover):
#|        item = json.loads(name.read_text())
#|        matrices = [tuple(mask(row) for row in item[side]) for side in ("X", "Z")]
#|        results.append(check_case(*matrices, False, 14305 + i))
#|    print(json.dumps(results, indent=2))
# END MEMBER

# BEGIN MEMBER  replay_extended.py
#|"""Rebuild the extended evidence and compare every stored certificate and physical check."""
#|import json
#|from pathlib import Path
#|
#|from verify_all_substitutions import run as graph_census
#|from verify_avoidance import THREE_X, THREE_Z, check_case
#|from verify_reciprocal import mask, run as reciprocal_census
#|
#|
#|def expected(filename):
#|    return json.loads((Path(__file__).resolve().parent / filename).read_text())
#|
#|
#|def main():
#|    assert json.loads(json.dumps(reciprocal_census())) == expected("reciprocal_certificates.json")
#|    full = graph_census(True)
#|    assert json.loads(json.dumps(full)) == expected("all_substitution_certificates.json")
#|    physical = [check_case(THREE_X, THREE_Z, True, 0)]
#|    for index, filename in enumerate(("physical_96_mask_791.json", "physical_192_mask_63.json")):
#|        data = expected(filename)
#|        x, z = [tuple(mask(row) for row in data[key]) for key in ("X", "Z")]
#|        physical.append(check_case(x, z, False, 14305 + index))
#|    assert physical == expected("physical_avoidance.json")
#|    print("All 310 commuting substitutions matched their finite unrestricted-cover certificates.")
#|    print("276 graph, 8 additional full-complement and 26 reciprocal certificates.")
#|    print("All 6,840 physical avoidance cases and 17,389 routed kernel-basis word checks passed.")
#|
#|
#|if __name__ == "__main__":
#|    main()
# END MEMBER

# BEGIN MEMBER  all_substitution_certificates.json
#|c-rlq+fF0L7KZQVDG)cwmbmCT^l3jy#Ma32fM>=E*vOcjokV%}ZNrS+2DiJa>(Fae{ZTFed)mhR^Vh0%`0DRZS6A0}^VR+Ge!gAI
#|o?pH^Z<pJb?Q*?(zW(=BD^+px`jqwK<L;-cZy%nb#M?6-7u)aa`{&uyX1U%hx68lwPyV)<KYial>F?b$cF)-??v_uR_1*ko_cK}D
#|y#4g`NxSQAo*rKISCsY7N4~y1Jj`}4{q(SST&%Xc$C}*(|NMAIFRShI?8~3CFZ1Wc>}kH4@7}^<^E})AHnX>PbA07r<;~UZe|2;9
#|%gM|A@~_=<ba8WhmU?}n!L#<)diMrjpVxeR+Q*9tQGI;c@#A@Y&fx?4RT;f`b@9y~KDf6Bzs;X!_lwo~ak-jr*PG|#M<sS&R{F<9
#|)m{WYf1~pCjqAgeR_oR5$4f01_p|%u^LD<vTXe4Vyxpu<-}Wjw{;RviX1n~lyxZw*|IGiqKJ)GQ`+u>#U+jK*{oD1;&mTRlpO<^J
#|?S5Pwez;jYJ<RWZ%A!(-2VT|i`|SRIv-`gem*4*<Zw_Co&X+&F`h2*+K{{Qz9v=N|ue9a%&%^Kd_HNdHJfFPS)$y(F{}bJB<l*bj
#|#~)vBH_Q3z+rwhE{k~YuzAwLhzjQ&_{iZs3sk2vqdRg6VUpBkD^mX~)#ZIyhFORF)?&hyIC%?(-AJ+b{_rK1`hqnJupMG1Oe%qXW
#|D~isypSzD;e_3zt7n|Ac6YSpK?n7^HXfL9}ga34Xwe{`;+sw9qtY_!n`N<n?j-Sq_cbB@p9d&C@J{CRh)}CDB<ddw2ukPX27VqxX
#|>9_LYt!;hW*<#e4J$auUi5+h3r_L1}9Y(2gti{L+7IV7x9pBKa5NBuJ>f1j!_jz<a;q&jK^M}yUSpDJMZPzb%-*<BQp#07&h`|^8
#|aM{g#_4^rFT6(ADpPqqmPTccE+-;w}x_^C(&DX`<cJ?^m-hJPNJo}gGe7dK91mfcZhd+VlgCD(HqW2f}DCoKsA=XTff>y42<swJJ
#|>-Q~W18P)#YAi0Ou`p1h@~Fm2z+Pdm3E8VqMIFLl-*1WgG<|z~#8hY>m3ldDJ^vTcx!>Z$6_0P+#_^9|cJy-)%x9l>O(=s^QNf4c
#|LtK2QY~Vu<KBTAdp{8u%L-3(=d`Jt$N6>?E>wM%@hJx0;Daz(l!zbSfcSS2gimqBH8j4Oy(QQ@oNeOnti)>SZb;2n@A&ZtzP7nqQ
#|gB_N%ZYC_c+<Mv8m1nou*>CH#;kHhM-PY;Yif&a6lZHvBWYTp7lZHtrWYSV8jT!*ATBH<ZgBk#80O`~KWF_E3>}rv+X)5>-d?+0s
#|QbHBP6Wu*NVlLQ=CPr0{syA3KN9u7@rdvhMbSqs*bicx36LQ$bWbZ=IVSVOMXvo-0uB44=zaqB%Rt@YI_M6g1TdE3G8B}Ews>;Z+
#|Xi$~Ox++s7R+VWh4U>jRr)1J~1CxeHCuGt}HwC)<VbTeiv{HrUlbgF-jOAYaFf4dfNmoDW3Kk2CP03<)p(Ia>z413{6;{Uqq+6Lv
#|H*APo2NJ6QJM-LXI(&7oGk?4<urn#LGsUPoD+lhZM}uL7&J;s6)%IMwWkvyB|5d7~CX++$SVUZOCYDSrnOHKhWOBoyilI$ogC)}>
#|v3K&v*M?m(%g9Tn84i_plJ9(Fu=OZtY7L>vdq%{hw^R7koe|JA-J?NHyCD&)Ay)Gmt5sBEwJN~TAi@c;%cg+U`RE#-!5Xo(t-spZ
#|GFjV<kg5cWOg(WFHVGzu0WtGxI`Sq#DxN-ieya;X8-+2|$VPxsik6WTZNvyBXwg0402FN!Kg7)A#I|T7M6lwLm@FY^`}P+Py;=pK
#|_Lmee!{<G^%}~+C1d*6gN9_9aw3uN(lJ04~$X(JAdlWAzx{7Vmzzm~DoM(@?Ac+|c*(2U$C~4EGe##~t3Nws^G!oJiC8Sv)n30i2
#|MtWG%ff&q4Nh2jakx8@SQzIvhob>R-lmnm|Icemi3Ff3-7}v;2BPUHS-QmKxMot<zX@WUv7ZNsd(#S~@%t<?tuqRb?6)1xjTE|gy
#|&t+OMvJ2xnNm2%nV>3*N7-R=YTu9VZa>D0pc=_ngM@=re?i_H@Nn#Ed>aJwycPT)feZmML5D3QRmbh>R_(GKjn+6hgGUc7P99?&5
#|!IPb5&m#<+k4-AF87l|8IJA`kUTiB?nK8V$GNbzxp!<OC!;QpPjJmUhe-fi)3oo|nRp>07BEynckq^9B<_s^!l8Ge~OXfsNCVhCZ
#|Rp$tnO#7A+p73Jn1TUU6BVtt~fTB&BOHvqYlulS=MS5G)K+(gBp6(dQBDSQBD7*wsdU&ugdr7A~*x0M+rfgZ7^zdL~_KGGlGZVX9
#|Lmyd<KpKIxg`nvps}V;dj<(9)wF+T0!sv7?nm)1`Q8c1xtBs)pvU*aFuEIwh;dLB3TrSh<H*kSbr`|zBxHZ1uGSnyoAfu@SvOPnM
#|+31e)P@@dMbxytgfs5`+hJI&8U&aZ`v}DKUgk|Z(NX7}vXedQPDNa}(=`lvoYMii4Yi;9m!m<R17aZQB9#i1(N^p3=;hm%!Qbn$Y
#|fWvzQ4lhp*uLOq|9A4L;n1xBZaCi|(Ba$W<NxRT`5lJJGCTP+Q9AHG!h@=Td(k_T$MAC?)38p&$FYY~t0Py0Gj5ENC`E@Muffq}_
#|i>-ABc=5OaW5A0;TN&WRwqjLG;l<v&t7_Y!muzu;VyL^yv2iYJPvmI;l5S6=9(8X^|0qVqmR>wK<yv=7Rl@MA$@QCv)7+u(1j;|Y
#|7>b6X2`btFm#d~!blr3ET_8orkZ}OzmT8IA423&s%EktvQ9FxO@<R_)9-K8)UPn0rYbSNdLEY8B5)EH}I?$GgZKd>qwU9I<Z6#^?
#|#M;TC0|LeA{;LqE=%~2JSi)KIvLAthEIG2|UbEyi*(`Y-FH6n};yaA#K~AwZ88a30G<r_a1mX)tL(yy$ZA9^<Lh~C&_cF_p2T(3C
#|oSzE7+Qn&xw4F5V(+pJrAg`jQXaLdk0ivsfS-+4pBn^x(cb+R7jIc@qBW%}em+;vV-dpFQ>n;#RIHvCUI^r^1!i8DJs)`ASiCqmh
#|qt-&wkTf4jH%*1;fGmBWU!oR5jJ@)^K$cTDK%j|ofWW(!4y)O@DGv}3J$8))1jaS*RD7Cue0q!n^*a8#W!0mYdn9&Ynjt1TpoyFx
#|<VC%PqM_(PMYDolTa88}+~6VDP^eUDXljGLxeTpTqQiqNncARlE_X$nmcvC_<!~1?H6#s5Q<Ss=nmVJngIb4&<lf<7M*C$$T?G=|
#|D8fwviLUbC2t(1?D;gN%;GqF9#<pVB8DorVGeCm^paFmeb{OMvof)bpgX&Pe*ZwiakygXO{<1d4I6LKG2-{1NpH$Z%6oXLQQ>RZ$
#|(GG-SC>n|;sAw~cF%|ZvRd4}C-xwY1%ay&UlOQBR(vbA9q>Tv4fXxFoKdwTmfibq%9WchDG-ZS_rb1*qucH=wD1)T2@&LJGv4>(s
#|&4r?&=;1t93)K8T{~9WpsAK{)Ki*=1F`lxLnLfr?r-m^e4&1U2)|BBeMc80X#ZC@7V2pE8H07QUMR<HdgEb7+@cC$!D{EK>U=2gk
#|kTgL_n_-Np3{cp0kAl5vRt*<vRl|7^k|AkGdRWp%gk-?x0h{-`hXcm=g6@DZ9yg<uImWmJ#uymmsW8S(S{P#;0AoBUB6D~*kZ|$P
#|fA@CuwGFUgz=oakgHynUbpY5f6b(hwQ#4zQu|aEY?u5)dJ3L%4#yKgPG9Z&<hX+{0={jlRtYIC1H4I5Z(gY=~bi*F{+7l>bsAxs7
#|XQ_&<=mfyrP&5<`jB&&b95BZHV!b^p*1{8HRA#AFChlv@jrScQs|$*5BP-g0MCz{STT5=^xDp0`oR{veT~KfKv{R!kMHK$Z(qEhD
#|{I!YfuM8-nkhE_}x4sokDF!x!h^jy)eT%jTv_<$<v=KuT9u1FX<I%QsQg}2xnzTpTvQZ}$^q|~2A9<Cbpfz@ehHTVyXTe02S+G=b
#|gQRD{C_qB1@Q_e3>dsb9vtX9#)E0{-7R{6v%}Lp)w+_dQ<y5YkZ2BN}xyqWDih30iN3>I+4#d<;ivIfY@UZ)>9-kiGUdceyrb7Fu
#|)XS0U`NWgB6kHtN__&iLn{&PBKJS_>Zxn$Z0zKk&^FX{&7*R+g;)T>iKolS#O0478jHro98Y*dALVPozCOjG*&Bmi`QJwH;cr<B`
#|4h0Ggu4s$>`o*miRXwU3qm6p#Q`U9lM7K3m5)KQ8rR}iIlqV(lQFJ#?I!e)DWgJ?$da|)&9b2rnBudyX?3Z>D!j?pd$~lq{v=!|@
#|qC~-JvVxT@#}SotRL*Hv&O>n=VMHN~$Qo4$BZ3jpHX<`tA(a%%Wk2Gc#8zfFp|q3Obp?xs#inGj)50@vX{1qT=r{y;Fs%Ppf&5qW
#|O(QZIMy$@BK-b{x8QV+7JepcY7WAYvSX)JxL*j;_?G?>*o>92KV5wNNvd}gJEe$K@flmMlRXG<FfwB&Y9*jSr=zc|?z)0G(EP7g=
#|tV1ivaQu<GpjEu)CRauKv}iM)EI?Qjg0O@cE=gX*CDo&FNqv7><3U)`Hwdf0$E7w2twNKqF5mfTIuh2<t@Y_KlM;UYG*I@0gt@Pp
#|7b3ruS4|@xD#676`7jVCdE3tzH9V`c0ytEvQQ&(>W{4=T$u9~tD?uX+3?Bv>@lXjan&+dy28*Ui7+6Ql2F6}A1L07yXqr1`c{!8f
#|!&lWPU)7uu;-_n-CczL7acey=#Ott`lSvV`emcy~ubJ5&IDQFV5wmS4_M&OVxTW0(+>=J}C~0a<lm4q?CMi4NQ+J^BqW_#{|G99Y
#|^s*VLr~=hhh*_!sl1XeUwdM?`-g?Vp@WIK3N$8Fh4H!cVp7faV5Q8-iIQ14;?pAuby3@5%R?uDy8~D*<(!&OPsl9`NLM~2vVcn;@
#|8?vVJVkUr#lV&;-06K4QCk36?n^<k>yl5`xV!xR-ms`_$sWi$}fzn)|bsV>gJh8^{K;T`BLSPhPB1PLmi3#>8pBH!1DOu@TtkF}l
#|fylw=k4Jy}G)|fVRoQ2&Uxfa?u`PXEy7;WA#%PEp?2%}QP7jRi+{G86b<aYgEF1K!!NllwChU?~^*T$g_+mM-^G{@`=>F?_=>QnD
#|>=%KSeaRMIEJyZGL(xg&izQopu^ib^2tm{6gVC{L4#CKxt$MSe=%n$*(igrsqo9LuY0EUYm^>dLogl;5zG3^uX8UH%w9P0uU}>eq
#|2Df^3*OV=`S=eSJw9TRqQ?_aifTDBhAe4Y9pOX#)m~vr84-_n5$|536S(q$DfGPLfTc5efmgk~5+$@^?qM3HHs02)z>Y@pl@>K|!
#|vH(muDok1Wf+<s3Gpq1f=<o|=@C{{J%b^)28CelzMc631RW<i5OV3<oHWd@fbCuGGl8mh~w#t0+%SwYd2I5$_5}=4&0yHB#Bl|Pq
#|Ddb*CCUt%#lNuEh8Wj_3)HXnITvpA*L2(kq<AgTUe2B*q#AEC~ve<uscpThGK|J;*RuGR7$flM4u_YdZ>P1-5Sy8>D6BilB9MjsH
#|@j2#L`l1&D{YBVHf&MZEBjcE3T2{*Em}3civ90caFCGhh1HKp=ouoE8z!&$YPJu5T2Lu4V7<(9=dl<zPUu<`@J9?1q6Zkw)f{HD^
#|xGSc!W?Vzj2G_589Xl~a8}W-Lt*Tnlv_dJG^mwT70NV}~?J7@{VMWAABgY0Y?9-3#N`q#8t|n<s5LUns@(*N_zz-@XI59y<>+mGk
#|q$FMThP9#L#L-<EaAJ<#Cv4!vDm6IqaDrf*?r5F(+J6-S#Q+tT4vfj*tE-;Xc8Ci%axxfTxJ!r%8eF*d*jyr9xUM}pOa?3Pnqe`v
#|LM)kCOn<qxgvCr|F-Ev%6o63xW|L#E<u#)Ki~=z6teGtz80US$qiHMJ2qK(kK2C9LX&7n0(euFcQNO4Xqe^TgY5EjlREbd~wo7|*
#|!U)?nKjsdSk%lfU(sJog9O2-SHt4H_q|IDfB<9k#*jh<M(p6MRlcs!1hP^zpX(~Q*y>_|Y1n>v_`m!*<*qSl}7E{p_$b}XXOq^V(
#|e4&sDD!Ruob650*x>roPZ0t#Oppb)yn?NCZ6Ket}WF0)9pjO}VpKp!6IbsDYo@`T|Sn4$8RsmkT;<(#=#l%V_!&U)nUNMSLC_)i0
#|LK*RjQG`MfiV^Lr&=`^Wd8aWVg%K%?NWEUmr^m1Y38OfK;?N+vfEC9W#UT`jekxjX#TXBt@QRr~>wMHWjwY#%jrN2wj=xnO%x^|f
#|G#gTuN&vp8K`16D*7OO*+7qD|qy8B6r|qQH7~@F?qpgBkEc<;dH3Ck`i#2Q&dcsNj!_X9_NVPB4FlPNR>rbPAuYobP$EE;dJW5kW
#|7-OVPkve6w@PnF*mXO}Y0o9W{Ak-3~&A{9WEg`{MLbMAt7ZwBdKiL1Um~j>Zj4^5(i6!J%VT`A%ZD6O#M$twXV^mF0HQ^&^5Ry?f
#|NvvvOL`Vi~9<X`8l@)7@@uX80c2$;ydwHB(n1t?Fv4-v1$T8+^7L|&`N_w`eVZb;5<Deat0%P1SX#%}Gq%p=iHH`6a@R_?yDjIut
#|5!ofJF~(Fln!{mj!h>c0bEnar6tLmYx&v(3n^<jO!@zlPS@tu<dGNv*PnSAPD}|MGQ@Rnx7)e<qW%)=Ngk&UT6HCe(5t0F$2W;MR
#|x<NNc+#+$CQsNe1?oJqp5h+YzVnpioT0YSQz!)R%NhR<3X|M5rKK&o_z=2%
# END MEMBER

# BEGIN MEMBER  reciprocal_certificates.json
#|c-rk<U2mf}6n*cnKzZ7g`haad_m_;i8lg-=TQvEo2$|X4(fs#y(lh}IB*fU)31>791ro=cYad_VV_*MzaGc3(x|(P6X^|$I?YB*l
#|726_PuQrpvoR|yuasQF^aw+ewUOs(9u=h{AP4nq8Ez*3Gd{5^8B=i5|!(Z}=eD()_bmV{Wr@ZCuKYq9=<o%|b`%g0ecvm!iUzEQu
#|@BQA_W4p@JO_67_BAq9*^^Y`9W@%nz&)H1A;pSASJe_54`Fb{8$a_3El={3~EacagZ;N!9u8LhXxOXgkoo6rEYPv`^>8|usxu;?!
#|2CwV6ye|L1q3|z>L@6u&J$`yujrGr6rT#u#JI>+#cK_JvPk#98>&LB$e8=hPWsxSuYr0BavzOPlVt8YT!KV`6wyRmO&E=atXFpPj
#|!eYBzCChBJ&Pz4kw}#!5YPB6{jM9ZyzVOQzQTc+o$BVD0`;%|$d@c<qv5~*wetz&?fnDo6Jo<fniM50yPl})Gq^XvrYDFLK|4=Gm
#|^3>BrrI+^lnyB>M5<+2DiHat2E7+GWf>sm7Y8GNWEmW$=v2h$sbnJ$;4*mY+qq!teO?RDtlg^4gER!#j$C53}6_%a!Z84qg`+BmR
#|ZobQh!O<>Vow>O?H?@{7*m)zkXWC7zK;CLc)>!(bZK$;s)w+7Ev)8(Ntu<A;e5GC;jjE&Lmm1dDrd6wGbVBD-8-2RUv{eSY&a|SH
#|IK%U$4`5oiX07Ta?=)>Zgk{~UEX&$Pl@HUFS$;682xHd36?Grt#NPWhm29&4&S985ResB$7f|NdPbHoz-UxMhz-t`8qILow7=0$(
#|aK!L8`wRx*_oEQ4pA7yu@PR&E<M$#^KOyyp0pO>Dp9|q(<Rv2?9xxBBpA3G%gsUHZ!;z&k@VB&!M)+gB=tq8p#!pB6z6<yX;SVFg
#|PY1sct_SL`8Ppi{d#>PU{5t&}c2B}c(6e+1BM?R`7Dm`rmgQ$GtA#0=brDbnr~*_0s;EYCnP4}(-lDpQ23!HI7?djlTe%|8wcetW
#|EIcMK`_?%7?w<a|0G|weGkWugH3vp7Hv@f2wHeGqDK-QB7Qw-DInbwK9uY)9pN{vr2!K8r`f&i>r(+%n&4i<_8KHT^=<^%bnS;v$
#|!Y%^B2ndg31D>l%JmR;mGlMEX6`%@osxY%z)LNI0)4FtK_KE_1$fowqW+0mq@(y=npsz8A)s22ELZDBDK4*;^<*>32vm?xoM!2$$
#|Lua;?s-ZKJ4wOc=Gy{Fg9nC-=I<tM#Q|Qc^(HDd|^WZ*o*q&e+3PZnapo-HY<nSHBw%%2?^);zS-BiJlY_X31pou5M6?;UH_rnnU
#|Nc2hxf3tdLv7h3%`Y9p&6!<BF`YEBceo9E;rywab=|G93(4=mn5xE)g_tTp}K8D~&QfNx}TarTG%4&<q$ZCt4U*0POMY-C7wM>z)
#|+TywySaAR6MhSYoAD)VX9OgE{Z)9gV;CGNko5oS}Zd`Q^FN@|1L~{|%9m#rY(Q+iRs+;I_FU~?VSL-<G;doKXL(V*i{`R^lF;r*x
#|DezOEI-lnXsLrGVC1g)hHxWk>Q^Jp<h)Kx@qCYA8H?BIzP@SPVQ>o6;9jeYA{T_dKDv&*`gdZnoQ^F6`d0<EJsn^lj&6#p9MgI#G
#|`sE$sRyF>9=qpM|w+_Eg-1rqYFy2w?CxM?g#wU@7ZVY;Z)pJxERKmN@L)VWh)TAUZwc<djwt*3Dq9XiiQWD@-^;49jBzWnH@T+ZL
#|1ox}K-y$Uq4FB-C=*qa+l!vh=`jL{33hGzn9<?1|fL{@Qwb(r1S0o>`B(Qfx{Q&{>D=H)Kd(Oho=wtKNHh!+X@v|#-c_27ESa6tK
#|7DD8mA;eI9)7&5nnE24a;iz>vS_M|dXrja2mJjHn!{<z^hb)Zfc%W(>rwGDHR01Cws_HOVSJre4lhOEwN#<glv~8SJJ8~3Etpt9v
#|f(@p=yu13{^BWwxc-3N;DpA{U>Y@(Q4zSuKG{n=8+%!vWOyhPKps$9$5y2DaYe_%~^wlQwTm(R$41FV7KhW2*3liw7p>JfN#fZ`8
#|h@jKOWjG?}gc0-$cOkKxh@dlr5%kt<5Qv~_jG%Kw&@E+ZM9>jIw=#mx5J5K|LGPpr#@!f1O*Nk}vt1PEYsvcx^wrQevR4=AQ*PCT
#|gWfCYD?IeeJ@jERy0DvAw9lv(?IV<8K`6z{wti4GmKfRRreKK?Df(DqM2S9@80ke{Am1xtLWNHB1BNVibm$}7Zo_oQApB|vHzJ>f
#|8vM<Rj1Zf-T0OPs6ylqfPec3E(-CCb6<8BDPOk88j4QlWuJFMX7I1|bxfzoh2f3jwgde$~NhdXm$Bbf5sRlo?6O)pUnNT|5cPO_k
#|0)7X{p=~6e=H$=_5+F!`Ai)TO1l>nW3kaWDsoI0+Z!7xHJ$27fJsk3CE&Py@?$=AK)H}A)OY|<2odvu^3%tbU><ZutEK$J{6>tTP
#|B(`Z%1J$1re(0XGlNuaJObNf4?Q<X>sQy-RKh7j3g&(RvDfvKlMnDk(#XAiWJnZiLe)u2dlot2
# END MEMBER

# BEGIN MEMBER  physical_avoidance.json
#|[
#|  {
#|    "n": 36,
#|    "m": 3,
#|    "cycles": [
#|      [
#|        1,
#|        1,
#|        1
#|      ],
#|      [
#|        1,
#|        1,
#|        1
#|      ]
#|    ],
#|    "regional_stabilizer_dimensions": [
#|      2,
#|      2
#|    ],
#|    "aggregate_ranks": [
#|      1,
#|      1
#|    ],
#|    "cutoffs": [
#|      1,
#|      2,
#|      3
#|    ],
#|    "forbidden_sets": 667,
#|    "checks": {
#|      "maximum_rank_increase": 1,
#|      "orientations_cutoffs_and_forbidden_sets": 4002,
#|      "independent_physical_word_checks": 7302,
#|      "nonzero_logical_dimension_checks": 1134
#|    }
#|  },
#|  {
#|    "n": 96,
#|    "m": 8,
#|    "cycles": [
#|      [
#|        8
#|      ],
#|      [
#|        4,
#|        4
#|      ]
#|    ],
#|    "regional_stabilizer_dimensions": [
#|      0,
#|      0
#|    ],
#|    "aggregate_ranks": [
#|      1,
#|      2
#|    ],
#|    "cutoffs": [
#|      1,
#|      2,
#|      3,
#|      4,
#|      8
#|    ],
#|    "forbidden_sets": 129,
#|    "checks": {
#|      "maximum_rank_increase": 7,
#|      "orientations_cutoffs_and_forbidden_sets": 1290,
#|      "independent_physical_word_checks": 2587,
#|      "nonzero_logical_dimension_checks": 832
#|    }
#|  },
#|  {
#|    "n": 192,
#|    "m": 16,
#|    "cycles": [
#|      [
#|        4,
#|        4,
#|        4,
#|        4
#|      ],
#|      [
#|        4,
#|        4,
#|        4,
#|        4
#|      ]
#|    ],
#|    "regional_stabilizer_dimensions": [
#|      0,
#|      0
#|    ],
#|    "aggregate_ranks": [
#|      4,
#|      4
#|    ],
#|    "cutoffs": [
#|      1,
#|      2,
#|      3,
#|      4,
#|      8,
#|      16
#|    ],
#|    "forbidden_sets": 129,
#|    "checks": {
#|      "maximum_rank_increase": 10,
#|      "orientations_cutoffs_and_forbidden_sets": 1548,
#|      "independent_physical_word_checks": 7500,
#|      "nonzero_logical_dimension_checks": 1191
#|    }
#|  }
#|]
# END MEMBER

# BEGIN MEMBER  odd_examples.py
#|"""Audit the two small nonregular-cover examples using only their physical checks.
#|
#|Run with Python 3.10 or later from any directory. No solver or other dependency is needed.
#|"""
#|import itertools
#|import json
#|from collections import Counter
#|from pathlib import Path
#|
#|def span_basis(rows):
#|    pivots = {}
#|    for v in rows:
#|        while v:
#|            p = v.bit_length() - 1
#|            if p not in pivots:
#|                pivots[p] = v
#|                break
#|            v ^= pivots[p]
#|    return pivots
#|
#|def trivial(v, pivots):
#|    while v:
#|        p = v.bit_length() - 1
#|        if p not in pivots:
#|            return False
#|        v ^= pivots[p]
#|    return True
#|
#|def exhaustive(parity, stabilizers, n, expected, support):
#|    """Enumerate every lower weight physical support directly; test the supplied witness."""
#|    span = span_basis(stabilizers)
#|    def syndrome(v):
#|        return any((r & v).bit_count() % 2 for r in parity)
#|    for weight in range(1, expected):
#|        for selected in itertools.combinations(range(n), weight):
#|            word = sum(1 << q for q in selected)
#|            assert syndrome(word) or trivial(word, span)
#|    assert len(set(support)) == len(support) == expected
#|    witness = sum(1 << q for q in support)
#|    assert not syndrome(witness) and not trivial(witness, span)
#|
#|def compose(left, right):
#|    return tuple(left[q] for q in right)
#|
#|def inverse(perm):
#|    return tuple(perm.index(t) for t in range(len(perm)))
#|
#|def run():
#|    entries = json.loads(Path(__file__).with_name('odd_examples.json').read_text())
#|    for v in entries:
#|        m = v['sheets']
#|        n = 12*m
#|        x, z = v['physical_X'], v['physical_Z']
#|        assert v['seed'] == ['X', 0, 63]
#|        assert v['base_X'] == v['base_Z'] == [63, 1859, 2886, 3480, 3760]
#|        base = v['base_X'] + v['base_Z']
#|        all_rows = x + z
#|        assert len(x) == len(z) == 5*m
#|        assert all(r.bit_length() <= n and r.bit_count() == 6 for r in all_rows)
#|        assert all((h & g).bit_count() % 2 == 0 for h in x for g in z)
#|        assert n-len(span_basis(x))-len(span_basis(z)) == v['k']
#|        ident = tuple(range(m))
#|        adj = [[] for _ in range(22)]
#|        maps = {}
#|        for i, mask in enumerate(base):
#|            for q in range(12):
#|                raw = [(h >> (m*q)) & ((1 << m)-1) for h in all_rows[m*i:m*(i+1)]]
#|                if not (mask >> q) & 1:
#|                    assert not any(raw)
#|                    continue
#|                assert sorted(raw) == [1 << a for a in ident]
#|                p = tuple(w.bit_length()-1 for w in raw)
#|                maps[i, q] = p
#|                adj[i].append((10+q, p))
#|                adj[10+q].append((i, inverse(p)))
#|        paths = {0: ident}
#|        todo = [0]
#|        for u in todo:
#|            for w, step in adj[u]:
#|                if w not in paths:
#|                    paths[w] = compose(step, paths[u])
#|                    todo.append(w)
#|        assert len(paths) == 22
#|        generators = {compose(inverse(paths[10+q]), compose(p, paths[i])) for (i,q),p in maps.items()}
#|        group = {ident}
#|        todo = [ident]
#|        for u in todo:
#|            for g in generators:
#|                w = compose(g, u)
#|                if w not in group:
#|                    group.add(w)
#|                    todo.append(w)
#|        assert len(group) == v['monodromy_order'] == {3: 6, 5: 120}[m]
#|        assert len({p[0] for p in group}) == m
#|        four, six = [], []
#|        for i in range(5):
#|            for j in range(5):
#|                support = [q for q in range(12) if (base[i] & base[j+5]) >> q & 1]
#|                counts = Counter(compose(inverse(maps[j+5, q]), maps[i, q]) for q in support)
#|                if any(count % 2 for count in counts.values()):
#|                    if len(support) == 4:
#|                        assert len(counts) == 4
#|                        four.append([i, j])
#|                    elif len(support) == 6:
#|                        if m == 3:
#|                            assert len(counts) == 6
#|                        six.append([i, j])
#|                    else:
#|                        raise AssertionError('A two-overlap fails commutation')
#|        assert four == v['switching_four']
#|        if m == 3:
#|            assert six == v['unpaired_six_faces'] == [[0,0]]
#|        exhaustive(z, x, n, v['dx'], v['X_logical'])
#|        exhaustive(x, z, n, v['dz'], v['Z_logical'])
#|        print(f"{n} physical sites, k={v['k']}, dX={v['dx']}, dZ={v['dz']}, monodromy S{m}, switched four-overlaps {four}.")
#|if __name__ == '__main__':
#|    run()
# END MEMBER

# BEGIN MEMBER  odd_examples.json
#|[
#| {
#|  "seed": [
#|   "X",
#|   0,
#|   63
#|  ],
#|  "sheets": 3,
#|  "base_X": [
#|   63,
#|   1859,
#|   2886,
#|   3480,
#|   3760
#|  ],
#|  "base_Z": [
#|   63,
#|   1859,
#|   2886,
#|   3480,
#|   3760
#|  ],
#|  "physical_X": [
#|   37449,
#|   74898,
#|   149796,
#|   1224998929,
#|   2449997858,
#|   4899995660,
#|   8875409544,
#|   17750819088,
#|   34562113632,
#|   36526105088,
#|   12922668032,
#|   18329114624,
#|   37052551168,
#|   13021356032,
#|   18526289920
#|  ],
#|  "physical_Z": [
#|   140049,
#|   71778,
#|   50316,
#|   2701656073,
#|   4463788050,
#|   1409548324,
#|   17515937864,
#|   34914435216,
#|   8757969184,
#|   19365106176,
#|   38730212352,
#|   9682569216,
#|   35569831936,
#|   11010121728,
#|   22020243456
#|  ],
#|  "k": 6,
#|  "dx": 5,
#|  "dz": 5,
#|  "X_logical": [
#|   0,
#|   1,
#|   4,
#|   11,
#|   24
#|  ],
#|  "Z_logical": [
#|   0,
#|   15,
#|   20,
#|   26,
#|   30
#|  ],
#|  "monodromy_order": 6,
#|  "switching_four": [],
#|  "reciprocal": [
#|   {
#|    "c": 1,
#|    "w": 1,
#|    "regional_stabilizers": 0,
#|    "dual_triangle_stabilizers": 0
#|   },
#|   {
#|    "c": 1,
#|    "w": 1,
#|    "regional_stabilizers": 0,
#|    "dual_triangle_stabilizers": 0
#|   }
#|  ],
#|  "unpaired_six_faces": [
#|   [
#|    0,
#|    0
#|   ]
#|  ]
#| },
#| {
#|  "seed": [
#|   "X",
#|   0,
#|   63
#|  ],
#|  "sheets": 5,
#|  "base_X": [
#|   63,
#|   1859,
#|   2886,
#|   3480,
#|   3760
#|  ],
#|  "base_Z": [
#|   63,
#|   1859,
#|   2886,
#|   3480,
#|   3760
#|  ],
#|  "physical_X": [
#|   34636833,
#|   69273666,
#|   138547332,
#|   277094664,
#|   554189328,
#|   1162184864301090,
#|   2324369728602177,
#|   4648739457204356,
#|   9297478914408712,
#|   18594957828817424,
#|   36312473166415904,
#|   72199432111653952,
#|   144154774789439616,
#|   288810926881120512,
#|   576539934320497152,
#|   73187926359441408,
#|   148621055447072768,
#|   594476387765714944,
#|   38289667820617728,
#|   297255717353029632,
#|   148654006469656576,
#|   73324300221808640,
#|   594545657134448640,
#|   38562346964090880,
#|   297801075669336064
#|  ],
#|  "physical_Z": [
#|   34669633,
#|   276858914,
#|   138952836,
#|   553918728,
#|   69341712,
#|   4540987317682209,
#|   18085883945156674,
#|   1271036515451012,
#|   9587749984141576,
#|   2542073030902288,
#|   576532222706713632,
#|   144152572544944192,
#|   36319072383668352,
#|   288810926881120512,
#|   72202746752680448,
#|   38282830216724480,
#|   73184662178037760,
#|   306262916607377408,
#|   148623460636295168,
#|   585476885107441664,
#|   76701965547995136,
#|   578783195808399360,
#|   306807862191980544,
#|   145276341351088128,
#|   45318021559877632
#|  ],
#|  "k": 10,
#|  "dx": 3,
#|  "dz": 3,
#|  "X_logical": [
#|   3,
#|   13,
#|   33
#|  ],
#|  "Z_logical": [
#|   3,
#|   13,
#|   33
#|  ],
#|  "monodromy_order": 120,
#|  "switching_four": [
#|   [
#|    1,
#|    2
#|   ],
#|   [
#|    3,
#|    4
#|   ],
#|   [
#|    4,
#|    3
#|   ]
#|  ],
#|  "reciprocal": [
#|   {
#|    "c": 3,
#|    "w": 3,
#|    "regional_stabilizers": 0,
#|    "dual_triangle_stabilizers": 0
#|   },
#|   {
#|    "c": 3,
#|    "w": 3,
#|    "regional_stabilizers": 0,
#|    "dual_triangle_stabilizers": 0
#|   }
#|  ]
#| }
#|]
# END MEMBER
