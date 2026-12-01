# -*- coding: utf-8 -*-
# Finite control on the same measured template: a connected 24,000-qubit double encodes 4,000. Both sector distances lie from 20 to 30 inclusive. In the 12,000-qubit parent a full search enumerated all 2,000 physical X and 2,250 Z logicals of weight 19. Each is an orbit translate under the explicit 125-element group. None of the 4,250 can be lifted using one copy of every occupied site, by the binary sheet equations checked below. In every further cover a projected weight-19 word has odd parity. All parent stabilizers are even, and the parent minimum distance forces its projection to use 19 distinct sites. It would therefore have to survive in the displayed double. The independent inherited cutoff excludes weights through 18 in the 12,000-qubit parent's arbitrary descendants. All further compatible covers of the 24,000-qubit double retain the distance floor of 20. Two displayed weight-30 physical logicals give the upper bounds. To export use --emit-double OUTPUT.json. The option --emit-matrix OUTPUT.json exports the distance-19 parent. The --replay-descent option reruns both billion-node minimum-word censuses and the inherited cutoffs for the new lower bound. Each program uses a temporary directory.
# 
# 
# 
# An exhaustive projection certificate gives a sharp overall floor of 19 for arbitrary finite commuting Tanner covers of the 12,000-site distance-19 example. Every member of its indefinitely extensible connected binary continuation retains exact rate 1/6 and distance at least 19. Its degree-one cover attains 19. A second application gives a sharp overall floor of 17 and sector floors (17,19) for the 32,928-site example. These are lower bounds on all descendants of the named physical generator lists.
# 
# Take a shortest nontrivial pure logical in an arbitrary cover and let S be the set of physical base qubits on which it has at least one occurrence. S is connected in the graph joining any two base qubits that share an opposite parity check. Otherwise the putative logical decomposes into disjoint centralizers, at least one of which is a smaller logical. Each base check meeting S must meet at least two distinct types because an incidence permutation sends different occurrences of a single type to different check copies. Hence S is a stopping set. Let m(q) be the positive multiplicity over each q in S. For every base parity check, its incident multiplicities sum to an even number. Each individual m(q) is no larger than the sum of the other multiplicities at that check, since the m(q) occurrences meet distinct lifted checks requiring partners.
# 
# For each same-sector weight-six row h, make a graph on S intersect h. Join u and v if some opposite parity check r satisfies S intersect r = h intersect r = {u,v}. In a lifted realization, start with a selected occurrence of u and the unique copy of h through it. The unique copy of r through that occurrence needs the lifted v to be selected. Its intersection with the chosen lifted h also needs the same v, because the two rows commute and their only possible common types are u,v. Thus agreement propagates along the graph. If a component has at least four sites, every realization meets a single weight-six stabilizer on at least four data and can be shortened. The reasoning also holds for repeated occurrences above a base site.
# 
# The enumerator exhausts connected candidate supports of size at most the cutoff. If a partial support meets a parity row in one site, a completion must add some other neighbor of that row. If it is already a stopping set, a larger connected completion must add at least one neighbor of its present sites. In either case sibling branches are partitioned by the first chosen neighbor. The 32,928-site and 12,000-site bases each have a regular sheet action that preserves their graph and the certificate conditions. Every candidate projected support can therefore be tested with its smallest 96-parent type on sheet zero. The argument uses no transitivity assumption on the unknown further cover. For every stopping set failing the component-shortening test, the program exhausts the positive integer multiplicities through the cutoff and checks both necessary parity conditions.
# 
# For the 32,928-site code the X cutoff-16 search visited 94,695,548 nodes and the Z cutoff-18 search visited 870,779,878 nodes. Both returned zero unshortenable support/multiplicity combinations. All commuting descendants therefore retain sector distances at least 17 and 19. For the 12,000-site distance-19 example, the X and Z cutoff-18 searches returned zero candidates after 863,754,909 and 889,304,100 nodes respectively. A separate Python implementation agrees with the C++ census through 14 for the 32,928-site code and through 12 for the 12,000-site code, and the same test retains genuine minimum logicals at weight seven on the 288-site and 576-site codes. The C++ source `cover_projection.cpp` and recorded per-size censuses in `inheritance_records.json` replay through `python3 verify_inherited.py` for the distance-19 case. Use `--case heisenberg7` for the 32,928-site case. The Python reference takes an emitted sparse physical matrix, cutoff and optional sector, for example `python3 cover_projection_reference.py PHYS_0001_32928_5488_17_sparse.json 12 X`.
# 

# # A sub-square-root distance ceiling for every commuting cover of the 12-qubit figure-eight code
# 
# Consider any finite m-sheet Tanner cover of the following binary CSS stabilizer presentation. Each listed incidence lifts to an arbitrary perfect matching between its data and check fibers. The lifted X and Z checks must commute. The cover may be disconnected. No common deck action, uniform pairings or independence of the lifted checks is assumed.
# 
# | Row types | Zero-based data types |
# |---|---|
# | X0 | 0, 2, 3, 5, 6, 7 |
# | Z0 | 0, 1, 2, 3, 4, 5 |
# | X1 and Z1 | 0, 1, 6, 8, 9, 10 |
# | X2 and Z2 | 1, 2, 6, 8, 9, 11 |
# | X3 and Z3 | 3, 4, 7, 8, 10, 11 |
# | X4 and Z4 | 4, 5, 7, 9, 10, 11 |
# 
# **Theorem.** For the minimum of the two sector distances in every such cover,
# \[
#  D\le C m^{1/3}[\log(2m)]^{5/3}.
# \]
# The constant does not depend on the sheet matchings. In particular, this 12-qubit presentation and all its iterated commuting covers, including any further covers of its 96-qubit descendant, cannot yield an asymptotic family with \(D=\Omega(\sqrt N)\), where \(N=12m\). The theorem leaves open whether a logarithmic bound holds.
# 
# ## 1. A four-type region and two matched triangle spectra
# 
# Let \(Q=\{0,1,2,6\}\) denote all \(4m\) qubits of these types. Only X0, X1 and X2 meet them. In this parity sector q0 joins X0 to X1 and q2 joins X0 to X2. These \(2m\) edges form a forest of \(m\) stars, one centered at each X0 sheet. Contract them. Each q1 now joins two centers (possibly the same one). They form a permutation graph: following the q0 matching from a center to X1, then q1 to X2, then q2 to X0 gives a bijection. A permutation cycle of length \(j\) lifts to a zero-X-syndrome Z word of weight \(3j\) supported on types 0,1,2. Each q6, originally incident to X0, X1 and X2, gives a column with three center occurrences. Binary addition cancels repeated endpoints. Call the number of permutation cycles \(c\). Let \(W\) be the binary \(c\times m\) matrix of q6 columns after also identifying the centers in each cycle.
# 
# There is a disjoint collection of zero-Z-syndrome X words on types \(B=\{3,5,7\}\), with precisely the same cycle lengths and weight \(3j\) for each. To verify equality even when four-fold overlaps switch their local pairing, let \(F_i\) map Z0 sheets to X0 sheets through physical type \(i\) for \(i=0,2,3,5\). These four maps are bijections. In the q0,q1,q2 triangle the segments through X1 and X2 use sites of the same lifted Z0: its overlaps with X1 and X2 each have only two possible sites, and must be even. Consequently the center permutation has the form \(a=F_2F_0^{-1}\). For the q3,q4,q5 triangle in the X parity sector the permutation is \(b=F_5F_3^{-1}\). For each Z0 sheet \(z\), commutation with every X0 gives
# \[
#  e_{F_0(z)}+e_{F_2(z)}=e_{F_3(z)}+e_{F_5(z)} .
# \]
# Whenever the left edge is not a loop, the two unordered endpoint pairs coincide. A left loop pairs with a right loop, whose position may differ. The nonloop undirected edge multisets are thus identical, including the parallel edges from two-cycles. Each permutation consists of disjoint cycles, so the nonloop cycle lengths and the number of fixed points agree. Finally the q3,q7,q5 triangle in the Z parity sector uses paths in lifted X0 rows. Its permutation is \(F_5^{-1}F_3\), conjugate to \(b^{-1}\). This proves the assertion. Different B cycles use disjoint physical qubits. They commute with every Z check because each path closes and the three data types have parity degree two.
# 
# ## 2. Short dual cycles control the number of independent parity constraints
# 
# Fix an integer \(r\ge1\). Call a length \(j\le r\) short. Write \(c=c_s+c_l\), so \(c_l\le m/r\). If a short dual B cycle is a logical X word, \(D\le3r\). Otherwise the \(c_s\) disjoint dual words are independent X stabilizers supported inside B.
# 
# The row rank of the syndrome submatrix restricted to Q is
# \[
#  \operatorname{rank}(H_X|_Q)=2m+(m-c)+\operatorname{rank}W.
# \]
# The first term comes from the forest edges. After its contraction, q1 spans the even-sum subspace on each permutation cycle, giving the second term. The remaining quotient of the q6 column span has parity matrix W.
# 
# Now express any X stabilizer supported inside B as a sum of measured X rows with coefficient arrays \(x_0,\ldots,x_4\). Vanishing on Q confines \(x_0,x_1,x_2\) to the left kernel of \(H_X|_Q\) with those three row fibers, of dimension \(c-\operatorname{rank}W\). Vanishing on q8 determines \(x_3\) from \(x_1,x_2\), through the three incidence matchings of rows 1,2,3. Vanishing on q9 similarly determines \(x_4\) from \(x_1,x_2\). The space of such coefficient tuples therefore has dimension at most \(c-\operatorname{rank}W\), even if measured rows are dependent. Its image contains the \(c_s\) independent short stabilizers. Hence
# \[
#  \operatorname{rank}W \le c-c_s=c_l\le m/r.
# \]
# 
# ## 3. Converting small even covers to physical errors
# 
# Leave each short cycle as a single bin. In every long cycle partition consecutive vertices into bins of at most \(r\) vertices. There are at most \(m/r+c_l\le2m/r\) long-cycle bins. In the matrix of q6 endpoint parities, the short-bin rows are a subset of W. Keep a linear basis of those rows and all the long-bin rows. At most \(3m/r\) rows are retained. A selected set of q6 columns which sums to zero on the retained rows sums to zero on every original bin. Each retained column has at most three ones.
# 
# Select original high columns whose retained endpoints have even parity in every bin. Let \(t\) be their number. Within each *original* bin, pair up their odd endpoints and connect each pair by a path along q1 edges. A bin is connected and has diameter at most \(r\). Across all bins there are at most \(3t\) odd endpoints. The additional number of q1 edges used is at most \(3rt\), a loose bound allowing cancellations. Undo the original star contractions. Every activated q6 or q1 has at most two leaf syndromes, which can be corrected with the corresponding q0 and q2 forest edges. The resulting physical Z word has zero syndrome, lies on Q, contains exactly the \(t\) selected q6 sites and has weight at most \(3(1+3r)t\). This argument restores all omitted short-bin parities before routing. No routes are introduced between separate cycles.
# 
# We use Theorems 1.2 and 3.1 of Hsieh, Kothari and Mohanty with uniformity three and fixed theorem parameter six. There are absolute constants \(C_0,C_1\) such that any simple three-uniform hypergraph on \(b\) vertices with at least \(C_0 b^{3/2}\log(2b)\) edges has a nonempty set of at most \(C_1\log(2b)\) distinct edges with even degree at every vertex, for all sufficiently large \(b\). Bounded \(b\) can instead be treated by pigeonhole on the column types. [Original theorems, pp. 3, 11](https://arxiv.org/pdf/2207.10850) · [SODA publication](https://doi.org/10.1137/1.9781611977554.ch89)
# 
# Pad each column to weight three by appending the first \(3-\mathrm{weight}\) of three fixed fresh dummy vertices. An even set of padded columns also has even retained syndrome. If two padded triples coincide take those two distinct physical q6 columns. Otherwise the remaining triples form a simple hypergraph on \(b\le3m/r+3\) vertices, to which the theorem applies.
# 
# Choose \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\) with a sufficiently large fixed \(A\). For all sufficiently large \(m\), the threshold \(C_0 b^{3/2}\log(2b)\) is below \(m/4\). Thus, whenever more than \(m/4\) q6 columns remain, one can find a physical Z word on Q of weight \(O(r\log(2m))\). Record it and delete one of its selected q6 columns from the candidate pool. Each recorded word has a q6 pivot absent from every later word. All recorded words are linearly independent, whether or not any other q6 repeats. This produces at least \(m-\lfloor m/4\rfloor\) independent bounded-weight words. The same bin partition and row dependencies apply after every deletion.
# 
# ## 4. The four-type region cannot absorb all these words as stabilizers
# 
# Consider a Z stabilizer supported on Q. Its generating coefficients \(z_0,\ldots,z_4\) vanish collectively on each of q3, q4, q5, q8 and q10. The q5 condition determines \(z_0\) from \(z_4\) by a permutation. The q3 condition determines \(z_3\) from \(z_0\) by another permutation. The q10 condition determines \(z_1\) from \(z_3,z_4\); q8 determines \(z_2\) from \(z_1,z_3\). The q4 condition is now a sum of three permutation matrices applied to \(z_4\), one term from each of \(z_0,z_3,z_4\). In the resulting \(m\times m\) binary matrix every column is nonzero by odd parity, and every row has weight at most three. A spanning row basis must cover every column, so its rank is at least \(\lceil m/3\rceil\). The space of physical Z stabilizers supported on Q therefore has dimension at most \(\lfloor2m/3\rfloor\).
# 
# At least one of the independently recorded words represents a logical Z operator. Combining its bound with the initial short-X-cycle case proves the theorem. Adjust the final constant for the finitely many smaller covers. The bound compares two potentially different sectors and need only constrain their minimum.
# 
# ## Replay
# 
# The finite rank cap is sharp. In the supplied connected 36-qubit example one orientation has three one-vertex accumulator orbits but aggregate rank one. The two redundant short-bin rows can be dropped, and the verifier lifts two independent six-site logical words after that deletion. With X and Z interchanged, the space of stabilizers supported on Q has dimension two, attaining \(2m/3\). Sector interchange here also exchanges data types 1 with 6 and 4 with 7. On the independently supplied 32,928-qubit physical matrices both sectors have 196 accumulator cycles of length 14 and aggregate rank 196. These finite checks use direct physical row elimination.
# 
# The quick command is `python3 verify_ceiling.py` (Python 3.10 or later, standard library). It tests the seed, a connected double, the 36-qubit rank example and every normalized legal four-matching assignment on up to four sheets. Sixty of the 88 legal assignments on four sheets change their coincidence pattern between sheets. Pass additional physical JSON matrices with repeated `--matrix` arguments. The program reconstructs cycle lengths from both parity matrices, verifies the two rank inequalities, tests physical stabilizer membership, and routes words from the compressed columns. The file `physical_checks.json` records the above tests together with the 96-, 288- and 32,928-qubit matrices from the finite figure-eight studies. The cited hypergraph theorem supplies the asymptotic existence step.
# 
# 
# # Independent audit of the figure-eight cover distance theorem
# 
# The argument in `FIGURE_EIGHT_DISTANCE_CEILING.md` establishes a uniform upper bound
# 
# \[
# D \le C m^{1/3} [\log(2m)]^{5/3}
# \]
# 
# for every commuting \(m\)-sheet Tanner cover of the specific 12-qubit presentation listed there. I checked the combinatorial argument independently from the finite searches. The result applies to the minimum of the two CSS sector distances, permits disconnected covers and leaves the separate sector bounds open. An arbitrary change of stabilizer generating rows before taking a cover generally gives a different presentation. Every cover considered here has at least \(2m\) logical qubits by the number of listed check rows. These statements do not address a different seed or prove a threshold for any code.
# 
# ## Incidences and the matching of cycle lengths
# 
# The pure Z cycles in X parity use `0,1,2`. Each lifted Z0 joins its sites 0 and 1 at a common X1 sheet and its sites 1 and 2 at a common X2 sheet. These identifications follow because the relevant pairs of check types have exactly two common sites and their lifted rows commute. Writing \(F_i:Z0\to X0\) for the perfect matching through site \(i\), the permutation on X0 sheets is \(F_2F_0^{-1}\). The X-parity cycles on `3,4,5` similarly give \(F_5F_3^{-1}\).
# 
# For each fixed Z0 sheet, the symmetric difference of its two unordered endpoint pairs on X0 is empty. If the first pair has distinct endpoints, the second has exactly the same unordered pair. If the first is a loop, so is the second, potentially at another sheet. The entire undirected nonloop multigraph is common to the two permutations. It retains parallel edges from two-cycles. All fixed points account for the remaining vertices. Therefore both permutations have the same full cycle spectrum. Pure X cycles in Z parity on `3,7,5` have permutation \(F_5^{-1}F_3\), conjugate to the inverse of the second permutation. This part requires only lifted check commutation and survives sheet-dependent choices at fourfold overlaps.
# 
# ## Rank, support and the nontrivial logical word
# 
# Let \(Q=\{0,1,2,6\}\), let \(c\) count the cycles of the first permutation and let \(W\) be the matrix of type-6 endpoints summed on each cycle. In the X parity graph, the low columns form a graph on \(3m\) vertices with \(c\) components. Its incidence space is precisely the subspace of even parity on each component. The remaining columns contribute exactly \(\operatorname{rank}W\) in the quotient. Thus \(H_X|_Q\) has rank \(3m-c+\operatorname{rank}W\).
# 
# Each short dual cycle contributes a nonzero X word on its own set of `3,5,7` sites. If one is outside the X stabilizers its weight is at most \(3r\). Otherwise all \(c_s\) words are independent stabilizers. A coefficient vector producing such a stabilizer has its X0,X1,X2 entries in a space of dimension \(c-\operatorname{rank}W\) by vanishing on \(Q\). The equations on sites 8 and 9 determine its X3 and X4 entries. Taking the image can only reduce dimension, including when the generators are dependent. Hence \(\operatorname{rank}W\le c-c_s\le m/r\).
# 
# In the other sector, the equations for a Z stabilizer with support inside \(Q\) can be solved in the order 5,3,10,8 for the Z0,Z3,Z1,Z2 coefficients using the Z4 coefficients as parameters. The additional equation on site 4 becomes \((P_1+P_2+P_3)z_4=0\) for three permutation matrices. Every column of the sum has odd parity and is nonzero. Each row of the sum has at most three ones. The union of the supports of a row basis contains every column, so the rank is at least \(\lceil m/3\rceil\). Thus supported Z stabilizers have dimension at most \(\lfloor2m/3\rfloor\).
# 
# ## Small even covers and their physical lifts
# 
# The short-cycle aggregate rows form a subset of \(W\). Retaining one basis for these rows and all at most \(2m/r\) long-cycle bin rows leaves at most \(3m/r\) binary rows. Deleting dependent short-bin rows preserves every parity constraint even after some high columns are subsequently withheld. A high column in the compressed matrix has at most three distinct active rows. Padding to a triple with fixed fresh dummy coordinates imposes extra constraints only. Repeated triples immediately yield a two-column zero sum.
# 
# Hsieh, Kothari and Mohanty, Theorem 3.1, applies to the distinct triples with uniformity \(k=3\) and the theorem's auxiliary parameter set to six. This obeys its precise lower limit \(2k\). For vertex count \(b\) above a fixed constant, the remaining hypotheses follow from at least \(C_0b^{3/2}\log(2b)\) edges. Its nonempty even cover has \(O(\log(2b))\) distinct edges. If \(b\) stays below that constant, only finitely many different triples exist and two must repeat when the number of candidate columns grows. [Original Theorem 3.1, page 11](https://arxiv.org/pdf/2207.10850#page=11)
# 
# Take \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\). Then \(b\le 3m/r+3\) and, for large \(m\), \(b^{3/2}\log(2b)\le O(A^{-3/2})m\). Choosing \(A\) sufficiently large supplies the theorem whenever more than \(m/4\) candidate high columns remain. For \(t\) selected type-6 sites, the at most \(3t\) odd endpoints pair inside the original bins. Correct them along the contracted cycle segments of length at most \(r\), then resolve the at most two leaf syndromes per activated type-1 or type-6 site by its incident forest edges. This gives a zero-syndrome Z word of weight at most \(3(1+3r)t\). Its exact projection onto type 6 is the selected column set.
# 
# Removing one type-6 pivot of each word yields \(m-\lfloor m/4\rfloor\) independent physical words. The earliest word appearing in any putative dependence has a pivot absent from all later words. This count exceeds \(\lfloor2m/3\rfloor\), so at least one of these individual bounded-weight words represents a nonzero logical class. Together with the earlier short-X-word alternative this proves the claimed uniform ceiling. Finitely many small \(m\) can be absorbed into the constant using \(D\le12m\). The theorem supplies an asymptotic upper bound with an unspecified constant. It makes no claim that a particular finite upper bound is attained.
# 
# ## Independent exhaustive finite check
# 
# `figure_eight_binary_audit.py` uses only the ten original bitmasks. It exhausts all commuting double covers modulo independent sheet swaps at the twelve data and ten check fibers. The 60 incidences admit a 21-edge spanning-tree gauge. In the remaining 39 matching bits the 25 binary commutation equations have rank 25, leaving 14 free binary choices. Each of the resulting 16,384 covers was physically reconstructed and checked for commutation, both cycle spectra, the rank identity, the short-cycle alternative and the dimension of supported Z stabilizers. This computation is separate from the asymptotic proof.
# 
# | Double-cover quantity | Exact count |
# |---|---:|
# | Two length-one branch cycles | 8,192 |
# | One length-two branch cycle | 8,192 |
# | Rank of \(W\) equal to one | 8,192 |
# | Rank of \(W\) equal to two | 8,192 |
# | No Z stabilizer supported inside \(Q\) | 16,384 |
# 
# Replay from this directory with `python3 figure_eight_binary_audit.py` under Python 3.10 or newer. The recorded output is `figure_eight_binary_results.json`.
# 
# 
# ### Sharp finite comparison for the 96-site descendant
# 
# 
# Choose a spanning tree of the bipartite Tanner graph on 96 data types and 80 check types. Independent sheet relabellings make its 175 edge labels zero. The 305 other incidences give generators of a free abelian group. For X row i, Z row j and shared data type q, let the transport along their two incidences be the X edge label minus the Z edge label. Commutation of every physical check pair says that each transport value occurs an even number of times in their overlap, since in a regular abelian action one transport specifies the relative sheets.
# 
# There are 292 pairs of base rows sharing two sites and six sharing four. A two-site pair gives one equality of transports. The four transports of a four-site pair have at least one of three perfect matchings into equal pairs. Thus every commuting abelian lift factors through at least one of 3^6 = 729 presented abelian groups. Coinciding transport values can admit several matchings. Every finite connected cover with abelian monodromy has this regular form because the effective abelian permutation group acts transitively and faithfully. All its point stabilizers coincide, so faithfulness makes them trivial.
# 
# `sixteen_templates.json` contains two lists of 16 qubit occurrences and their explicit incidence pairings, one for each error sector. In each list the mod-two projection onto the 96 data types has weight 14, commutes with the opposite checks and lies outside the same-sector stabilizer span. The replay directly verifies all three facts. Each occurrence is paired exactly once at every relevant opposite check. In a pairing between data occurrences a and b at a check h, the required sheet displacement equals the label on (h,b) minus that on (h,a). Assign one arbitrary sheet per connected component of this pairing graph. All remaining occurrences can be placed consistently if the displacement around every closed walk vanishes.
# 
# `verify_ceiling.py` computes a spanning set of these cycle conditions and verifies that every condition vanishes in each of the 729 finitely presented abelian groups. It uses substitutions with unit integer coefficients and Euclidean **unimodular integer** row and column operations, also transforming the test coordinates. Divisibility by the diagonal relations and zero entries in the free coordinates certify vanishing, including finite torsion. Paired incidences therefore meet the same lifted check. Occurrences falling on the same data qubit cancel in pairs. Every lifted stabilizer projects into the parent stabilizer span, whereas the binary projection of this support equals the given 14-site parent logical. The resulting pure error is logical and has weight at most 16 in both sectors. Exact distance 16 for the cyclic 71-sheet example proves sharpness.
# 
# An independent bound follows from maximal minors. In a parity submatrix touching exactly r checks on r+1 selected data columns, the determinants after deleting each column form a kernel word over the commutative group algebra in characteristic two. A perfect matching contributes one group element. If the vector of their parities on the parent is logical, so is the cover word. The supplied minors give bounds 11 in both sectors of the original 12-qubit presentation, and bounds 22 and 20 for the 96-qubit presentation. In 648 of the 729 pairing systems, matching terms cancel in a 96-parent Z minor to give the stronger bound 10. The remaining 81 systems have pairing option zero at both indices 2 and 3 under the file's lexicographic enumeration. A single physical code can satisfy multiple systems.
# 
# 
# The attached nonabelian control is [[12000,2000,19]], with X and Z distance both 19. The full command replays two independent distance searches in each sector. To export its public sparse physical matrices and logical witnesses, run this evidence file with --emit-matrix OUTPUT.json. The file must be new.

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

RUNS = [['all_covers/verify_ceiling.py', '--matrix', '../abelian/PHYS_0001_288_48_7_sparse.json'], ['abelian/verify_ceiling.py'], ['abelian/verify_covers.py', '--case', 'cyclic71'], ['abelian/verify_covers.py', '--case', 'heisenberg5b'], ['double/verify_double.py']]
FULL_RUNS = [['all_covers/figure_eight_binary_audit.py'], ['abelian/verify_covers.py', '--case', 'cyclic71', '--full'], ['abelian/verify_covers.py', '--case', 'heisenberg5b', '--full']]
INDEX = {'abelian/PHYS_0001_288_48_7_sparse.json': ('utf8', '4fe36e4a9bcf0ff36cd6ff0f5e37e65a4ef84fac7971bc0f6aec294bd63b0df7', 6188), 'abelian/base96.json': ('utf8', 'a495c7126f0bf18a4c877fe0e5acdd02eb4b9de540eb518ada3e3535e123f97e', 5946), 'abelian/cofactor_certificates.json': ('utf8', 'f722847d2717a2a1246c0b2e531fa43f135d1d1bb609bac44ede85c0d4375541', 1640), 'abelian/plain_distance.cpp': ('utf8', '4193a16767c2ecf5e1162412cb91b2b73bc1988fe105ac0b775cb5ec3b76248c', 4980), 'abelian/search_records.json': ('utf8', 'fd4d0a076a02d2ed6d884f9c99639f554b3b2f0aa0220e8ef41fb3c3ec82c72d', 595), 'abelian/shorten_distance.cpp': ('utf8', 'b5b3e06f8b8ca1a1c33cede66660c9f9481b3647fb80a89e3b4c911f87d6a821', 5077), 'abelian/sixteen_templates.json': ('utf8', '7904f7d3408754032aa3260a638043e66b78474e89b113d5ed791f45daf61e2f', 2270), 'abelian/verify_ceiling.py': ('utf8', '3c43412736ebca48c1d138c67028a421be685d368f9f51b35fd60bbc633f1bf7', 8388), 'abelian/verify_covers.py': ('utf8', '3b87c4aaf11562236e882cbef98ec34c1f6c3c720d8b28dbc1741287df2a9391', 6264), 'abelian/voltage_certificates.json': ('utf8', '49e4398b01ca796f8c7b825f98251453a97a7c5ef7e69d49a451c0b5c8be5131', 15254), 'all_covers/FIGURE_EIGHT_DISTANCE_CEILING.md': ('utf8', '4c6ba36df80cc6c397ed3c059c54bf5d2a835d9f34106a54bd6420f068aa0795', 10586), 'all_covers/FIGURE_EIGHT_PROOF_AUDIT.md': ('utf8', '8f4481054a76b37ae49ab197e8bed0435fa0f1395f1391cc76bdb236987c31d2', 7218), 'all_covers/figure_eight_binary_audit.py': ('utf8', '320802e39df5d2356daac000a12b1bd0ffd6e061dbe487c014c9849443be880f', 5176), 'all_covers/figure_eight_binary_results.json': ('utf8', 'eec070c762ae748338067f0b95b5203c72c671135ba79ae4c70e786d953d7a33', 387), 'all_covers/physical_checks.json': ('utf8', '78937d8aa0a4f29c5b29f335cf2e3d3ffb25aa527881cbd728b8cc35737d0ab6', 6737), 'all_covers/verify_ceiling.py': ('utf8', '9f3d80270eb996ef1929af82a328e73b49a064f8ac080b610d26b454e173dec7', 11569), 'abelian/cover_projection.cpp': ('utf8', 'ac39feaf307561b7fd223c1063ecacce03e2e6d5ad30b161e867014c08fc7a86', 6260), 'abelian/cover_projection_reference.py': ('utf8', 'd0ec7f3bdfa915f6792723a5b3a4541f5bcf5ab2140d02648700f29bdb50bb9e', 5296), 'abelian/inheritance_records.json': ('utf8', 'd51770880e23d21a35e7f4deec391d7df1bbfbea8855bdfaa34630c1cd1199ab', 1334), 'abelian/verify_inherited.py': ('utf8', '11b981ab13695097f28117b8241fffb8a4e610d115ccfad97457f6f07d3b0da0', 1997), 'double/double_signs.json': ('utf8', 'ea266ffcd67dbcb1abd5ec6ce8f0e180bbeee7b1932d8cdfb3ec005fb3ef983c', 23468), 'double/enumerate_words.cpp': ('utf8', 'b5b3e06f8b8ca1a1c33cede66660c9f9481b3647fb80a89e3b4c911f87d6a821', 5077), 'double/native_x_words.txt': ('utf8', 'e5876e017ecd88004adea379d490f81ad6db3cb3dc21d90f5cf35aabebac913e', 1706), 'double/native_z_words.txt': ('utf8', '79c38c6870ff95413376609c5978fd651153c64d0c4fe07d743e62bc787d877c', 1995), 'double/parent_12000_sparse.json': ('utf8', '5f68921e69b16683ea41b14f98e5bdf5d9307a57fcb2c74aad4caf5b17ebcb3d', 328123), 'double/upper_witnesses.json': ('utf8', 'af24516fe95e3abad6fe14623ba2ecef0b17e5f4c3e9ad721da3b26d23de6782', 623), 'double/verify_double.py': ('utf8', '663b3384b545239463f0d42f6c69a7949d43da883af4eaa05b86cfea485e4fa6', 10192), 'double/cover_projection.cpp': ('utf8', 'ac39feaf307561b7fd223c1063ecacce03e2e6d5ad30b161e867014c08fc7a86', 6260)}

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
        raw = bytes.fromhex(body) if mode=='hex' else body.encode('utf-8')[:size]
        assert len(raw)==size and hashlib.sha256(raw).hexdigest()==digest, name
        path=root/unit
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_bytes(raw)

def main():
    opts=argparse.ArgumentParser()
    opts.add_argument('--full',action='store_true')
    opts.add_argument('--emit-matrix',type=Path,help='write the 12,000-qubit distance-19 example to a new sparse JSON file')
    opts.add_argument('--emit-double',type=Path,help='export the connected 24,000-qubit double to a new JSON file')
    opts.add_argument('--replay-descent',action='store_true',help='rerun both exhaustive 19-site censuses and the two all-cover cutoffs')
    args=opts.parse_args()
    if args.emit_matrix and args.emit_double:
        opts.error('Select one matrix to export per invocation.')
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        restore(root)
        if args.emit_double:
            generation=root/'double/verify_double.py'
            generated=root/'double.json'
            subprocess.run([sys.executable,str(generation),'--emit',str(generated)],cwd=generation.parent,check=True)
            with args.emit_double.open('xb') as destination:
                destination.write(generated.read_bytes())
            print('Exported the 24,000-qubit double and bounded-distance witnesses.')
            return
        if args.replay_descent:
            for name,flags in [('double/verify_double.py',['--full'])]:
                runner=root/name
                subprocess.run([sys.executable,str(runner),*flags],cwd=runner.parent,check=True)
            print('Reproduced the minimum-word census and all-cover distance floor.')
            return
        if args.emit_matrix:
            program=root/'abelian/verify_covers.py'
            generated=root/'physical.json'
            subprocess.run([sys.executable,str(program),'--case','heisenberg5b','--emit',str(generated)],cwd=program.parent,check=True)
            with args.emit_matrix.open('xb') as destination:
                destination.write(generated.read_bytes())
            print('Exported the physical [[12000,2000,19]] check matrices and witnesses.')
            return
        for rel,*arguments in RUNS + (FULL_RUNS if args.full else []):
            program=root/rel
            subprocess.run([sys.executable,str(program),*arguments],cwd=program.parent,
                           env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',PYTHONUTF8='1'),check=True)
    print('Public certificate replay passed.')

if __name__=='__main__':main()


# BEGIN MEMBER  abelian/PHYS_0001_288_48_7_sparse.json
#|{"n":288,"k":48,"d_X_lower":7,"d_Z_lower":7,"d_X_upper":7,"d_Z_upper":7,"index_base":0,"lift_degree_from_96":3,"root_12_projection_divisor":24,"indexing":"For data and for each check sector, index // lift_degree_from_96 gives the 96-site parent type. index // root_12_projection_divisor gives the original 12-site type.","X":[[0,48,72,120,144,168],[1,49,73,121,145,169],[2,50,74,122,146,170],[3,51,75,123,147,171],[4,52,76,124,148,172],[5,53,77,125,149,173],[6,54,78,126,150,174],[7,55,79,127,151,175],[8,56,80,128,152,176],[9,57,81,129,153,177],[10,58,82,130,154,178],[11,59,83,131,155,179],[12,60,84,132,156,180],[13,61,85,133,157,181],[14,62,86,134,158,182],[15,63,87,135,159,183],[16,64,88,136,160,184],[17,65,89,137,161,185],[18,66,90,138,162,186],[19,67,91,139,163,187],[20,68,92,140,164,188],[21,69,93,141,165,189],[22,70,94,142,166,190],[23,71,95,143,167,191],[0,24,156,192,216,240],[1,25,157,193,217,241],[2,26,158,194,218,242],[3,27,159,195,219,243],[4,28,160,196,220,244],[5,29,161,197,221,245],[6,30,162,198,222,246],[7,31,163,199,223,247],[8,32,164,200,224,248],[9,33,165,201,225,249],[10,34,166,202,226,250],[11,35,167,203,227,251],[12,36,145,204,228,252],[13,37,146,205,229,253],[14,38,144,206,230,254],[15,39,148,207,231,255],[16,40,149,208,232,256],[17,41,147,209,233,257],[18,42,151,210,234,258],[19,43,152,211,235,259],[20,44,150,212,236,260],[21,45,154,213,237,261],[22,46,155,214,238,262],[23,47,153,215,239,263],[24,66,153,195,234,264],[25,67,154,196,235,265],[26,68,155,197,236,266],[27,70,152,192,238,267],[28,71,150,193,239,268],[29,69,151,194,237,269],[30,62,147,200,231,270],[31,60,148,198,232,271],[32,61,149,199,233,272],[33,64,146,203,230,273],[34,65,144,201,228,274],[35,63,145,202,229,275],[36,56,165,214,218,276],[37,54,166,215,216,277],[38,55,167,213,217,278],[39,57,164,210,221,279],[40,58,162,211,219,280],[41,59,163,212,220,281],[42,50,159,206,226,282],[43,48,160,204,227,283],[44,49,161,205,225,284],[45,52,158,208,224,285],[46,53,156,209,222,286],[47,51,157,207,223,287],[72,96,175,200,260,266],[73,97,176,198,258,264],[74,98,174,199,259,265],[75,99,179,201,261,269],[76,100,177,202,262,267],[77,101,178,203,263,268],[78,102,169,196,256,271],[79,103,170,197,257,272],[80,104,168,195,255,270],[81,105,171,192,252,274],[82,106,172,193,253,275],[83,107,173,194,254,273],[84,108,186,210,247,287],[85,109,187,211,248,285],[86,110,188,212,246,286],[87,111,190,214,251,283],[88,112,191,215,249,284],[89,113,189,213,250,282],[90,114,182,207,244,281],[91,115,180,208,245,279],[92,116,181,209,243,280],[93,117,184,206,240,277],[94,118,185,204,241,278],[95,119,183,205,242,276],[96,138,182,234,255,287],[97,139,180,235,256,285],[98,140,181,236,257,286],[99,142,185,238,252,283],[100,143,183,239,253,284],[101,141,184,237,254,282],[102,134,187,232,258,279],[103,132,188,233,259,280],[104,133,186,231,260,281],[105,136,190,228,261,278],[106,137,191,229,262,276],[107,135,189,230,263,277],[108,128,170,219,248,270],[109,126,168,220,246,271],[110,127,169,221,247,272],[111,129,173,216,249,274],[112,130,171,217,250,275],[113,131,172,218,251,273],[114,122,174,222,243,264],[115,120,175,223,244,265],[116,121,176,224,245,266],[117,124,177,225,242,269],[118,125,178,226,240,267],[119,123,179,227,241,268]],"Z":[[0,24,66,72,96,138],[1,25,67,73,97,139],[2,26,68,74,98,140],[3,27,70,75,99,142],[4,28,71,76,100,143],[5,29,69,77,101,141],[6,30,62,78,102,134],[7,31,60,79,103,132],[8,32,61,80,104,133],[9,33,64,81,105,136],[10,34,65,82,106,137],[11,35,63,83,107,135],[12,36,56,84,108,128],[13,37,54,85,109,126],[14,38,55,86,110,127],[15,39,57,87,111,129],[16,40,58,88,112,130],[17,41,59,89,113,131],[18,42,50,90,114,122],[19,43,48,91,115,120],[20,44,49,92,116,121],[21,45,52,93,117,124],[22,46,53,94,118,125],[23,47,51,95,119,123],[0,34,144,206,226,240],[1,35,145,204,227,241],[2,33,146,205,225,242],[3,30,147,209,222,243],[4,31,148,207,223,244],[5,32,149,208,224,245],[6,28,150,212,220,246],[7,29,151,210,221,247],[8,27,152,211,219,248],[9,24,153,215,216,249],[10,25,154,213,217,250],[11,26,155,214,218,251],[12,46,156,192,238,252],[13,47,157,193,239,253],[14,45,158,194,237,254],[15,42,159,195,234,255],[16,43,160,196,235,256],[17,44,161,197,236,257],[18,40,162,198,232,258],[19,41,163,199,233,259],[20,39,164,200,231,260],[21,36,165,201,228,261],[22,37,166,202,229,262],[23,38,167,203,230,263],[24,60,156,198,222,264],[25,61,157,199,223,265],[26,62,158,200,224,266],[27,63,159,202,226,267],[28,64,160,203,227,268],[29,65,161,201,225,269],[30,66,162,195,219,270],[31,67,163,196,220,271],[32,68,164,197,221,272],[33,69,165,194,218,273],[34,70,166,192,216,274],[35,71,167,193,217,275],[36,49,145,205,229,276],[37,50,146,206,230,277],[38,48,144,204,228,278],[39,52,148,208,232,279],[40,53,149,209,233,280],[41,51,147,207,231,281],[42,55,151,213,237,282],[43,56,152,214,238,283],[44,54,150,215,239,284],[45,58,154,211,235,285],[46,59,155,212,236,286],[47,57,153,210,234,287],[72,109,168,200,248,270],[73,110,169,198,246,271],[74,108,170,199,247,272],[75,112,171,201,249,274],[76,113,172,202,250,275],[77,111,173,203,251,273],[78,114,174,196,244,265],[79,115,175,197,245,266],[80,116,176,195,243,264],[81,117,177,192,240,267],[82,118,178,193,241,268],[83,119,179,194,242,269],[84,97,180,210,258,279],[85,98,181,211,259,280],[86,96,182,212,260,281],[87,100,183,214,262,276],[88,101,184,215,263,277],[89,99,185,213,261,278],[90,104,186,207,255,287],[91,102,187,208,256,285],[92,103,188,209,257,286],[93,107,189,206,254,282],[94,105,190,204,252,283],[95,106,191,205,253,284],[96,127,175,223,247,287],[97,128,176,224,248,285],[98,126,174,222,246,286],[99,131,179,227,251,283],[100,129,177,225,249,284],[101,130,178,226,250,282],[102,121,169,221,245,279],[103,122,170,219,243,280],[104,120,168,220,244,281],[105,123,171,217,241,278],[106,124,172,218,242,276],[107,125,173,216,240,277],[108,138,186,231,255,270],[109,139,187,232,256,271],[110,140,188,233,257,272],[111,142,190,228,252,274],[112,143,191,229,253,275],[113,141,189,230,254,273],[114,134,182,234,258,264],[115,132,180,235,259,265],[116,133,181,236,260,266],[117,136,184,237,261,269],[118,137,185,238,262,267],[119,135,183,239,263,268]],"logical_witnesses":{"X":[6,67,78,139,174,246,271],"Z":[6,86,90,126,138,182,246]}}
#|
# END MEMBER
# BEGIN MEMBER  abelian/base96.json
#|{
#|  "n": 96,
#|  "k": 16,
#|  "d_X": 6,
#|  "d_Z": 6,
#|  "index_base": 0,
#|  "X": [
#|    [
#|      0,
#|      16,
#|      24,
#|      40,
#|      48,
#|      56
#|    ],
#|    [
#|      1,
#|      17,
#|      25,
#|      41,
#|      49,
#|      57
#|    ],
#|    [
#|      2,
#|      18,
#|      26,
#|      42,
#|      50,
#|      58
#|    ],
#|    [
#|      3,
#|      19,
#|      27,
#|      43,
#|      51,
#|      59
#|    ],
#|    [
#|      4,
#|      20,
#|      28,
#|      44,
#|      52,
#|      60
#|    ],
#|    [
#|      5,
#|      21,
#|      29,
#|      45,
#|      53,
#|      61
#|    ],
#|    [
#|      6,
#|      22,
#|      30,
#|      46,
#|      54,
#|      62
#|    ],
#|    [
#|      7,
#|      23,
#|      31,
#|      47,
#|      55,
#|      63
#|    ],
#|    [
#|      0,
#|      8,
#|      52,
#|      64,
#|      72,
#|      80
#|    ],
#|    [
#|      1,
#|      9,
#|      53,
#|      65,
#|      73,
#|      81
#|    ],
#|    [
#|      2,
#|      10,
#|      54,
#|      66,
#|      74,
#|      82
#|    ],
#|    [
#|      3,
#|      11,
#|      55,
#|      67,
#|      75,
#|      83
#|    ],
#|    [
#|      4,
#|      12,
#|      48,
#|      68,
#|      76,
#|      84
#|    ],
#|    [
#|      5,
#|      13,
#|      49,
#|      69,
#|      77,
#|      85
#|    ],
#|    [
#|      6,
#|      14,
#|      50,
#|      70,
#|      78,
#|      86
#|    ],
#|    [
#|      7,
#|      15,
#|      51,
#|      71,
#|      79,
#|      87
#|    ],
#|    [
#|      8,
#|      22,
#|      51,
#|      65,
#|      78,
#|      88
#|    ],
#|    [
#|      9,
#|      23,
#|      50,
#|      64,
#|      79,
#|      89
#|    ],
#|    [
#|      10,
#|      20,
#|      49,
#|      66,
#|      77,
#|      90
#|    ],
#|    [
#|      11,
#|      21,
#|      48,
#|      67,
#|      76,
#|      91
#|    ],
#|    [
#|      12,
#|      18,
#|      55,
#|      71,
#|      72,
#|      92
#|    ],
#|    [
#|      13,
#|      19,
#|      54,
#|      70,
#|      73,
#|      93
#|    ],
#|    [
#|      14,
#|      16,
#|      53,
#|      68,
#|      75,
#|      94
#|    ],
#|    [
#|      15,
#|      17,
#|      52,
#|      69,
#|      74,
#|      95
#|    ],
#|    [
#|      24,
#|      32,
#|      58,
#|      66,
#|      86,
#|      88
#|    ],
#|    [
#|      25,
#|      33,
#|      59,
#|      67,
#|      87,
#|      89
#|    ],
#|    [
#|      26,
#|      34,
#|      56,
#|      65,
#|      85,
#|      90
#|    ],
#|    [
#|      27,
#|      35,
#|      57,
#|      64,
#|      84,
#|      91
#|    ],
#|    [
#|      28,
#|      36,
#|      62,
#|      70,
#|      82,
#|      95
#|    ],
#|    [
#|      29,
#|      37,
#|      63,
#|      71,
#|      83,
#|      94
#|    ],
#|    [
#|      30,
#|      38,
#|      60,
#|      69,
#|      81,
#|      93
#|    ],
#|    [
#|      31,
#|      39,
#|      61,
#|      68,
#|      80,
#|      92
#|    ],
#|    [
#|      32,
#|      46,
#|      60,
#|      78,
#|      85,
#|      95
#|    ],
#|    [
#|      33,
#|      47,
#|      61,
#|      79,
#|      84,
#|      94
#|    ],
#|    [
#|      34,
#|      44,
#|      62,
#|      77,
#|      86,
#|      93
#|    ],
#|    [
#|      35,
#|      45,
#|      63,
#|      76,
#|      87,
#|      92
#|    ],
#|    [
#|      36,
#|      42,
#|      56,
#|      73,
#|      82,
#|      90
#|    ],
#|    [
#|      37,
#|      43,
#|      57,
#|      72,
#|      83,
#|      91
#|    ],
#|    [
#|      38,
#|      40,
#|      58,
#|      74,
#|      81,
#|      88
#|    ],
#|    [
#|      39,
#|      41,
#|      59,
#|      75,
#|      80,
#|      89
#|    ]
#|  ],
#|  "Z": [
#|    [
#|      0,
#|      8,
#|      22,
#|      24,
#|      32,
#|      46
#|    ],
#|    [
#|      1,
#|      9,
#|      23,
#|      25,
#|      33,
#|      47
#|    ],
#|    [
#|      2,
#|      10,
#|      20,
#|      26,
#|      34,
#|      44
#|    ],
#|    [
#|      3,
#|      11,
#|      21,
#|      27,
#|      35,
#|      45
#|    ],
#|    [
#|      4,
#|      12,
#|      18,
#|      28,
#|      36,
#|      42
#|    ],
#|    [
#|      5,
#|      13,
#|      19,
#|      29,
#|      37,
#|      43
#|    ],
#|    [
#|      6,
#|      14,
#|      16,
#|      30,
#|      38,
#|      40
#|    ],
#|    [
#|      7,
#|      15,
#|      17,
#|      31,
#|      39,
#|      41
#|    ],
#|    [
#|      0,
#|      11,
#|      48,
#|      68,
#|      75,
#|      80
#|    ],
#|    [
#|      1,
#|      10,
#|      49,
#|      69,
#|      74,
#|      81
#|    ],
#|    [
#|      2,
#|      9,
#|      50,
#|      70,
#|      73,
#|      82
#|    ],
#|    [
#|      3,
#|      8,
#|      51,
#|      71,
#|      72,
#|      83
#|    ],
#|    [
#|      4,
#|      15,
#|      52,
#|      64,
#|      79,
#|      84
#|    ],
#|    [
#|      5,
#|      14,
#|      53,
#|      65,
#|      78,
#|      85
#|    ],
#|    [
#|      6,
#|      13,
#|      54,
#|      66,
#|      77,
#|      86
#|    ],
#|    [
#|      7,
#|      12,
#|      55,
#|      67,
#|      76,
#|      87
#|    ],
#|    [
#|      8,
#|      20,
#|      52,
#|      66,
#|      74,
#|      88
#|    ],
#|    [
#|      9,
#|      21,
#|      53,
#|      67,
#|      75,
#|      89
#|    ],
#|    [
#|      10,
#|      22,
#|      54,
#|      65,
#|      73,
#|      90
#|    ],
#|    [
#|      11,
#|      23,
#|      55,
#|      64,
#|      72,
#|      91
#|    ],
#|    [
#|      12,
#|      16,
#|      48,
#|      68,
#|      76,
#|      92
#|    ],
#|    [
#|      13,
#|      17,
#|      49,
#|      69,
#|      77,
#|      93
#|    ],
#|    [
#|      14,
#|      18,
#|      50,
#|      71,
#|      79,
#|      94
#|    ],
#|    [
#|      15,
#|      19,
#|      51,
#|      70,
#|      78,
#|      95
#|    ],
#|    [
#|      24,
#|      36,
#|      56,
#|      66,
#|      82,
#|      90
#|    ],
#|    [
#|      25,
#|      37,
#|      57,
#|      67,
#|      83,
#|      91
#|    ],
#|    [
#|      26,
#|      38,
#|      58,
#|      65,
#|      81,
#|      88
#|    ],
#|    [
#|      27,
#|      39,
#|      59,
#|      64,
#|      80,
#|      89
#|    ],
#|    [
#|      28,
#|      32,
#|      60,
#|      70,
#|      86,
#|      93
#|    ],
#|    [
#|      29,
#|      33,
#|      61,
#|      71,
#|      87,
#|      92
#|    ],
#|    [
#|      30,
#|      34,
#|      62,
#|      69,
#|      85,
#|      95
#|    ],
#|    [
#|      31,
#|      35,
#|      63,
#|      68,
#|      84,
#|      94
#|    ],
#|    [
#|      32,
#|      42,
#|      58,
#|      74,
#|      82,
#|      95
#|    ],
#|    [
#|      33,
#|      43,
#|      59,
#|      75,
#|      83,
#|      94
#|    ],
#|    [
#|      34,
#|      40,
#|      56,
#|      73,
#|      81,
#|      93
#|    ],
#|    [
#|      35,
#|      41,
#|      57,
#|      72,
#|      80,
#|      92
#|    ],
#|    [
#|      36,
#|      46,
#|      62,
#|      77,
#|      85,
#|      90
#|    ],
#|    [
#|      37,
#|      47,
#|      63,
#|      76,
#|      84,
#|      91
#|    ],
#|    [
#|      38,
#|      44,
#|      60,
#|      78,
#|      86,
#|      88
#|    ],
#|    [
#|      39,
#|      45,
#|      61,
#|      79,
#|      87,
#|      89
#|    ]
#|  ],
#|  "X_witness": [
#|    2,
#|    4,
#|    18,
#|    20,
#|    50,
#|    52
#|  ],
#|  "Z_witness": [
#|    6,
#|    9,
#|    22,
#|    26,
#|    50,
#|    65
#|  ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  abelian/cofactor_certificates.json
#|{
#|  "12": {
#|    "X": {
#|      "rows": [
#|        0,
#|        1,
#|        2
#|      ],
#|      "qubits": [
#|        0,
#|        1,
#|        2,
#|        6
#|      ],
#|      "permanents": [
#|        3,
#|        2,
#|        3,
#|        3
#|      ],
#|      "projected_logical": [
#|        0,
#|        2,
#|        6
#|      ],
#|      "weight_upper_bound": 11
#|    },
#|    "Z": {
#|      "rows": [
#|        0,
#|        1,
#|        2
#|      ],
#|      "qubits": [
#|        0,
#|        1,
#|        2,
#|        6
#|      ],
#|      "permanents": [
#|        3,
#|        3,
#|        3,
#|        2
#|      ],
#|      "projected_logical": [
#|        0,
#|        1,
#|        2
#|      ],
#|      "weight_upper_bound": 11
#|    }
#|  },
#|  "96": {
#|    "X": {
#|      "rows": [
#|        0,
#|        6,
#|        14,
#|        18,
#|        24,
#|        34,
#|        36
#|      ],
#|      "qubits": [
#|        6,
#|        22,
#|        24,
#|        40,
#|        46,
#|        54,
#|        56,
#|        90
#|      ],
#|      "permanents": [
#|        3,
#|        3,
#|        3,
#|        3,
#|        2,
#|        3,
#|        3,
#|        2
#|      ],
#|      "projected_logical": [
#|        6,
#|        22,
#|        24,
#|        40,
#|        54,
#|        56
#|      ],
#|      "weight_upper_bound": 22
#|    },
#|    "Z": {
#|      "rows": [
#|        2,
#|        4,
#|        10,
#|        18,
#|        28,
#|        36
#|      ],
#|      "qubits": [
#|        2,
#|        10,
#|        20,
#|        28,
#|        36,
#|        42,
#|        82
#|      ],
#|      "permanents": [
#|        3,
#|        3,
#|        3,
#|        3,
#|        3,
#|        3,
#|        2
#|      ],
#|      "projected_logical": [
#|        2,
#|        10,
#|        20,
#|        28,
#|        36,
#|        42
#|      ],
#|      "weight_upper_bound": 20
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  abelian/plain_distance.cpp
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
# BEGIN MEMBER  abelian/search_records.json
#|{
#|  "cyclic71": {
#|    "X": {
#|      "excluded_through": 15,
#|      "plain_exhaustive_nodes": 28076504,
#|      "shortening_exhaustive_nodes": 16169812
#|    },
#|    "Z": {
#|      "excluded_through": 15,
#|      "plain_exhaustive_nodes": 28418840,
#|      "shortening_exhaustive_nodes": 16595499
#|    }
#|  },
#|  "heisenberg5b": {
#|    "Z": {
#|      "excluded_through": 18,
#|      "plain_exhaustive_nodes": 714139871,
#|      "shortening_exhaustive_nodes": 362735345
#|    },
#|    "X": {
#|      "excluded_through": 18,
#|      "plain_exhaustive_nodes": 708765903,
#|      "shortening_exhaustive_nodes": 353557082
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  abelian/shorten_distance.cpp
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
# BEGIN MEMBER  abelian/sixteen_templates.json
#|[
#|  {
#|    "side": "X",
#|    "types": [
#|      0,
#|      7,
#|      11,
#|      13,
#|      17,
#|      22,
#|      25,
#|      31,
#|      35,
#|      37,
#|      41,
#|      47,
#|      54,
#|      55,
#|      57,
#|      57
#|    ],
#|    "matching": [
#|      [
#|        0,
#|        0,
#|        5
#|      ],
#|      [
#|        6,
#|        1,
#|        11
#|      ],
#|      [
#|        2,
#|        3,
#|        8
#|      ],
#|      [
#|        3,
#|        5,
#|        9
#|      ],
#|      [
#|        7,
#|        7,
#|        10
#|      ],
#|      [
#|        1,
#|        7,
#|        4
#|      ],
#|      [
#|        0,
#|        8,
#|        2
#|      ],
#|      [
#|        3,
#|        14,
#|        12
#|      ],
#|      [
#|        1,
#|        15,
#|        13
#|      ],
#|      [
#|        5,
#|        18,
#|        12
#|      ],
#|      [
#|        2,
#|        19,
#|        13
#|      ],
#|      [
#|        3,
#|        21,
#|        4
#|      ],
#|      [
#|        9,
#|        25,
#|        14
#|      ],
#|      [
#|        6,
#|        25,
#|        15
#|      ],
#|      [
#|        7,
#|        31,
#|        8
#|      ],
#|      [
#|        10,
#|        35,
#|        14
#|      ],
#|      [
#|        8,
#|        35,
#|        15
#|      ],
#|      [
#|        9,
#|        37,
#|        11
#|      ]
#|    ]
#|  },
#|  {
#|    "side": "Z",
#|    "types": [
#|      0,
#|      7,
#|      8,
#|      9,
#|      16,
#|      23,
#|      25,
#|      31,
#|      39,
#|      39,
#|      41,
#|      47,
#|      51,
#|      53,
#|      59,
#|      61
#|    ],
#|    "matching": [
#|      [
#|        0,
#|        0,
#|        4
#|      ],
#|      [
#|        6,
#|        1,
#|        10
#|      ],
#|      [
#|        12,
#|        3,
#|        14
#|      ],
#|      [
#|        13,
#|        5,
#|        15
#|      ],
#|      [
#|        1,
#|        7,
#|        5
#|      ],
#|      [
#|        7,
#|        7,
#|        11
#|      ],
#|      [
#|        0,
#|        8,
#|        2
#|      ],
#|      [
#|        3,
#|        9,
#|        13
#|      ],
#|      [
#|        1,
#|        15,
#|        12
#|      ],
#|      [
#|        2,
#|        16,
#|        12
#|      ],
#|      [
#|        3,
#|        17,
#|        5
#|      ],
#|      [
#|        4,
#|        22,
#|        13
#|      ],
#|      [
#|        6,
#|        25,
#|        14
#|      ],
#|      [
#|        8,
#|        31,
#|        15
#|      ],
#|      [
#|        7,
#|        31,
#|        9
#|      ],
#|      [
#|        11,
#|        33,
#|        15
#|      ],
#|      [
#|        8,
#|        39,
#|        10
#|      ],
#|      [
#|        9,
#|        39,
#|        14
#|      ]
#|    ]
#|  }
#|]
#|
# END MEMBER
# BEGIN MEMBER  abelian/verify_ceiling.py
#|"""Check individual minors and the 729 pairing-dependent abelian bounds."""
#|import argparse
#|import itertools
#|import json
#|from collections import Counter
#|from pathlib import Path
#|
#|HERE=Path(__file__).parent
#|
#|
#|def incidence(n,x,z):
#|    graph=list(range(n+len(x)+len(z))); vals={};free=0
#|    def find(i):
#|        while graph[i]!=i:
#|            graph[i]=graph[graph[i]];i=graph[i]
#|        return i
#|    for k,row in enumerate(x+z):
#|        for q in row:
#|            a,b=find(q),find(n+k)
#|            if a!=b:
#|                graph[a]=b;vals[k,q]={}
#|            else:
#|                vals[k,q]={free:1};free+=1
#|    return vals,free
#|
#|
#|def plus(a,b,scale=1):
#|    out=dict(a)
#|    for j,v in b.items():
#|        out[j]=out.get(j,0)+scale*v
#|        if out[j]==0:del out[j]
#|    return out
#|
#|
#|def square_equations(x,z,e):
#|    fixed=[];variants=[];names=[]
#|    for i,v in enumerate(x):
#|        for j,w in enumerate(z):
#|            pts=sorted(set(v)&set(w))
#|            if not pts:continue
#|            mapping=[plus(e[i,q],e[len(x)+j,q],-1) for q in pts]
#|            def d(a,b):return plus(mapping[a],mapping[b],-1)
#|            if len(pts)==2:fixed.append(d(0,1))
#|            else:
#|                assert len(pts)==4
#|                names.append((i,j,pts))
#|                variants.append([[d(0,1),d(2,3)],[d(0,2),d(1,3)],[d(0,3),d(1,2)]])
#|    return fixed,variants,names
#|
#|
#|def eliminate_unit_coefficients(relations,number):
#|    eq=[v.copy() for v in relations if v];g=set(range(number));steps=[]
#|    while True:
#|        freq=Counter(j for v in eq for j in v)
#|        options=[((len(v)-1)*(freq[j]-1),len(v),j,i) for i,v in enumerate(eq)
#|                 for j,a in v.items() if abs(a)==1]
#|        if not options:break
#|        _,_,j,i=min(options)
#|        v=eq.pop(i);sign=v.pop(j)
#|        sub={k:-sign*a for k,a in v.items()}
#|        steps.append((j,sub));g.remove(j)
#|        for t,row in enumerate(eq):
#|            coef=row.pop(j,0)
#|            if coef:eq[t]=plus(row,sub,coef)
#|        eq=[v for v in eq if v]
#|    out={j:{j:1} for j in g}
#|    for j,v in reversed(steps):
#|        w={}
#|        for k,a in v.items():w=plus(w,out[k],a)
#|        out[j]=w
#|    remaining=sorted(g)
#|    def project(w):
#|        a={}
#|        for j,t in w.items():a=plus(a,out[j],t)
#|        return [a.get(j,0) for j in remaining]
#|    return [project(v) for v in eq],project,len(g)
#|
#|
#|def diagonalize(matrix,n):
#|    # Integral unimodular row operations change a relation basis. The column
#|    # operations here change coordinates, so every one is applied to V as well.
#|    A=[r[:] for r in matrix];V=[[int(i==j) for j in range(n)] for i in range(n)]
#|    def swap(i,j):
#|        for r in A+V:r[i],r[j]=r[j],r[i]
#|    diag=[]
#|    for k in range(min(len(A),n)):
#|        options=[(abs(A[i][j]),i,j) for i in range(k,len(A)) for j in range(k,n) if A[i][j]]
#|        if not options:break
#|        _,i,j=min(options);A[i],A[k]=A[k],A[i];swap(j,k)
#|        while True:
#|            again=False
#|            for i in range(k+1,len(A)):
#|                if A[i][k]:
#|                    t=A[i][k]//A[k][k]
#|                    A[i]=[a-t*b for a,b in zip(A[i],A[k])]
#|                    if A[i][k]:
#|                        A[i],A[k]=A[k],A[i];again=True;break
#|            if again:continue
#|            for j in range(k+1,n):
#|                if A[k][j]:
#|                    t=A[k][j]//A[k][k]
#|                    for row in A+V:row[j]-=t*row[k]
#|                    if A[k][j]:
#|                        swap(j,k);again=True;break
#|            if not again:break
#|        diag.append(abs(A[k][k]))
#|    assert all(a==0 or i==j for i,row in enumerate(A) for j,a in enumerate(row))
#|    return diag,V
#|
#|
#|def pivots(rows):
#|    p={}
#|    for row in rows:
#|        x=sum(1<<i for i in row)
#|        while x and x.bit_length() in p:x^=p[x.bit_length()]
#|        if x:p[x.bit_length()]=x
#|    return p
#|
#|
#|def check_projected(coeff,J,rows,stabs):
#|    image=[q for q,v in zip(J,coeff) if v%2]
#|    assert all(len(set(h)&set(image))%2==0 for h in rows)
#|    mask=sum(1<<q for q in image);p=pivots(stabs)
#|    while mask and mask.bit_length() in p:mask^=p[mask.bit_length()]
#|    assert mask
#|    return image
#|
#|
#|def permutations(J,rows):
#|    active=[i for i,r in enumerate(rows) if set(r)&set(J)]
#|    assert len(active)+1==len(J)
#|    def check(which,qubits):
#|        if not which:
#|            yield [];return
#|        i=which[0]
#|        for q in sorted(set(rows[i])&qubits):
#|            for w in check(which[1:],qubits-{q}):yield [(i,q)]+w
#|    return active,[list(check(active,set(J)-{q})) for q in J]
#|
#|
#|def weighted(poly,diag,V):
#|    s=0
#|    for coeff in poly:
#|        parity=set()
#|        for term in coeff:
#|            val=[sum(a*b for a,b in zip(term,col)) for col in zip(*V)]
#|            for j,g in enumerate(diag):val[j]%=g
#|            word=tuple(val)
#|            parity.symmetric_difference_update([word])
#|        s+=len(parity)
#|    return s
#|
#|
#|def cycle_constraints(pattern, x, z, edge, project):
#|    from collections import Counter
#|    side=pattern['side'];occ=pattern['types'];pairs=pattern['matching']
#|    assert len(occ)==16
#|    rows,other,off=(z,x,len(x)) if side=='X' else (x,z,0)
#|    odd=sorted(q for q,count in Counter(occ).items() if count%2)
#|    check_projected([1]*len(odd),odd,rows,other)
#|    adj={i:[] for i in range(len(occ))};used=set()
#|    for a,k,b in pairs:
#|        assert a!=b and occ[a] in rows[k] and occ[b] in rows[k]
#|        assert (a,k) not in used and (b,k) not in used
#|        used.update([(a,k),(b,k)])
#|        val=plus(edge[off+k,occ[b]],edge[off+k,occ[a]],-1)
#|        adj[a].append((b,val));adj[b].append((a,{i:-v for i,v in val.items()}))
#|    assert len(used)==sum(sum(q in row for row in rows) for q in occ)
#|    path={};loops=set()
#|    for i in range(len(occ)):
#|        if i in path:continue
#|        path[i]={};todo=[i]
#|        while todo:
#|            a=todo.pop()
#|            for b,w in adj[a]:
#|                v=plus(path[a],w)
#|                if b in path:
#|                    dv=project(plus(v,path[b],-1))
#|                    if any(dv):loops.add(tuple(dv))
#|                else:path[b]=v;todo.append(b)
#|    return sorted(loops)
#|
#|
#|def represented_zero(w,diag,V):
#|    c=[sum(t*a for t,a in zip(w,col)) for col in zip(*V)]
#|    return all(v%g==0 for v,g in zip(c,diag)) and all(v==0 for v in c[len(diag):])
#|
#|
#|def run():
#|    d=json.loads((HERE/'base96.json').read_text())
#|    xb=[237,1859,2886,3480,3760];zb=[63,1859,2886,3480,3760]
#|    at={'96':d,'12':{'X':[[q for q in range(12) if h>>q&1] for h in xb],
#|                     'Z':[[q for q in range(12) if h>>q&1] for h in zb]}}
#|    cert=json.loads((HERE/'cofactor_certificates.json').read_text())
#|    for n,v in cert.items():
#|        for s,a in v.items():
#|            h=at[n]['X' if s=='Z' else 'Z'];o=at[n][s]
#|            idx,terms=permutations(a['qubits'],h);multiplicities=[len(c) for c in terms]
#|            assert idx==a['rows'] and multiplicities==a['permanents']
#|            assert sum(multiplicities)==a['weight_upper_bound']
#|            assert check_projected(multiplicities,a['qubits'],h,o)==a['projected_logical']
#|    x,z=d['X'],d['Z'];e,nfree=incidence(d['n'],x,z)
#|    fixed,variants,names=square_equations(x,z,e)
#|    h,pr,n=eliminate_unit_coefficients(fixed,nfree)
#|    vs=[[[pr(w) for w in pair] for pair in v] for v in variants]
#|    polys=[]
#|    for J in [[2,10,20,28,36,42,82],[3,11,21,29,37,43,83]]:
#|        _,terms=permutations(J,x);check_projected([len(a) for a in terms],J,x,z)
#|        poly=[]
#|        for coeff in terms:
#|            vv=[]
#|            for match in coeff:
#|                w={}
#|                for key in match:w=plus(w,e[key])
#|                vv.append(pr(w))
#|            poly.append(vv)
#|        polys.append(poly)
#|    patterns=json.loads((HERE/'sixteen_templates.json').read_text())
#|    loops=[w for pat in patterns for w in cycle_constraints(pat,x,z,e,pr)]
#|    assert len(vs)==6
#|    census=Counter()
#|    for sel in itertools.product(range(3),repeat=6):
#|        M=h+[a for v,j in zip(vs,sel) for a in v[j]]
#|        diag,V=diagonalize(M,n)
#|        assert all(represented_zero(w,diag,V) for w in loops)
#|        result=min(weighted(poly,diag,V) for poly in polys)
#|        assert result==(20 if sel[2]==0 and sel[3]==0 else 10)
#|        census[result]+=1
#|    assert census=={10:648,20:81}
#|    print('Verified both 16-site templates in all 729 integral pairing quotients. The Z bound sharpens to 10 for 648 choices.')
#|    return names
#|
#|if __name__=='__main__':run()
#|
# END MEMBER
# BEGIN MEMBER  abelian/verify_covers.py
#|"""Replay selected covers of the 96-site figure-eight code. Python 3.10+."""
#|import argparse
#|import json
#|import subprocess
#|import tempfile
#|from pathlib import Path
#|
#|HERE=Path(__file__).parent
#|
#|
#|def mul(kind,p,a,b):
#|    if kind=='cyclic':
#|        return (a+b)%p
#|    if kind=='symmetric':
#|        ta,sa=divmod(a,2);tb,sb=divmod(b,2)
#|        return 2*((ta+(-1 if sa else 1)*tb)%3)+(sa^sb)
#|    assert kind=='heisenberg'
#|    aa,ac=divmod(a,p);ax,ay=divmod(aa,p)
#|    bb,bc=divmod(b,p);bx,by=divmod(bb,p)
#|    return (((ax+bx)%p)*p+(ay+by)%p)*p+(ac+bc+ax*by)%p
#|
#|
#|def make_graph(base,case):
#|    order=case['degree'];p=case['prime'];kind=case['group']
#|    edge=case['edge_labels'];n=base['n']
#|    br=base['X']+base['Z']
#|    assert len(edge)==len(br)
#|    tree=list(range(n+len(br)))
#|    def find(i):
#|        while tree[i]!=i:
#|            tree[i]=tree[tree[i]];i=tree[i]
#|        return i
#|    generators=set()
#|    for i,(r,transports) in enumerate(zip(br,edge)):
#|        assert r==sorted(r) and len(transports)==len(r)==6
#|        for q,label in zip(r,transports):
#|            assert 0<=label<order
#|            a,b=find(q),find(n+i)
#|            if a!=b:
#|                tree[a]=b
#|                assert label==0
#|            else:generators.add(label)
#|    assert len({find(i) for i in range(len(tree))})==1
#|    gens=sorted(generators-{0})
#|    visited={0};todo=[0]
#|    while todo:
#|        a=todo.pop()
#|        for g in gens:
#|            z=mul(kind,p,a,g)
#|            if z not in visited:visited.add(z);todo.append(z)
#|    assert len(visited)==order
#|    commutator=None
#|    for a in gens:
#|        for b in gens:
#|            ab=mul(kind,p,a,b);ba=mul(kind,p,b,a)
#|            if ab!=ba:
#|                ai=next(v for v in range(order) if mul(kind,p,a,v)==0)
#|                bi=next(v for v in range(order) if mul(kind,p,b,v)==0)
#|                commutator=[a,b,mul(kind,p,mul(kind,p,ab,ai),bi)]
#|                assert commutator[-1]!=0
#|                break
#|        if commutator:break
#|    assert bool(commutator)==(kind!='cyclic')
#|    out=[]
#|    for r,transports in zip(br,edge):
#|        for t in range(order):
#|            out.append([q*order+mul(kind,p,g,t) for q,g in zip(r,transports)])
#|    split=len(base['X'])*order
#|    return out[:split],out[split:],commutator
#|
#|
#|def pivots(rows):
#|    ans={}
#|    for r in rows:
#|        w=sum(1<<q for q in r)
#|        while w and w.bit_length() in ans:w^=ans[w.bit_length()]
#|        if w:ans[w.bit_length()]=w
#|    return ans
#|
#|
#|def not_in_span(w,p):
#|    while w and w.bit_length() in p:w^=p[w.bit_length()]
#|    return bool(w)
#|
#|
#|def algebra(x,z,n,case):
#|    incidence=[0]*n
#|    for i,r in enumerate(x):
#|        for q in r:incidence[q]^=1<<i
#|    for row in z:
#|        s=0
#|        for q in row:s^=incidence[q]
#|        assert s==0
#|    xp,zp=pivots(x),pivots(z)
#|    assert len(xp)==len(x) and len(zp)==len(z)
#|    assert n-len(xp)-len(zp)==case['k']
#|    for sec,other,basis in [('X',z,xp),('Z',x,zp)]:
#|        if sec not in case['witnesses']:continue
#|        w=case['witnesses'][sec]
#|        assert len(w)==len(set(w))==case['upper'][sec]
#|        S=set(w)
#|        assert all(len(S.intersection(r))%2==0 for r in other)
#|        assert not_in_span(sum(1<<q for q in w),basis)
#|
#|
#|def batch_text(n,degree,x,z,cut):
#|    return (f'{n} {degree} {len(x)} {len(z)} {cut}\n'
#|            +''.join(f'{len(r)} '+' '.join(map(str,r))+'\n' for r in x+z))
#|
#|
#|def full_search(x,z,case,record,bin1,bin2):
#|    n=case['n'];deg=case['degree']
#|    for s in ['X','Z']:
#|        cut=case['lower'][s]-1
#|        par,st=(z,x) if s=='X' else (x,z)
#|        inp=batch_text(n,deg,par,st,cut)
#|        run=subprocess.run([str(bin1),"--first"],input=inp,text=True,capture_output=True,check=True)
#|        vals=run.stdout.splitlines()[0].split()
#|        assert int(vals[1])==0
#|        inp=batch_text(n,deg,x,z,cut)
#|        run2=subprocess.run([str(bin2),s,str(cut)],input=inp,text=True,capture_output=True,check=True)
#|        v=run2.stdout.split()
#|        assert int(v[6])==0
#|        assert record[s]=={'excluded_through':cut, 'plain_exhaustive_nodes':int(vals[0]),
#|                           'shortening_exhaustive_nodes':int(v[4])}
#|        print(case['name'],s,'excluded through',cut,'plain nodes',vals[0],'shortened nodes',v[4],flush=True)
#|
#|
#|def main():
#|    a=argparse.ArgumentParser()
#|    a.add_argument('--full',action='store_true',help='recompile and execute two complete distance searches')
#|    a.add_argument('--case',help='restrict to a single case name')
#|    a.add_argument('--emit',type=Path,help='emit physical sparse rows for --case')
#|    args=a.parse_args()
#|    base=json.loads((HERE/'base96.json').read_text())
#|    spec=json.loads((HERE/'voltage_certificates.json').read_text())
#|    records=json.loads((HERE/'search_records.json').read_text())
#|    selected=[j for j in spec if not args.case or j['name']==args.case]
#|    assert selected
#|    if args.emit:assert len(selected)==1
#|    with tempfile.TemporaryDirectory() as t:
#|        b1=Path(t)/'plain';b2=Path(t)/'shorten'
#|        if args.full:
#|            for name,out in [('plain_distance.cpp',b1),('shorten_distance.cpp',b2)]:
#|                subprocess.run(['c++','-std=c++17','-O3',str(HERE/name),'-o',str(out)],check=True)
#|        for case in selected:
#|            x,z,c=make_graph(base,case)
#|            assert c==case['generator_commutator']
#|            algebra(x,z,case['n'],case)
#|            print(case['name'],case['n'],case['k'],case['lower'],'commutator record',c,flush=True)
#|            if args.full:full_search(x,z,case,records[case['name']],b1,b2)
#|            if args.emit:
#|                deg=case['degree']
#|                output={'n':case['n'],'k':case['k'],'d_X_lower':case['lower']['X'],'d_Z_lower':case['lower']['Z'],
#|                        'd_X_upper':case['upper'].get('X'),'d_Z_upper':case['upper'].get('Z'),
#|                        'index_base':0,'lift_degree_from_96':deg,'root_12_projection_divisor':8*deg,
#|                        'indexing':'For data and for each check sector, index // lift_degree_from_96 gives the 96-site parent type. index // root_12_projection_divisor gives the original 12-site type.',
#|                        'X':x,'Z':z,'logical_witnesses':case['witnesses']}
#|                args.emit.write_text(json.dumps(output,separators=(',',':'))+'\n')
#|
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  abelian/voltage_certificates.json
#|[
#|  {
#|    "name": "cyclic71",
#|    "group": "cyclic",
#|    "prime": 71,
#|    "degree": 71,
#|    "n": 6816,
#|    "k": 1136,
#|    "lower": {
#|      "X": 16,
#|      "Z": 16
#|    },
#|    "upper": {
#|      "X": 16,
#|      "Z": 16
#|    },
#|    "witnesses": {
#|      "X": [
#|        0,
#|        513,
#|        797,
#|        970,
#|        1246,
#|        1562,
#|        1812,
#|        2205,
#|        2501,
#|        2674,
#|        2938,
#|        3394,
#|        3834,
#|        3921,
#|        4074,
#|        4084
#|      ],
#|      "Z": [
#|        0,
#|        505,
#|        568,
#|        698,
#|        1136,
#|        1641,
#|        1812,
#|        2268,
#|        2783,
#|        2836,
#|        2948,
#|        3404,
#|        3621,
#|        3822,
#|        4189,
#|        4390
#|      ]
#|    },
#|    "edge_labels": [
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        40,
#|        0
#|      ],
#|      [
#|        0,
#|        20,
#|        24,
#|        3,
#|        19,
#|        0
#|      ],
#|      [
#|        0,
#|        55,
#|        31,
#|        24,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        35,
#|        55,
#|        54,
#|        54,
#|        0
#|      ],
#|      [
#|        0,
#|        67,
#|        0,
#|        62,
#|        54,
#|        0
#|      ],
#|      [
#|        0,
#|        16,
#|        24,
#|        56,
#|        24,
#|        0
#|      ],
#|      [
#|        0,
#|        43,
#|        31,
#|        42,
#|        50,
#|        0
#|      ],
#|      [
#|        0,
#|        23,
#|        55,
#|        63,
#|        24,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        26,
#|        43,
#|        43,
#|        3
#|      ],
#|      [
#|        0,
#|        0,
#|        34,
#|        43,
#|        43,
#|        24
#|      ],
#|      [
#|        0,
#|        0,
#|        29,
#|        48,
#|        48,
#|        48
#|      ],
#|      [
#|        0,
#|        0,
#|        21,
#|        64,
#|        64,
#|        10
#|      ],
#|      [
#|        0,
#|        0,
#|        49,
#|        19,
#|        11,
#|        58
#|      ],
#|      [
#|        0,
#|        0,
#|        10,
#|        31,
#|        23,
#|        44
#|      ],
#|      [
#|        0,
#|        0,
#|        6,
#|        1,
#|        64,
#|        40
#|      ],
#|      [
#|        0,
#|        0,
#|        45,
#|        5,
#|        68,
#|        14
#|      ],
#|      [
#|        0,
#|        0,
#|        24,
#|        19,
#|        50,
#|        58
#|      ],
#|      [
#|        0,
#|        20,
#|        12,
#|        54,
#|        38,
#|        67
#|      ],
#|      [
#|        0,
#|        55,
#|        47,
#|        26,
#|        50,
#|        65
#|      ],
#|      [
#|        0,
#|        35,
#|        59,
#|        6,
#|        6,
#|        15
#|      ],
#|      [
#|        0,
#|        67,
#|        39,
#|        28,
#|        52,
#|        28
#|      ],
#|      [
#|        0,
#|        16,
#|        51,
#|        28,
#|        28,
#|        45
#|      ],
#|      [
#|        0,
#|        43,
#|        16,
#|        1,
#|        32,
#|        32
#|      ],
#|      [
#|        0,
#|        23,
#|        4,
#|        16,
#|        0,
#|        68
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        20,
#|        0,
#|        0,
#|        20
#|      ],
#|      [
#|        0,
#|        0,
#|        55,
#|        0,
#|        0,
#|        55
#|      ],
#|      [
#|        0,
#|        0,
#|        35,
#|        0,
#|        0,
#|        35
#|      ],
#|      [
#|        0,
#|        0,
#|        67,
#|        0,
#|        0,
#|        67
#|      ],
#|      [
#|        0,
#|        0,
#|        16,
#|        0,
#|        0,
#|        16
#|      ],
#|      [
#|        0,
#|        0,
#|        43,
#|        0,
#|        0,
#|        43
#|      ],
#|      [
#|        0,
#|        0,
#|        23,
#|        0,
#|        0,
#|        23
#|      ],
#|      [
#|        0,
#|        16,
#|        0,
#|        8,
#|        16,
#|        0
#|      ],
#|      [
#|        0,
#|        40,
#|        0,
#|        8,
#|        40,
#|        0
#|      ],
#|      [
#|        0,
#|        47,
#|        0,
#|        8,
#|        47,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        8,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        16,
#|        0,
#|        0,
#|        16,
#|        0
#|      ],
#|      [
#|        0,
#|        40,
#|        0,
#|        0,
#|        40,
#|        0
#|      ],
#|      [
#|        0,
#|        47,
#|        0,
#|        0,
#|        47,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        40,
#|        40,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        19,
#|        19,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        54,
#|        54,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        62,
#|        62,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        32,
#|        32,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        58,
#|        58,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        32,
#|        32,
#|        0
#|      ],
#|      [
#|        0,
#|        32,
#|        0,
#|        43,
#|        43,
#|        19
#|      ],
#|      [
#|        0,
#|        20,
#|        0,
#|        43,
#|        43,
#|        60
#|      ],
#|      [
#|        0,
#|        55,
#|        0,
#|        48,
#|        48,
#|        48
#|      ],
#|      [
#|        0,
#|        67,
#|        0,
#|        64,
#|        64,
#|        61
#|      ],
#|      [
#|        0,
#|        47,
#|        0,
#|        19,
#|        19,
#|        34
#|      ],
#|      [
#|        0,
#|        59,
#|        0,
#|        31,
#|        31,
#|        40
#|      ],
#|      [
#|        0,
#|        24,
#|        0,
#|        1,
#|        1,
#|        9
#|      ],
#|      [
#|        0,
#|        12,
#|        0,
#|        5,
#|        5,
#|        34
#|      ],
#|      [
#|        0,
#|        26,
#|        26,
#|        11,
#|        11,
#|        58
#|      ],
#|      [
#|        0,
#|        34,
#|        34,
#|        46,
#|        46,
#|        67
#|      ],
#|      [
#|        0,
#|        29,
#|        29,
#|        18,
#|        18,
#|        65
#|      ],
#|      [
#|        0,
#|        21,
#|        21,
#|        69,
#|        69,
#|        15
#|      ],
#|      [
#|        0,
#|        49,
#|        49,
#|        28,
#|        28,
#|        28
#|      ],
#|      [
#|        0,
#|        10,
#|        10,
#|        28,
#|        28,
#|        45
#|      ],
#|      [
#|        0,
#|        6,
#|        6,
#|        1,
#|        1,
#|        32
#|      ],
#|      [
#|        0,
#|        45,
#|        45,
#|        16,
#|        16,
#|        68
#|      ]
#|    ],
#|    "generator_commutator": null
#|  },
#|  {
#|    "name": "heisenberg5b",
#|    "group": "heisenberg",
#|    "prime": 5,
#|    "degree": 125,
#|    "n": 12000,
#|    "k": 2000,
#|    "lower": {
#|      "X": 19,
#|      "Z": 19
#|    },
#|    "upper": {
#|      "X": 19,
#|      "Z": 19
#|    },
#|    "witnesses": {
#|      "X": [
#|        250,
#|        646,
#|        1146,
#|        1250,
#|        1646,
#|        2184,
#|        2243,
#|        3146,
#|        4446,
#|        4661,
#|        4966,
#|        5184,
#|        5453,
#|        5729,
#|        6243,
#|        6646,
#|        6750,
#|        7453,
#|        7999
#|      ],
#|      "Z": [
#|        0,
#|        469,
#|        500,
#|        1469,
#|        1909,
#|        2844,
#|        3000,
#|        3063,
#|        4063,
#|        4573,
#|        4812,
#|        5322,
#|        5514,
#|        6063,
#|        6469,
#|        6500,
#|        7322,
#|        7514,
#|        7844
#|      ]
#|    },
#|    "edge_labels": [
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        60,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        63,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        39,
#|        0
#|      ],
#|      [
#|        0,
#|        69,
#|        9,
#|        13,
#|        44,
#|        0
#|      ],
#|      [
#|        0,
#|        121,
#|        118,
#|        9,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        55,
#|        122,
#|        95,
#|        95,
#|        0
#|      ],
#|      [
#|        0,
#|        4,
#|        0,
#|        38,
#|        95,
#|        0
#|      ],
#|      [
#|        0,
#|        68,
#|        9,
#|        75,
#|        9,
#|        0
#|      ],
#|      [
#|        0,
#|        93,
#|        118,
#|        67,
#|        5,
#|        0
#|      ],
#|      [
#|        0,
#|        29,
#|        122,
#|        63,
#|        5,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        72,
#|        22,
#|        22,
#|        111
#|      ],
#|      [
#|        0,
#|        0,
#|        114,
#|        3,
#|        3,
#|        112
#|      ],
#|      [
#|        0,
#|        0,
#|        53,
#|        66,
#|        66,
#|        66
#|      ],
#|      [
#|        0,
#|        0,
#|        13,
#|        11,
#|        11,
#|        67
#|      ],
#|      [
#|        0,
#|        0,
#|        47,
#|        72,
#|        108,
#|        103
#|      ],
#|      [
#|        0,
#|        0,
#|        87,
#|        52,
#|        110,
#|        105
#|      ],
#|      [
#|        0,
#|        0,
#|        76,
#|        19,
#|        50,
#|        71
#|      ],
#|      [
#|        0,
#|        0,
#|        35,
#|        86,
#|        23,
#|        53
#|      ],
#|      [
#|        0,
#|        0,
#|        75,
#|        94,
#|        59,
#|        23
#|      ],
#|      [
#|        0,
#|        69,
#|        76,
#|        95,
#|        68,
#|        1
#|      ],
#|      [
#|        0,
#|        121,
#|        52,
#|        106,
#|        110,
#|        39
#|      ],
#|      [
#|        0,
#|        55,
#|        50,
#|        54,
#|        54,
#|        43
#|      ],
#|      [
#|        0,
#|        4,
#|        111,
#|        79,
#|        83,
#|        79
#|      ],
#|      [
#|        0,
#|        68,
#|        112,
#|        86,
#|        86,
#|        17
#|      ],
#|      [
#|        0,
#|        93,
#|        10,
#|        90,
#|        55,
#|        55
#|      ],
#|      [
#|        0,
#|        29,
#|        12,
#|        34,
#|        0,
#|        17
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        69,
#|        0,
#|        0,
#|        69
#|      ],
#|      [
#|        0,
#|        0,
#|        121,
#|        0,
#|        0,
#|        121
#|      ],
#|      [
#|        0,
#|        0,
#|        55,
#|        0,
#|        0,
#|        55
#|      ],
#|      [
#|        0,
#|        0,
#|        4,
#|        0,
#|        0,
#|        4
#|      ],
#|      [
#|        0,
#|        0,
#|        68,
#|        0,
#|        0,
#|        68
#|      ],
#|      [
#|        0,
#|        0,
#|        93,
#|        0,
#|        0,
#|        93
#|      ],
#|      [
#|        0,
#|        0,
#|        29,
#|        0,
#|        0,
#|        29
#|      ],
#|      [
#|        0,
#|        34,
#|        0,
#|        91,
#|        34,
#|        0
#|      ],
#|      [
#|        0,
#|        39,
#|        0,
#|        94,
#|        39,
#|        0
#|      ],
#|      [
#|        0,
#|        21,
#|        0,
#|        91,
#|        21,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        91,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        34,
#|        0,
#|        0,
#|        34,
#|        0
#|      ],
#|      [
#|        0,
#|        39,
#|        0,
#|        0,
#|        39,
#|        0
#|      ],
#|      [
#|        0,
#|        21,
#|        0,
#|        0,
#|        21,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        39,
#|        39,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        44,
#|        44,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        0,
#|        0,
#|        0
#|      ],
#|      [
#|        0,
#|        0,
#|        0,
#|        95,
#|        95,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        38,
#|        38,
#|        0
#|      ],
#|      [
#|        0,
#|        60,
#|        60,
#|        96,
#|        96,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        99,
#|        99,
#|        0
#|      ],
#|      [
#|        0,
#|        63,
#|        63,
#|        99,
#|        99,
#|        0
#|      ],
#|      [
#|        0,
#|        42,
#|        0,
#|        22,
#|        22,
#|        18
#|      ],
#|      [
#|        0,
#|        41,
#|        0,
#|        3,
#|        3,
#|        55
#|      ],
#|      [
#|        0,
#|        15,
#|        0,
#|        66,
#|        66,
#|        66
#|      ],
#|      [
#|        0,
#|        18,
#|        0,
#|        11,
#|        11,
#|        3
#|      ],
#|      [
#|        0,
#|        50,
#|        0,
#|        72,
#|        72,
#|        120
#|      ],
#|      [
#|        0,
#|        54,
#|        0,
#|        52,
#|        52,
#|        41
#|      ],
#|      [
#|        0,
#|        78,
#|        0,
#|        19,
#|        19,
#|        84
#|      ],
#|      [
#|        0,
#|        75,
#|        0,
#|        86,
#|        86,
#|        46
#|      ],
#|      [
#|        0,
#|        72,
#|        72,
#|        3,
#|        3,
#|        23
#|      ],
#|      [
#|        0,
#|        114,
#|        114,
#|        6,
#|        6,
#|        1
#|      ],
#|      [
#|        0,
#|        53,
#|        53,
#|        43,
#|        43,
#|        39
#|      ],
#|      [
#|        0,
#|        13,
#|        13,
#|        112,
#|        112,
#|        43
#|      ],
#|      [
#|        0,
#|        47,
#|        47,
#|        79,
#|        79,
#|        79
#|      ],
#|      [
#|        0,
#|        87,
#|        87,
#|        86,
#|        86,
#|        17
#|      ],
#|      [
#|        0,
#|        76,
#|        76,
#|        90,
#|        90,
#|        55
#|      ],
#|      [
#|        0,
#|        35,
#|        35,
#|        34,
#|        34,
#|        17
#|      ]
#|    ],
#|    "generator_commutator": [
#|      5,
#|      29,
#|      4
#|    ]
#|  }
#|]
#|
# END MEMBER
# BEGIN MEMBER  all_covers/FIGURE_EIGHT_DISTANCE_CEILING.md
#|# A sub-square-root distance ceiling for every commuting cover of the 12-qubit figure-eight code
#|
#|Consider any finite m-sheet Tanner cover of the following binary CSS stabilizer presentation. Each listed incidence lifts to an arbitrary perfect matching between its data and check fibers. The lifted X and Z checks must commute. The cover may be disconnected. No common deck action, uniform pairings or independence of the lifted checks is assumed.
#|
#|| Row types | Zero-based data types |
#||---|---|
#|| X0 | 0, 2, 3, 5, 6, 7 |
#|| Z0 | 0, 1, 2, 3, 4, 5 |
#|| X1 and Z1 | 0, 1, 6, 8, 9, 10 |
#|| X2 and Z2 | 1, 2, 6, 8, 9, 11 |
#|| X3 and Z3 | 3, 4, 7, 8, 10, 11 |
#|| X4 and Z4 | 4, 5, 7, 9, 10, 11 |
#|
#|**Theorem.** For the minimum of the two sector distances in every such cover,
#|\[
#| D\le C m^{1/3}[\log(2m)]^{5/3}.
#|\]
#|The constant does not depend on the sheet matchings. In particular, this 12-qubit presentation and all its iterated commuting covers, including any further covers of its 96-qubit descendant, cannot yield an asymptotic family with \(D=\Omega(\sqrt N)\), where \(N=12m\). The theorem leaves open whether a logarithmic bound holds.
#|
#|## 1. A four-type region and two matched triangle spectra
#|
#|Let \(Q=\{0,1,2,6\}\) denote all \(4m\) qubits of these types. Only X0, X1 and X2 meet them. In this parity sector q0 joins X0 to X1 and q2 joins X0 to X2. These \(2m\) edges form a forest of \(m\) stars, one centered at each X0 sheet. Contract them. Each q1 now joins two centers (possibly the same one). They form a permutation graph: following the q0 matching from a center to X1, then q1 to X2, then q2 to X0 gives a bijection. A permutation cycle of length \(j\) lifts to a zero-X-syndrome Z word of weight \(3j\) supported on types 0,1,2. Each q6, originally incident to X0, X1 and X2, gives a column with three center occurrences. Binary addition cancels repeated endpoints. Call the number of permutation cycles \(c\). Let \(W\) be the binary \(c\times m\) matrix of q6 columns after also identifying the centers in each cycle.
#|
#|There is a disjoint collection of zero-Z-syndrome X words on types \(B=\{3,5,7\}\), with precisely the same cycle lengths and weight \(3j\) for each. To verify equality even when four-fold overlaps switch their local pairing, let \(F_i\) map Z0 sheets to X0 sheets through physical type \(i\) for \(i=0,2,3,5\). These four maps are bijections. In the q0,q1,q2 triangle the segments through X1 and X2 use sites of the same lifted Z0: its overlaps with X1 and X2 each have only two possible sites, and must be even. Consequently the center permutation has the form \(a=F_2F_0^{-1}\). For the q3,q4,q5 triangle in the X parity sector the permutation is \(b=F_5F_3^{-1}\). For each Z0 sheet \(z\), commutation with every X0 gives
#|\[
#| e_{F_0(z)}+e_{F_2(z)}=e_{F_3(z)}+e_{F_5(z)} .
#|\]
#|Whenever the left edge is not a loop, the two unordered endpoint pairs coincide. A left loop pairs with a right loop, whose position may differ. The nonloop undirected edge multisets are thus identical, including the parallel edges from two-cycles. Each permutation consists of disjoint cycles, so the nonloop cycle lengths and the number of fixed points agree. Finally the q3,q7,q5 triangle in the Z parity sector uses paths in lifted X0 rows. Its permutation is \(F_5^{-1}F_3\), conjugate to \(b^{-1}\). This proves the assertion. Different B cycles use disjoint physical qubits. They commute with every Z check because each path closes and the three data types have parity degree two.
#|
#|## 2. Short dual cycles control the number of independent parity constraints
#|
#|Fix an integer \(r\ge1\). Call a length \(j\le r\) short. Write \(c=c_s+c_l\), so \(c_l\le m/r\). If a short dual B cycle is a logical X word, \(D\le3r\). Otherwise the \(c_s\) disjoint dual words are independent X stabilizers supported inside B.
#|
#|The row rank of the syndrome submatrix restricted to Q is
#|\[
#| \operatorname{rank}(H_X|_Q)=2m+(m-c)+\operatorname{rank}W.
#|\]
#|The first term comes from the forest edges. After its contraction, q1 spans the even-sum subspace on each permutation cycle, giving the second term. The remaining quotient of the q6 column span has parity matrix W.
#|
#|Now express any X stabilizer supported inside B as a sum of measured X rows with coefficient arrays \(x_0,\ldots,x_4\). Vanishing on Q confines \(x_0,x_1,x_2\) to the left kernel of \(H_X|_Q\) with those three row fibers, of dimension \(c-\operatorname{rank}W\). Vanishing on q8 determines \(x_3\) from \(x_1,x_2\), through the three incidence matchings of rows 1,2,3. Vanishing on q9 similarly determines \(x_4\) from \(x_1,x_2\). The space of such coefficient tuples therefore has dimension at most \(c-\operatorname{rank}W\), even if measured rows are dependent. Its image contains the \(c_s\) independent short stabilizers. Hence
#|\[
#| \operatorname{rank}W \le c-c_s=c_l\le m/r.
#|\]
#|
#|## 3. Converting small even covers to physical errors
#|
#|Leave each short cycle as a single bin. In every long cycle partition consecutive vertices into bins of at most \(r\) vertices. There are at most \(m/r+c_l\le2m/r\) long-cycle bins. In the matrix of q6 endpoint parities, the short-bin rows are a subset of W. Keep a linear basis of those rows and all the long-bin rows. At most \(3m/r\) rows are retained. A selected set of q6 columns which sums to zero on the retained rows sums to zero on every original bin. Each retained column has at most three ones.
#|
#|Select original high columns whose retained endpoints have even parity in every bin. Let \(t\) be their number. Within each *original* bin, pair up their odd endpoints and connect each pair by a path along q1 edges. A bin is connected and has diameter at most \(r\). Across all bins there are at most \(3t\) odd endpoints. The additional number of q1 edges used is at most \(3rt\), a loose bound allowing cancellations. Undo the original star contractions. Every activated q6 or q1 has at most two leaf syndromes, which can be corrected with the corresponding q0 and q2 forest edges. The resulting physical Z word has zero syndrome, lies on Q, contains exactly the \(t\) selected q6 sites and has weight at most \(3(1+3r)t\). This argument restores all omitted short-bin parities before routing. No routes are introduced between separate cycles.
#|
#|We use Theorems 1.2 and 3.1 of Hsieh, Kothari and Mohanty with uniformity three and fixed theorem parameter six. There are absolute constants \(C_0,C_1\) such that any simple three-uniform hypergraph on \(b\) vertices with at least \(C_0 b^{3/2}\log(2b)\) edges has a nonempty set of at most \(C_1\log(2b)\) distinct edges with even degree at every vertex, for all sufficiently large \(b\). Bounded \(b\) can instead be treated by pigeonhole on the column types. [Original theorems, pp. 3, 11](https://arxiv.org/pdf/2207.10850) · [SODA publication](https://doi.org/10.1137/1.9781611977554.ch89)
#|
#|Pad each column to weight three by appending the first \(3-\mathrm{weight}\) of three fixed fresh dummy vertices. An even set of padded columns also has even retained syndrome. If two padded triples coincide take those two distinct physical q6 columns. Otherwise the remaining triples form a simple hypergraph on \(b\le3m/r+3\) vertices, to which the theorem applies.
#|
#|Choose \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\) with a sufficiently large fixed \(A\). For all sufficiently large \(m\), the threshold \(C_0 b^{3/2}\log(2b)\) is below \(m/4\). Thus, whenever more than \(m/4\) q6 columns remain, one can find a physical Z word on Q of weight \(O(r\log(2m))\). Record it and delete one of its selected q6 columns from the candidate pool. Each recorded word has a q6 pivot absent from every later word. All recorded words are linearly independent, whether or not any other q6 repeats. This produces at least \(m-\lfloor m/4\rfloor\) independent bounded-weight words. The same bin partition and row dependencies apply after every deletion.
#|
#|## 4. The four-type region cannot absorb all these words as stabilizers
#|
#|Consider a Z stabilizer supported on Q. Its generating coefficients \(z_0,\ldots,z_4\) vanish collectively on each of q3, q4, q5, q8 and q10. The q5 condition determines \(z_0\) from \(z_4\) by a permutation. The q3 condition determines \(z_3\) from \(z_0\) by another permutation. The q10 condition determines \(z_1\) from \(z_3,z_4\); q8 determines \(z_2\) from \(z_1,z_3\). The q4 condition is now a sum of three permutation matrices applied to \(z_4\), one term from each of \(z_0,z_3,z_4\). In the resulting \(m\times m\) binary matrix every column is nonzero by odd parity, and every row has weight at most three. A spanning row basis must cover every column, so its rank is at least \(\lceil m/3\rceil\). The space of physical Z stabilizers supported on Q therefore has dimension at most \(\lfloor2m/3\rfloor\).
#|
#|At least one of the independently recorded words represents a logical Z operator. Combining its bound with the initial short-X-cycle case proves the theorem. Adjust the final constant for the finitely many smaller covers. The bound compares two potentially different sectors and need only constrain their minimum.
#|
#|## Replay
#|
#|The finite rank cap is sharp. In the supplied connected 36-qubit example one orientation has three one-vertex accumulator orbits but aggregate rank one. The two redundant short-bin rows can be dropped, and the verifier lifts two independent six-site logical words after that deletion. With X and Z interchanged, the space of stabilizers supported on Q has dimension two, attaining \(2m/3\). Sector interchange here also exchanges data types 1 with 6 and 4 with 7. On the independently supplied 32,928-qubit physical matrices both sectors have 196 accumulator cycles of length 14 and aggregate rank 196. These finite checks use direct physical row elimination.
#|
#|The quick command is `python3 verify_ceiling.py` (Python 3.10 or later, standard library). It tests the seed, a connected double, the 36-qubit rank example and every normalized legal four-matching assignment on up to four sheets. Sixty of the 88 legal assignments on four sheets change their coincidence pattern between sheets. Pass additional physical JSON matrices with repeated `--matrix` arguments. The program reconstructs cycle lengths from both parity matrices, verifies the two rank inequalities, tests physical stabilizer membership, and routes words from the compressed columns. The file `physical_checks.json` records the above tests together with the 96-, 288- and 32,928-qubit matrices from the finite figure-eight studies. The cited hypergraph theorem supplies the asymptotic existence step.
#|
# END MEMBER
# BEGIN MEMBER  all_covers/FIGURE_EIGHT_PROOF_AUDIT.md
#|# Independent audit of the figure-eight cover distance theorem
#|
#|The argument in `FIGURE_EIGHT_DISTANCE_CEILING.md` establishes a uniform upper bound
#|
#|\[
#|D \le C m^{1/3} [\log(2m)]^{5/3}
#|\]
#|
#|for every commuting \(m\)-sheet Tanner cover of the specific 12-qubit presentation listed there. I checked the combinatorial argument independently from the finite searches. The result applies to the minimum of the two CSS sector distances, permits disconnected covers and leaves the separate sector bounds open. An arbitrary change of stabilizer generating rows before taking a cover generally gives a different presentation. Every cover considered here has at least \(2m\) logical qubits by the number of listed check rows. These statements do not address a different seed or prove a threshold for any code.
#|
#|## Incidences and the matching of cycle lengths
#|
#|The pure Z cycles in X parity use `0,1,2`. Each lifted Z0 joins its sites 0 and 1 at a common X1 sheet and its sites 1 and 2 at a common X2 sheet. These identifications follow because the relevant pairs of check types have exactly two common sites and their lifted rows commute. Writing \(F_i:Z0\to X0\) for the perfect matching through site \(i\), the permutation on X0 sheets is \(F_2F_0^{-1}\). The X-parity cycles on `3,4,5` similarly give \(F_5F_3^{-1}\).
#|
#|For each fixed Z0 sheet, the symmetric difference of its two unordered endpoint pairs on X0 is empty. If the first pair has distinct endpoints, the second has exactly the same unordered pair. If the first is a loop, so is the second, potentially at another sheet. The entire undirected nonloop multigraph is common to the two permutations. It retains parallel edges from two-cycles. All fixed points account for the remaining vertices. Therefore both permutations have the same full cycle spectrum. Pure X cycles in Z parity on `3,7,5` have permutation \(F_5^{-1}F_3\), conjugate to the inverse of the second permutation. This part requires only lifted check commutation and survives sheet-dependent choices at fourfold overlaps.
#|
#|## Rank, support and the nontrivial logical word
#|
#|Let \(Q=\{0,1,2,6\}\), let \(c\) count the cycles of the first permutation and let \(W\) be the matrix of type-6 endpoints summed on each cycle. In the X parity graph, the low columns form a graph on \(3m\) vertices with \(c\) components. Its incidence space is precisely the subspace of even parity on each component. The remaining columns contribute exactly \(\operatorname{rank}W\) in the quotient. Thus \(H_X|_Q\) has rank \(3m-c+\operatorname{rank}W\).
#|
#|Each short dual cycle contributes a nonzero X word on its own set of `3,5,7` sites. If one is outside the X stabilizers its weight is at most \(3r\). Otherwise all \(c_s\) words are independent stabilizers. A coefficient vector producing such a stabilizer has its X0,X1,X2 entries in a space of dimension \(c-\operatorname{rank}W\) by vanishing on \(Q\). The equations on sites 8 and 9 determine its X3 and X4 entries. Taking the image can only reduce dimension, including when the generators are dependent. Hence \(\operatorname{rank}W\le c-c_s\le m/r\).
#|
#|In the other sector, the equations for a Z stabilizer with support inside \(Q\) can be solved in the order 5,3,10,8 for the Z0,Z3,Z1,Z2 coefficients using the Z4 coefficients as parameters. The additional equation on site 4 becomes \((P_1+P_2+P_3)z_4=0\) for three permutation matrices. Every column of the sum has odd parity and is nonzero. Each row of the sum has at most three ones. The union of the supports of a row basis contains every column, so the rank is at least \(\lceil m/3\rceil\). Thus supported Z stabilizers have dimension at most \(\lfloor2m/3\rfloor\).
#|
#|## Small even covers and their physical lifts
#|
#|The short-cycle aggregate rows form a subset of \(W\). Retaining one basis for these rows and all at most \(2m/r\) long-cycle bin rows leaves at most \(3m/r\) binary rows. Deleting dependent short-bin rows preserves every parity constraint even after some high columns are subsequently withheld. A high column in the compressed matrix has at most three distinct active rows. Padding to a triple with fixed fresh dummy coordinates imposes extra constraints only. Repeated triples immediately yield a two-column zero sum.
#|
#|Hsieh, Kothari and Mohanty, Theorem 3.1, applies to the distinct triples with uniformity \(k=3\) and the theorem's auxiliary parameter set to six. This obeys its precise lower limit \(2k\). For vertex count \(b\) above a fixed constant, the remaining hypotheses follow from at least \(C_0b^{3/2}\log(2b)\) edges. Its nonempty even cover has \(O(\log(2b))\) distinct edges. If \(b\) stays below that constant, only finitely many different triples exist and two must repeat when the number of candidate columns grows. [Original Theorem 3.1, page 11](https://arxiv.org/pdf/2207.10850#page=11)
#|
#|Take \(r=\lceil A m^{1/3}[\log(2m)]^{2/3}\rceil\). Then \(b\le 3m/r+3\) and, for large \(m\), \(b^{3/2}\log(2b)\le O(A^{-3/2})m\). Choosing \(A\) sufficiently large supplies the theorem whenever more than \(m/4\) candidate high columns remain. For \(t\) selected type-6 sites, the at most \(3t\) odd endpoints pair inside the original bins. Correct them along the contracted cycle segments of length at most \(r\), then resolve the at most two leaf syndromes per activated type-1 or type-6 site by its incident forest edges. This gives a zero-syndrome Z word of weight at most \(3(1+3r)t\). Its exact projection onto type 6 is the selected column set.
#|
#|Removing one type-6 pivot of each word yields \(m-\lfloor m/4\rfloor\) independent physical words. The earliest word appearing in any putative dependence has a pivot absent from all later words. This count exceeds \(\lfloor2m/3\rfloor\), so at least one of these individual bounded-weight words represents a nonzero logical class. Together with the earlier short-X-word alternative this proves the claimed uniform ceiling. Finitely many small \(m\) can be absorbed into the constant using \(D\le12m\). The theorem supplies an asymptotic upper bound with an unspecified constant. It makes no claim that a particular finite upper bound is attained.
#|
#|## Independent exhaustive finite check
#|
#|`figure_eight_binary_audit.py` uses only the ten original bitmasks. It exhausts all commuting double covers modulo independent sheet swaps at the twelve data and ten check fibers. The 60 incidences admit a 21-edge spanning-tree gauge. In the remaining 39 matching bits the 25 binary commutation equations have rank 25, leaving 14 free binary choices. Each of the resulting 16,384 covers was physically reconstructed and checked for commutation, both cycle spectra, the rank identity, the short-cycle alternative and the dimension of supported Z stabilizers. This computation is separate from the asymptotic proof.
#|
#|| Double-cover quantity | Exact count |
#||---|---:|
#|| Two length-one branch cycles | 8,192 |
#|| One length-two branch cycle | 8,192 |
#|| Rank of \(W\) equal to one | 8,192 |
#|| Rank of \(W\) equal to two | 8,192 |
#|| No Z stabilizer supported inside \(Q\) | 16,384 |
#|
#|Replay from this directory with `python3 figure_eight_binary_audit.py` under Python 3.10 or newer. The recorded output is `figure_eight_binary_results.json`.
#|
# END MEMBER
# BEGIN MEMBER  all_covers/figure_eight_binary_audit.py
#|"""Audit the figure-eight ceiling on every commuting binary cover, modulo sheet labels.
#|
#|Python 3.10+. No data files, network or third-party packages are required.
#|"""
#|from collections import Counter
#|import json
#|
#|BASE = ([237, 1859, 2886, 3480, 3760], [63, 1859, 2886, 3480, 3760])
#|INC = [(s, i, q) for s, side in enumerate(BASE) for i, row in enumerate(side)
#|       for q in range(12) if (row >> q) & 1]
#|
#|
#|def basis(vectors):
#|    pivots = {}
#|    for v in vectors:
#|        while v:
#|            p = v.bit_length() - 1
#|            if p not in pivots:
#|                pivots[p] = v
#|                break
#|            v ^= pivots[p]
#|    return pivots
#|
#|
#|def cover_parameters():
#|    # Gauge each spanning-tree matching to the identity by independent fiber swaps.
#|    parent = list(range(22))
#|    def root(i):
#|        while parent[i] != i:
#|            i = parent[i]
#|        return i
#|    chords = []
#|    for s, i, q in INC:
#|        u, v = root(5*s+i), root(10+q)
#|        if u == v:
#|            chords.append((s, i, q))
#|        else:
#|            parent[u] = v
#|    assert len(chords) == 39
#|    # Base overlaps have even size. With two sheets only the parity of shifted
#|    # coincident-endpoint paths remains as a commutation equation per check pair.
#|    equations = []
#|    for i, a in enumerate(BASE[0]):
#|        for j, b in enumerate(BASE[1]):
#|            shared = a & b
#|            mask = sum(1 << t for t, (s, row, q) in enumerate(chords)
#|                       if shared >> q & 1 and (row == i if s == 0 else row == j))
#|            equations.append(mask)
#|    pivots = basis(equations)
#|    assert len(pivots) == 25
#|    generators = []
#|    for free in range(len(chords)):
#|        if free in pivots:
#|            continue
#|        word = 1 << free
#|        for p in sorted(pivots):
#|            if (word & pivots[p]).bit_count() & 1:
#|                word |= 1 << p
#|        assert all((word & eq).bit_count() % 2 == 0 for eq in equations)
#|        generators.append({e for j, e in enumerate(chords) if word >> j & 1})
#|    return generators
#|
#|
#|def matrices(swaps):
#|    result = [[0]*10, [0]*10]
#|    for e in INC:
#|        s, i, q = e
#|        shift = int(e in swaps)
#|        result[s][2*i] |= 1 << (2*q+shift)
#|        result[s][2*i+1] |= 1 << (2*q+(shift^1))
#|    return result
#|
#|
#|def branch(rows, types):
#|    # Get connected components directly on physical parity checks and qubits.
#|    edges = [2*q+s for q in types for s in range(2)]
#|    adj = {}
#|    for q in edges:
#|        a, b = [i for i, row in enumerate(rows) if row >> q & 1]
#|        adj.setdefault(a, []).append((b, q))
#|        adj.setdefault(b, []).append((a, q))
#|    assert all(len(neighbors) == 2 for neighbors in adj.values())
#|    unseen = set(adj)
#|    comps = []
#|    while unseen:
#|        start = unseen.pop()
#|        stack = [start]
#|        vertices, word = {start}, 0
#|        while stack:
#|            i = stack.pop()
#|            for j, q in adj[i]:
#|                word |= 1 << q
#|                if j in unseen:
#|                    unseen.remove(j)
#|                    vertices.add(j)
#|                    stack.append(j)
#|        assert word.bit_count() == len(vertices)
#|        comps.append((vertices, word))
#|    return comps
#|
#|
#|def audit():
#|    mask_q = sum(3 << (2*q) for q in (0, 1, 2, 6))
#|    generations = cover_parameters()
#|    swaps = set()
#|    rank_hist = Counter()
#|    stab_hist = Counter()
#|    cycle_hist = Counter()
#|    short_cases = Counter()
#|    for v in range(1 << len(generations)):
#|        if v:
#|            swaps ^= generations[(v & -v).bit_length()-1]
#|        hx, hz = matrices(swaps)
#|        assert all((a & b).bit_count() % 2 == 0 for a in hx for b in hz)
#|        a, b = branch(hx, (0, 1, 2)), branch(hz, (3, 5, 7))
#|        lengths = tuple(sorted(w.bit_count()//3 for _, w in a))
#|        assert lengths == tuple(sorted(w.bit_count()//3 for _,w in b))
#|        cycle_hist[lengths] += 1
#|        compressed = []
#|        for vertices, _ in a:
#|            parity = 0
#|            for i in vertices:
#|                parity ^= hx[i]
#|            compressed.append((parity >> 12) & 3)
#|        rank_w = len(basis(compressed))
#|        rank_hist[rank_w] += 1
#|        assert len(basis(row & mask_q for row in hx)) == 6-len(a)+rank_w
#|        z_stabs = len(basis(hz)) - len(basis(row & ~mask_q for row in hz))
#|        assert z_stabs <= 1  # floor(2m/3) for m=2
#|        stab_hist[z_stabs] += 1
#|        rx = len(basis(hx))
#|        for r in (1, 2):
#|            short = [w for _, w in b if w.bit_count() <= 3*r]
#|            if any(len(basis([*hx, w])) != rx for w in short):
#|                short_cases[(r, "short logical")] += 1
#|            else:
#|                assert rank_w <= len(a)-len(short)
#|                short_cases[(r, "rank bound")] += 1
#|    return {
#|        "commuting_double_covers_mod_fiber_swaps": 1 << len(generations),
#|        "cycle_partition_counts": {str(k): v for k, v in sorted(cycle_hist.items())},
#|        "rank_W_counts": dict(sorted(rank_hist.items())),
#|        "Z_stabilizer_dimension_inside_Q_counts": dict(sorted(stab_hist.items())),
#|        "short_logical_or_rank_bound": {str(k): v for k,v in sorted(short_cases.items())},
#|    }
#|
#|
#|if __name__ == "__main__":
#|    print(json.dumps(audit(), indent=2))
#|
# END MEMBER
# BEGIN MEMBER  all_covers/figure_eight_binary_results.json
#|{
#|  "commuting_double_covers_mod_fiber_swaps": 16384,
#|  "cycle_partition_counts": {
#|    "(1, 1)": 8192,
#|    "(2,)": 8192
#|  },
#|  "rank_W_counts": {
#|    "1": 8192,
#|    "2": 8192
#|  },
#|  "Z_stabilizer_dimension_inside_Q_counts": {
#|    "0": 16384
#|  },
#|  "short_logical_or_rank_bound": {
#|    "(1, 'rank bound')": 8192,
#|    "(1, 'short logical')": 8192,
#|    "(2, 'short logical')": 16384
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  all_covers/physical_checks.json
#|{
#|  "center_pairing_exhaustion": {
#|    "legal_by_sheet_count": {
#|      "1": 1,
#|      "2": 4,
#|      "3": 16,
#|      "4": 88
#|    },
#|    "sheet_dependent_patterns": {
#|      "1": 0,
#|      "2": 0,
#|      "3": 9,
#|      "4": 60
#|    }
#|  },
#|  "codes": {
#|    "base": {
#|      "n": 12,
#|      "m": 1,
#|      "k": 2,
#|      "components": 1,
#|      "orientations": {
#|        "X syndrome": {
#|          "branch_cycle_sizes": {
#|            "1": 1
#|          },
#|          "branch_orbits": 1,
#|          "compressed_high_rank": 1,
#|          "raw_Q_parity_rank": 3,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 1,
#|          "routing_bin_length": 1,
#|          "routed_words": 0,
#|          "routed_logicals": 0,
#|          "lightest_routed_logical": null
#|        },
#|        "Z syndrome": {
#|          "branch_cycle_sizes": {
#|            "1": 1
#|          },
#|          "branch_orbits": 1,
#|          "compressed_high_rank": 1,
#|          "raw_Q_parity_rank": 3,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 1,
#|          "routing_bin_length": 1,
#|          "routed_words": 0,
#|          "routed_logicals": 0,
#|          "lightest_routed_logical": null
#|        }
#|      }
#|    },
#|    "connected_binary_double": {
#|      "n": 24,
#|      "m": 2,
#|      "k": 4,
#|      "components": 1,
#|      "orientations": {
#|        "X syndrome": {
#|          "branch_cycle_sizes": {
#|            "2": 1
#|          },
#|          "branch_orbits": 1,
#|          "compressed_high_rank": 1,
#|          "raw_Q_parity_rank": 6,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 1,
#|          "routing_bin_length": 1,
#|          "routed_words": 0,
#|          "routed_logicals": 0,
#|          "lightest_routed_logical": null
#|        },
#|        "Z syndrome": {
#|          "branch_cycle_sizes": {
#|            "2": 1
#|          },
#|          "branch_orbits": 1,
#|          "compressed_high_rank": 1,
#|          "raw_Q_parity_rank": 6,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 1,
#|          "routing_bin_length": 1,
#|          "routed_words": 0,
#|          "routed_logicals": 0,
#|          "lightest_routed_logical": null
#|        }
#|      }
#|    },
#|    "dependent_aggregate_rows": {
#|      "n": 36,
#|      "m": 3,
#|      "k": 6,
#|      "components": 1,
#|      "orientations": {
#|        "X syndrome": {
#|          "branch_cycle_sizes": {
#|            "1": 3
#|          },
#|          "branch_orbits": 3,
#|          "compressed_high_rank": 1,
#|          "raw_Q_parity_rank": 7,
#|          "B_supported_check_rank": 2,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 3,
#|          "routing_bin_length": 1,
#|          "routed_words": 2,
#|          "routed_logicals": 2,
#|          "lightest_routed_logical": 6
#|        },
#|        "Z syndrome": {
#|          "branch_cycle_sizes": {
#|            "1": 3
#|          },
#|          "branch_orbits": 3,
#|          "compressed_high_rank": 3,
#|          "raw_Q_parity_rank": 9,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 2,
#|          "logical_dual_branch_cycles": 3,
#|          "routing_bin_length": 1,
#|          "routed_words": 0,
#|          "routed_logicals": 0,
#|          "lightest_routed_logical": null
#|        }
#|      }
#|    },
#|    "base96.json": {
#|      "n": 96,
#|      "m": 8,
#|      "k": 16,
#|      "components": 1,
#|      "orientations": {
#|        "X syndrome": {
#|          "branch_cycle_sizes": {
#|            "2": 4
#|          },
#|          "branch_orbits": 4,
#|          "compressed_high_rank": 4,
#|          "raw_Q_parity_rank": 24,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 4,
#|          "routing_bin_length": 2,
#|          "routed_words": 4,
#|          "routed_logicals": 4,
#|          "lightest_routed_logical": 11
#|        },
#|        "Z syndrome": {
#|          "branch_cycle_sizes": {
#|            "2": 4
#|          },
#|          "branch_orbits": 4,
#|          "compressed_high_rank": 4,
#|          "raw_Q_parity_rank": 24,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 4,
#|          "routing_bin_length": 2,
#|          "routed_words": 4,
#|          "routed_logicals": 4,
#|          "lightest_routed_logical": 11
#|        }
#|      }
#|    },
#|    "PHYS_0001_288_48_7_sparse.json": {
#|      "n": 288,
#|      "m": 24,
#|      "k": 48,
#|      "components": 1,
#|      "orientations": {
#|        "X syndrome": {
#|          "branch_cycle_sizes": {
#|            "6": 4
#|          },
#|          "branch_orbits": 4,
#|          "compressed_high_rank": 4,
#|          "raw_Q_parity_rank": 72,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 4,
#|          "routing_bin_length": 3,
#|          "routed_words": 16,
#|          "routed_logicals": 16,
#|          "lightest_routed_logical": 11
#|        },
#|        "Z syndrome": {
#|          "branch_cycle_sizes": {
#|            "6": 4
#|          },
#|          "branch_orbits": 4,
#|          "compressed_high_rank": 4,
#|          "raw_Q_parity_rank": 72,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 4,
#|          "routing_bin_length": 3,
#|          "routed_words": 16,
#|          "routed_logicals": 16,
#|          "lightest_routed_logical": 11
#|        }
#|      }
#|    },
#|    "PHYS_0001_32928_5488_17_sparse.json": {
#|      "n": 32928,
#|      "m": 2744,
#|      "k": 5488,
#|      "components": 1,
#|      "orientations": {
#|        "X syndrome": {
#|          "branch_cycle_sizes": {
#|            "14": 196
#|          },
#|          "branch_orbits": 196,
#|          "compressed_high_rank": 196,
#|          "raw_Q_parity_rank": 8232,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 196,
#|          "routing_bin_length": 14,
#|          "routed_words": 16,
#|          "routed_logicals": 16,
#|          "lightest_routed_logical": 130
#|        },
#|        "Z syndrome": {
#|          "branch_cycle_sizes": {
#|            "14": 196
#|          },
#|          "branch_orbits": 196,
#|          "compressed_high_rank": 196,
#|          "raw_Q_parity_rank": 8232,
#|          "B_supported_check_rank": 0,
#|          "Q_supported_opposite_check_rank": 0,
#|          "logical_dual_branch_cycles": 196,
#|          "routing_bin_length": 14,
#|          "routed_words": 16,
#|          "routed_logicals": 16,
#|          "lightest_routed_logical": 100
#|        }
#|      }
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  all_covers/verify_ceiling.py
#|"""Check the figure-eight proof reductions on binary CSS Tanner covers. Python 3.10+."""
#|import argparse
#|import itertools
#|import json
#|from collections import Counter
#|from pathlib import Path
#|
#|
#|CHECKS = [[0, 2, 3, 5, 6, 7], [0, 1, 6, 8, 9, 10], [1, 2, 6, 8, 9, 11],
#|          [3, 4, 7, 8, 10, 11], [4, 5, 7, 9, 10, 11]]
#|OTHER = [[0, 1, 2, 3, 4, 5], *CHECKS[1:]]
#|SWAPS = [(), (6,), (2, 9), (10,), (5, 7, 9, 10, 11),
#|         (2, 5), (8,), (2, 6), (4,), (11,)]
#|THREE = [[2,0,0,0,0,0], [1,0,1,1,0,0], [1,0,1,0,0,0], [1,2,0,0,2,0], [1,0,1,0,0,0],
#|         [2,1,0,0,1,0], [0,2,1,1,0,0], [0,0,0,0,0,0], [0,1,0,0,2,0], [0,0,0,0,0,0]]
#|
#|
#|def xor(values):
#|    result = 0
#|    for v in values:
#|        result ^= v
#|    return result
#|
#|
#|def coordinates(mask):
#|    while mask:
#|        bit = mask & -mask
#|        yield bit.bit_length() - 1
#|        mask ^= bit
#|
#|
#|def remainder(word, basis):
#|    while word:
#|        lead = word.bit_length()
#|        if lead not in basis:
#|            break
#|        word ^= basis[lead]
#|    return word
#|
#|
#|def echelon(words):
#|    basis = {}
#|    for v in words:
#|        w = remainder(v, basis)
#|        if w:
#|            basis[w.bit_length()] = w
#|    return basis
#|
#|
#|def bitmask(positions):
#|    return sum(1 << i for i in positions)
#|
#|
#|def cycles(perm):
#|    assert sorted(perm) == list(range(len(perm)))
#|    seen = set()
#|    answer = []
#|    for x in range(len(perm)):
#|        if x in seen:
#|            continue
#|        path = []
#|        y = x
#|        while y not in seen:
#|            path.append(y)
#|            seen.add(y)
#|            y = perm[y]
#|        assert x == y
#|        answer.append(path)
#|    return answer
#|
#|
#|def invert(p):
#|    answer = [None] * len(p)
#|    for i, v in enumerate(p):
#|        assert answer[v] is None
#|        answer[v] = i
#|    return answer
#|
#|
#|def check_local_pairings():
#|    totals = {}
#|    changing = {}
#|    for m in range(1, 5):
#|        permutations = list(itertools.permutations(range(m)))
#|        accepted = switches = 0
#|        # Setting F0=id only relabels center sheets. Test every legal triple.
#|        for f2, f3, f5 in itertools.product(permutations, repeat=3):
#|            if any((1 << z) ^ (1 << f2[z]) ^ (1 << f3[z]) ^ (1 << f5[z])
#|                   for z in range(m)):
#|                continue
#|            bdual = [invert(f5)[f3[z]] for z in range(m)]
#|            assert sorted(map(len, cycles(f2))) == sorted(map(len, cycles(bdual)))
#|            accepted += 1
#|            # Which pair (0 with 2,3,5) matches on this individual Z0 sheet?
#|            patterns = {tuple(q for q,x in enumerate((f2[z], f3[z], f5[z])) if x == z)
#|                        for z in range(m)}
#|            switches += len(patterns) > 1
#|        totals[m] = accepted
#|        changing[m] = switches
#|    assert changing[4] > 0
#|    return {'legal_by_sheet_count': totals, 'sheet_dependent_patterns': changing}
#|
#|
#|class Rows:
#|    def __init__(self, supports, template, m):
#|        assert len(supports) == 5 * m
#|        self.m = m
#|        self.support = supports
#|        self.at = {(i,q): [] for i in range(5) for q in template[i]}
#|        for row, support in enumerate(supports):
#|            i = row // m
#|            assert sorted(q // m for q in support) == template[i]
#|            for q in support:
#|                self.at[i,q // m].append(q % m)
#|        assert all(len(v) == m for v in self.at.values())
#|        self.row = {key: invert(sheets) for key, sheets in self.at.items()}
#|        self.masks = [bitmask(row) for row in supports]
#|        self.basis = echelon(self.masks)
#|
#|    def confined_stabilizer_dim(self, allowed):
#|        active = bitmask(q for t in allowed for q in range(t*self.m,(t+1)*self.m))
#|        return len(self.basis) - len(echelon(row & ~active for row in self.masks))
#|
#|    def syndrome(self, supp):
#|        out = set()
#|        for q in supp:
#|            for i in range(5):
#|                key = (i, q // self.m)
#|                if key in self.row:
#|                    r = i*self.m + self.row[key][q%self.m]
#|                    out.symmetric_difference_update({r})
#|        return out
#|
#|
#|class Region:
#|    def __init__(self, rows, leaves, forest, link, high):
#|        self.m = m = rows.m
#|        self.q = link
#|        self.high = high
#|        self.root = []
#|        for i, t in zip(leaves,forest):
#|            # The root attached to each leaf row, and its physical forest edge.
#|            self.root.append([(rows.row[0,t][u], t*m+u) for u in rows.at[i,t]])
#|        edges = {}
#|        for u in range(m):
#|            tail = self.root[0][rows.row[leaves[0],link][u]]
#|            head = self.root[1][rows.row[leaves[1],link][u]]
#|            edges[tail[0]] = (head[0], [m*link+u, tail[1], head[1]])
#|        assert len(edges) == m
#|        self.next = [edges[i][0] for i in range(m)]
#|        self.edgeword = [edges[i][1] for i in range(m)]
#|        self.orbits = cycles(self.next)
#|        self.orbit = [None]*m
#|        for i,orbit in enumerate(self.orbits):
#|            for u in orbit:
#|                self.orbit[u] = i
#|        self.high_ends = []
#|        self.highword = []
#|        for u in range(m):
#|            left = self.root[0][rows.row[leaves[0],high][u]]
#|            right = self.root[1][rows.row[leaves[1],high][u]]
#|            self.high_ends.append([rows.row[0,high][u], left[0], right[0]])
#|            self.highword.append([m*high+u, left[1], right[1]])
#|        self.wcols = [xor(1 << self.orbit[v] for v in ends) for ends in self.high_ends]
#|
#|    def cycleword(self, orbit):
#|        return xor(bitmask(self.edgeword[x]) for x in orbit)
#|
#|    def bins(self, size):
#|        bins = []
#|        for orbit in self.orbits:
#|            bins.extend(orbit[i:i+size] for i in range(0,len(orbit),size))
#|        return bins
#|
#|    def routed(self, chosen, bins):
#|        endpoints = set()
#|        result = set()
#|        for u in chosen:
#|            for x in self.high_ends[u]:
#|                endpoints.symmetric_difference_update({x})
#|            result.symmetric_difference_update(self.highword[u])
#|        for piece in bins:
#|            flip = False
#|            for x in piece:
#|                flip ^= x in endpoints
#|                if flip:
#|                    result.symmetric_difference_update(self.edgeword[x])
#|            assert not flip
#|        assert {q%self.m for q in result if q//self.m == self.high} == set(chosen)
#|        return result
#|
#|
#|def sample_words(region, bins, m, limit):
#|    bvertex = {v:i for i,b in enumerate(bins) for v in b}
#|    cols = [xor(1 << bvertex[v] for v in ends) for ends in region.high_ends]
#|    # Preserve every long-bin row. On intact short cycles retain a GF(2) row basis.
#|    short_sets = {tuple(o) for o in region.orbits if len(o) <= max(map(len,bins))}
#|    short = {i for i,b in enumerate(bins) if tuple(b) in short_sets}
#|    row_masks = {b:xor(1 << u for u,col in enumerate(cols) if col & (1 << b)) for b in short}
#|    piv = {}
#|    kept = set(range(len(bins))) - short
#|    for i, row in row_masks.items():
#|        w = remainder(row, piv)
#|        if w:
#|            piv[w.bit_length()] = w
#|            kept.add(i)
#|    assert len(piv) <= len(echelon(region.wcols))
#|    keep = bitmask(kept)
#|    augmented = [(col & keep) for col in cols]
#|    dummy = len(bins)
#|    for u,col in enumerate(augmented):
#|        augmented[u] |= ((1 << (3-col.bit_count()))-1) << dummy
#|        assert augmented[u].bit_count() == 3
#|    basis = {}
#|    used = 0
#|    for u,col in enumerate(augmented):
#|        value = col
#|        word = 1 << u
#|        while value.bit_length() in basis:
#|            v,w = basis[value.bit_length()]
#|            value ^= v
#|            word ^= w
#|        if value:
#|            basis[value.bit_length()] = value,word
#|        else:
#|            chosen = list(coordinates(word))
#|            assert xor(cols[k] for k in chosen) == 0
#|            yield chosen
#|            used += 1
#|            if used >= limit:
#|                return
#|
#|
#|def verify(n, xrows, zrows):
#|    assert n % 12 == 0
#|    m = n // 12
#|    x, z = Rows(xrows, CHECKS, m), Rows(zrows, OTHER,m)
#|    assert all(not x.syndrome(row) for row in zrows)
#|    components = list(range(n))
#|    def root(q):
#|        while components[q] != q:
#|            components[q] = components[components[q]]
#|            q = components[q]
#|        return q
#|    for row in xrows+zrows:
#|        first = root(row[0])
#|        for q in row[1:]:
#|            components[root(q)] = first
#|    result = {'n':n,'m':m, 'k':n-len(x.basis)-len(z.basis),
#|              'components':len({root(q) for q in range(n)}),'orientations':{}}
#|    for name, p, s, a_link, a_high, b_link, b_high in [
#|            ('X syndrome',x,z,1,6,7,4), ('Z syndrome',z,x,6,1,4,7)]:
#|        a = Region(p,(1,2),(0,2),a_link,a_high)
#|        b = Region(s,(3,4),(3,5),b_link,b_high)
#|        lengths = sorted(map(len,a.orbits))
#|        assert lengths == sorted(map(len,b.orbits))
#|        cr = len(a.orbits)
#|        wr = len(echelon(a.wcols))
#|        mask = bitmask(q for t in (0,1,2,6) for q in range(t*m,(t+1)*m))
#|        raw = len(echelon(row&mask for row in p.masks))
#|        assert raw == 3*m-cr+wr
#|        backed = p.confined_stabilizer_dim([3,5,b_link])
#|        assert backed <= cr-wr
#|        cap = s.confined_stabilizer_dim([0,1,2,6])
#|        assert cap <= (2*m)//3
#|        # Large physical bases are tested once for every branch orbit.
#|        branch = []
#|        for orb in b.orbits:
#|            w = b.cycleword(orb)
#|            assert w.bit_count() == 3*len(orb)
#|            assert not s.syndrome(coordinates(w))
#|            branch.append(bool(remainder(w, p.basis)))
#|        for r in set(lengths):
#|            short = [i for i,o in enumerate(b.orbits) if len(o)<=r]
#|            if not any(branch[i] for i in short):
#|                assert wr <= cr-len(short)
#|        r = max(1,round(m**(1/3)))
#|        bins = a.bins(r)
#|        route = []
#|        for chosen in sample_words(a,bins,m,16):
#|            w = a.routed(chosen,bins)
#|            assert not p.syndrome(w) and len(w) <= 3*(1+3*r)*len(chosen)
#|            route.append((len(chosen),len(w),bool(remainder(bitmask(w),s.basis))))
#|        result['orientations'][name] = {'branch_cycle_sizes':dict(Counter(lengths)),
#|           'branch_orbits':cr,'compressed_high_rank':wr,'raw_Q_parity_rank':raw,
#|           'B_supported_check_rank':backed,'Q_supported_opposite_check_rank':cap,
#|           'logical_dual_branch_cycles':sum(branch),'routing_bin_length':r,
#|           'routed_words':len(route),'routed_logicals':sum(w[2] for w in route),
#|           'lightest_routed_logical':min((w[1] for w in route if w[2]),default=None)}
#|    return result
#|
#|
#|def main():
#|    parser = argparse.ArgumentParser()
#|    parser.add_argument('--matrix', type=Path,action='append',default=[])
#|    args = parser.parse_args()
#|    double = [[2*q + (sheet ^ (q in swaps)) for q in row]
#|              for row,swaps in zip(CHECKS+OTHER,SWAPS) for sheet in (0,1)]
#|    triple = [[3*q+(sheet+delta)%3 for q,delta in zip(row, shifts)]
#|              for row,shifts in zip(CHECKS+OTHER,THREE) for sheet in range(3)]
#|    code = {'base':verify(12,CHECKS,OTHER), 'connected_binary_double':verify(24,double[:10],double[10:]),
#|            'dependent_aggregate_rows':verify(36,triple[:15],triple[15:])}
#|    assert all(case['components']==1 for case in code.values())
#|    example = code['dependent_aggregate_rows']['orientations']['X syndrome']
#|    assert example['branch_orbits']==3 and example['compressed_high_rank']==1
#|    for path in args.matrix:
#|        data = json.loads(path.read_text())
#|        code[path.name] = verify(data['n'],data['X'],data['Z'])
#|    print(json.dumps({'center_pairing_exhaustion':check_local_pairings(),'codes':code},indent=2))
#|
#|
#|if __name__ == '__main__':
#|    main()
#|
# END MEMBER

# BEGIN MEMBER  abelian/cover_projection.cpp
#|// Enumerate connected supports in a physical base which may lift to a
#|// minimum CSS logical of a commuting Tanner cover. All indices are zero-based.
#|#include <algorithm>
#|#include <array>
#|#include <iostream>
#|#include <string>
#|#include <set>
#|#include <vector>
#|using Row=std::array<int,6>;
#|using Rows=std::vector<Row>;
#|
#|class ProjectionSearch {
#| public:
#|  ProjectionSearch(int n,int stride,int bound,const Rows& checks,const Rows& stabilizers)
#|      : n(n),stride(stride),bound(bound),parity(checks),stabs(stabilizers),inc(n),sinc(n),
#|        counts(checks.size()),where(checks.size(),-1),assigned(n),present(n),
#|        marks(n),extra(n),stopping(bound+1),unresolved(bound+1) {
#|    for(int i=0;i<int(parity.size());i++) for(int q:parity[i])inc[q].push_back(i);
#|    for(int i=0;i<int(stabs.size());i++) for(int q:stabs[i])sinc[q].push_back(i);
#|    for(const auto& v:inc)maxDegree=std::max(maxDegree,int(v.size()));
#|  }
#|  void run(){
#|    for(int q=0;q<n;q+=stride){
#|      root=q;assigned[q]=1;push(q);search(bound-1);pop(q);assigned[q]=0;
#|    }
#|    std::cout<<"nodes "<<nodes<<"\n";
#|    for(int i=1;i<=bound;i++) if(stopping[i]||unresolved[i])
#|      std::cout<<"weight "<<i<<" supports "<<stopping[i]<<" unresolved "<<unresolved[i]<<"\n";
#|  }
#| private:
#|  int n,stride,bound,root=0,maxDegree=0;
#|  const Rows& parity;
#|  const Rows& stabs;
#|  std::vector<std::vector<int>> inc,sinc;
#|  std::vector<int> counts,where,open,support;
#|  std::vector<char> assigned,present;
#|  std::vector<unsigned long long> marks;
#|  unsigned long long stamp=0,nodes=0;
#|  std::vector<int> extra;
#|  std::vector<unsigned long long> stopping,unresolved;
#|
#|  void change(int q,int d){
#|    for(int i:inc[q]){
#|      int old=counts[i];
#|      counts[i]+=d;
#|      if(old==1){
#|        int k=where[i],back=open.back();
#|        open[k]=back;where[back]=k;open.pop_back();where[i]=-1;
#|      }
#|      if(counts[i]==1){where[i]=open.size();open.push_back(i);}
#|    }
#|  }
#|  void push(int q){present[q]=1;support.push_back(q);change(q,1);}
#|  void pop(int q){change(q,-1);support.pop_back();present[q]=0;}
#|
#|  bool forcedShortening()const{
#|    // If four occupied sites of h are joined by parity checks which meet both
#|    // the projected support and h in precisely the same pair, any realization
#|    // occupies at least four sites in one lifted stabilizer row over h.
#|    std::vector<int> candidates;
#|    for(int q:support)candidates.insert(candidates.end(),sinc[q].begin(),sinc[q].end());
#|    std::sort(candidates.begin(),candidates.end());
#|    for(auto it=candidates.begin();it!=candidates.end();){
#|      int h=*it;auto end=std::upper_bound(it,candidates.end(),h);
#|      int size=int(end-it);it=end;
#|      if(size<4)continue;
#|      const Row& row=stabs[h];
#|      std::array<int,6> component{0,1,2,3,4,5};
#|      auto find=[&component](int i){while(component[i]!=i)i=component[i];return i;};
#|      for(int a=0;a<6;a++)if(present[row[a]]){
#|        for(int c:inc[row[a]])if(counts[c]==2){
#|          int number=0,second=-1;
#|          for(int j=0;j<6;j++){
#|            if(std::find(parity[c].begin(),parity[c].end(),row[j])!=parity[c].end()){
#|              number++;if(j!=a)second=j;
#|            }
#|          }
#|          if(number==2&&present[row[second]])component[find(a)]=find(second);
#|        }
#|      }
#|      std::array<int,6> sizes{};
#|      for(int j=0;j<6;j++)if(present[row[j]]&&++sizes[find(j)]>=4)return true;
#|    }
#|    return false;
#|  }
#|
#|  void multiplicities(size_t first,int left,const std::set<int>& hit,bool& feasible){
#|    if(feasible)return;
#|    if(!left){
#|      for(int i:hit){
#|        int sum=0,mx=0;
#|        for(int q:parity[i])if(present[q]){
#|          int v=extra[q]+1;sum+=v;mx=std::max(mx,v);
#|        }
#|        if(sum%2||2*mx>sum)return;
#|      }
#|      feasible=true;return;
#|    }
#|    for(size_t i=first;i<support.size();i++){
#|      int q=support[i];extra[q]++;
#|      multiplicities(i,left-1,hit,feasible);
#|      extra[q]--;
#|      if(feasible)return;
#|    }
#|  }
#|
#|  void search(int left){
#|    nodes++;
#|    std::vector<int> choices;
#|    if(!open.empty()){
#|      if(!left||int(open.size())>left*maxDegree)return;
#|      std::vector<int> ordered=open;
#|      std::sort(ordered.begin(),ordered.end());
#|      unsigned long long id=++stamp;
#|      int best=7,disjoint=0;
#|      for(int i:ordered){
#|        int available=0;bool shared=false;
#|        for(int q:parity[i])if(q>=root&&!assigned[q]){
#|          available++;if(marks[q]==id)shared=true;
#|        }
#|        if(!available)return;
#|        if(available<best){
#|          best=available;choices.clear();
#|          for(int q:parity[i])if(q>=root&&!assigned[q])choices.push_back(q);
#|        }
#|        if(!shared){
#|          if(++disjoint>left)return;
#|          for(int q:parity[i])if(q>=root&&!assigned[q])marks[q]=id;
#|        }
#|      }
#|    }else{
#|      auto size=support.size();stopping[size]++;
#|      std::set<int> hit;
#|      for(int q:support)hit.insert(inc[q].begin(),inc[q].end());
#|      if(!forcedShortening()){
#|        for(int d=0;d<=left;d++){
#|          bool feasible=false;
#|          multiplicities(0,d,hit,feasible);
#|          if(feasible){
#|            int weight=int(size)+d;
#|            if(!unresolved[weight]){
#|              std::cout<<"first "<<weight;
#|              for(int q:support)std::cout<<" "<<q;
#|              std::cout<<"\n";
#|            }
#|            unresolved[weight]++;
#|          }
#|        }
#|      }
#|      if(!left)return;
#|      for(int i:hit)for(int q:parity[i])if(q>=root&&!assigned[q])choices.push_back(q);
#|      std::sort(choices.begin(),choices.end());
#|      choices.erase(std::unique(choices.begin(),choices.end()),choices.end());
#|    }
#|    for(int q:choices){
#|      assigned[q]=1;push(q);search(left-1);pop(q);
#|      // Siblings after this one omit q. The flags are cleared at this node's end.
#|    }
#|    for(int q:choices)assigned[q]=0;
#|  }
#|};
#|
#|int main(int argc,char** argv){
#|  int n,o,nx,nz,cap;
#|  if(argc!=2||!(std::cin>>n>>o>>nx>>nz>>cap))return 2;
#|  Rows x(nx),z(nz);
#|  for(Rows* block:{&x,&z})for(Row& row:*block){
#|    int weight;std::cin>>weight;if(weight!=6)return 3;
#|    for(int& q:row){std::cin>>q;if(q<0||q>=n)return 4;}
#|  }
#|  for(char s:std::string(argv[1])){
#|    if(s!='X'&&s!='Z')return 5;
#|    std::cout<<"sector "<<s<<"\n";
#|    ProjectionSearch test(n,o,cap,s=='X'?z:x,s=='X'?x:z);
#|    test.run();
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  abelian/cover_projection_reference.py
#|"""Reference search for supports of a shortest logical in any commuting Tanner cover."""
#|import argparse
#|import json
#|from collections import Counter
#|from itertools import combinations_with_replacement
#|
#|
#|def search(parent, sector, cap):
#|    parity = parent["Z" if sector == "X" else "X"]
#|    stabilizers = parent[sector]
#|    n = parent["n"]
#|    stride = parent["lift_degree_from_96"]
#|    incident = [[] for _ in range(n)]
#|    stabilizer_incident = [[] for _ in range(n)]
#|    for i, row in enumerate(parity):
#|        for q in row:
#|            incident[q].append(i)
#|    for i, row in enumerate(stabilizers):
#|        for q in row:
#|            stabilizer_incident[q].append(i)
#|    max_degree = max(map(len, incident))
#|    counts = [0] * len(parity)
#|    assigned = [False] * n
#|    sites = []
#|    touched = set()
#|    singletons = set()
#|    stopping = Counter()
#|    unresolved = Counter()
#|    examples = []
#|    nodes = 0
#|
#|    def update(q, delta):
#|        for r in incident[q]:
#|            old = counts[r]
#|            counts[r] += delta
#|            if old == 1:
#|                singletons.remove(r)
#|            if counts[r] == 1:
#|                singletons.add(r)
#|            if old == 0:
#|                touched.add(r)
#|            elif counts[r] == 0:
#|                touched.remove(r)
#|
#|    def forces_shorter(occupied):
#|        relevant = {h for q in occupied for h in stabilizer_incident[q]}
#|        for h in relevant:
#|            row = set(stabilizers[h])
#|            shared = occupied & row
#|            if len(shared) < 4:
#|                continue
#|            component = {q: q for q in shared}
#|
#|            def root(q):
#|                while q != component[q]:
#|                    q = component[q]
#|                return q
#|
#|            for r in {r for q in shared for r in incident[q]}:
#|                opposite = set(parity[r])
#|                pair = occupied & opposite
#|                if len(pair) == 2 and opposite & row == pair:
#|                    a, b = pair
#|                    component[root(a)] = root(b)
#|            if max(Counter(root(q) for q in shared).values()) >= 4:
#|                return True
#|        return False
#|
#|    def possible_weights(occupied):
#|        intersections = [list(occupied.intersection(parity[i])) for i in touched]
#|        for count in range(cap - len(occupied) + 1):
#|            for extra in combinations_with_replacement(sorted(occupied), count):
#|                repeats = Counter(extra)
#|                for hit in intersections:
#|                    terms = [1 + repeats[q] for q in hit]
#|                    total = sum(terms)
#|                    if total % 2 or 2 * max(terms) > total:
#|                        break
#|                else:
#|                    yield len(occupied) + count
#|                    break
#|
#|    def visit(first, remaining):
#|        nonlocal nodes
#|        nodes += 1
#|        if singletons:
#|            if not remaining or len(singletons) > max_degree * remaining:
#|                return
#|            choices = None
#|            covered = set()
#|            disjoint = 0
#|            for r in sorted(singletons):
#|                available = [q for q in parity[r] if q >= first and not assigned[q]]
#|                if not available:
#|                    return
#|                if choices is None or len(available) < len(choices):
#|                    choices = available
#|                if covered.isdisjoint(available):
#|                    disjoint += 1
#|                    if disjoint > remaining:
#|                        return
#|                    covered.update(available)
#|        else:
#|            occupied = set(sites)
#|            stopping[len(occupied)] += 1
#|            if not forces_shorter(occupied):
#|                for weight in possible_weights(occupied):
#|                    unresolved[weight] += 1
#|                    if len(examples) < 15:
#|                        examples.append((weight, sorted(occupied)))
#|            if not remaining:
#|                return
#|            choices = sorted({
#|                q for r in touched for q in parity[r]
#|                if q >= first and not assigned[q]
#|            })
#|        # Assign each completion to its first chosen candidate.
#|        for q in choices:
#|            assigned[q] = True
#|            sites.append(q)
#|            update(q, 1)
#|            visit(first, remaining - 1)
#|            update(q, -1)
#|            sites.pop()
#|        for q in choices:
#|            assigned[q] = False
#|
#|    for first in range(0, n, stride):
#|        sites.append(first)
#|        assigned[first] = True
#|        update(first, 1)
#|        visit(first, cap - 1)
#|        update(first, -1)
#|        sites.pop()
#|        assigned[first] = False
#|    print(sector, "cutoff", cap, "nodes", nodes)
#|    print("Stopping supports", dict(sorted(stopping.items())))
#|    print("Unresolved", dict(sorted(unresolved.items())), "examples", examples)
#|    return nodes, stopping, unresolved
#|
#|
#|def main():
#|    parser = argparse.ArgumentParser()
#|    parser.add_argument("matrix")
#|    parser.add_argument("cutoff", type=int)
#|    parser.add_argument("sector", nargs="?", choices=["X", "Z", "XZ"], default="XZ")
#|    args = parser.parse_args()
#|    with open(args.matrix) as stream:
#|        parent = json.load(stream)
#|    for sector in args.sector:
#|        search(parent, sector, args.cutoff)
#|
#|
#|if __name__ == "__main__":
#|    main()
#|
# END MEMBER
# BEGIN MEMBER  abelian/inheritance_records.json
#|{
#|  "heisenberg7": {
#|    "X": {
#|      "nodes": 94695548,
#|      "stopping_supports": {
#|        "6": 40,
#|        "10": 192,
#|        "11": 192,
#|        "12": 560,
#|        "13": 1194,
#|        "14": 3976,
#|        "15": 6357,
#|        "16": 14114
#|      },
#|      "unresolved": {},
#|      "excluded_through": 16
#|    },
#|    "Z": {
#|      "nodes": 870779878,
#|      "stopping_supports": {
#|        "6": 40,
#|        "10": 192,
#|        "11": 194,
#|        "12": 558,
#|        "13": 1202,
#|        "14": 3988,
#|        "15": 6399,
#|        "16": 14223,
#|        "17": 38038,
#|        "18": 107259
#|      },
#|      "unresolved": {},
#|      "excluded_through": 18
#|    }
#|  },
#|  "heisenberg5b": {
#|    "X": {
#|      "nodes": 863754909,
#|      "stopping_supports": {
#|        "6": 40,
#|        "10": 192,
#|        "11": 192,
#|        "12": 562,
#|        "13": 1198,
#|        "14": 3977,
#|        "15": 6386,
#|        "16": 14294,
#|        "17": 38093,
#|        "18": 107517
#|      },
#|      "unresolved": {},
#|      "excluded_through": 18
#|    },
#|    "Z": {
#|      "nodes": 889304100,
#|      "stopping_supports": {
#|        "6": 40,
#|        "10": 192,
#|        "11": 192,
#|        "12": 558,
#|        "13": 1202,
#|        "14": 3981,
#|        "15": 6371,
#|        "16": 14205,
#|        "17": 37852,
#|        "18": 106742
#|      },
#|      "unresolved": {},
#|      "excluded_through": 18
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  abelian/verify_inherited.py
#|"""Reconstruct physical rows and verify all-descendant exclusions for selected cases."""
#|import argparse
#|import json
#|import subprocess
#|import tempfile
#|from pathlib import Path
#|
#|from verify_covers import HERE, batch_text, make_graph
#|
#|
#|def read_result(stdout,sector):
#|    nodes=None
#|    stopping={}
#|    unresolved={}
#|    for line in stdout.splitlines():
#|        v=line.split()
#|        if v[0]=='sector':
#|            assert v==['sector',sector]
#|        elif v[0]=='nodes':
#|            nodes=int(v[1])
#|        elif v[0]=='weight':
#|            assert v[2]=='supports' and v[4]=='unresolved'
#|            stopping[v[1]]=int(v[3])
#|            if int(v[5]):unresolved[v[1]]=int(v[5])
#|    assert nodes is not None
#|    return {'nodes':nodes,'stopping_supports':stopping,'unresolved':unresolved}
#|
#|
#|def main():
#|    a=argparse.ArgumentParser()
#|    a.add_argument('--case',default='heisenberg5b')
#|    a.add_argument('--sector',choices=['X','Z','XZ'],default='XZ')
#|    args=a.parse_args()
#|    base=json.loads((HERE/'base96.json').read_text())
#|    cases=json.loads((HERE/'voltage_certificates.json').read_text())
#|    case=next(c for c in cases if c['name']==args.case)
#|    expected=json.loads((HERE/'inheritance_records.json').read_text())[args.case]
#|    x,z,_=make_graph(base,case)
#|    with tempfile.TemporaryDirectory() as tmp:
#|        exe=Path(tmp)/'projection'
#|        subprocess.run(['c++','-std=c++17','-O3',str(HERE/'cover_projection.cpp'),'-o',str(exe)],check=True)
#|        for s in args.sector:
#|            entry=expected[s]
#|            raw=batch_text(case['n'],case['degree'],x,z,entry['excluded_through'])
#|            result=subprocess.run([str(exe),s],input=raw,text=True,capture_output=True,check=True)
#|            output=read_result(result.stdout,s)
#|            print(args.case,s,'through',entry['excluded_through'],output,flush=True)
#|            assert output=={k:v for k,v in entry.items() if k!='excluded_through'}
#|            assert not output['unresolved']
#|
#|
#|if __name__=='__main__':
#|    main()
#|
# END MEMBER
# BEGIN MEMBER  double/double_signs.json
#|{"sheets":2,"row_sign_masks":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,2,24,26,26,2,26,2,2,24,26,2,24,26,26,2,24,26,26,2,2,24,26,26,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,56,60,60,56,0,56,56,0,0,4,56,56,0,4,0,56,56,56,56,0,0,0,0,0,0,56,60,60,56,0,56,56,0,0,4,56,56,0,4,0,56,56,56,56,0,0,0,0,0,0,56,60,60,56,0,56,56,0,0,4,56,56,0,4,0,56,56,56,56,0,0,0,0,0,0,56,60,60,56,0,56,56,0,0,4,56,56,0,4,0,56,56,56,56,0,0,0,0,0,0,56,60,60,56,0,56,56,0,0,4,56,56,0,4,0,56,56,56,56,56,36,28,28,60,0,60,32,28,32,24,32,56,0,32,56,60,24,24,36,56,32,32,36,60,56,36,28,28,60,0,60,32,28,32,24,32,56,0,32,56,60,24,24,36,56,32,32,36,60,56,36,28,28,60,0,60,32,28,32,24,32,56,0,32,56,60,24,24,36,56,32,32,36,60,56,36,28,28,60,0,60,32,28,32,24,32,56,0,32,56,60,24,24,36,56,32,32,36,60,56,36,28,28,60,0,60,32,28,32,24,32,56,0,32,56,60,24,24,36,56,32,32,36,60,60,0,0,60,0,0,4,56,56,4,56,0,60,60,56,0,60,56,56,60,4,4,4,4,0,60,0,0,60,0,0,4,56,56,4,56,0,60,60,56,0,60,56,56,60,4,4,4,4,0,60,0,0,60,0,0,4,56,56,4,56,0,60,60,56,0,60,56,56,60,4,4,4,4,0,60,0,0,60,0,0,4,56,56,4,56,0,60,60,56,0,60,56,56,60,4,4,4,4,0,60,0,0,60,0,0,4,56,56,4,56,0,60,60,56,0,60,56,56,60,4,4,4,4,0,28,60,4,28,24,56,32,36,24,4,28,36,36,0,60,36,36,36,0,4,4,32,28,36,60,28,60,4,28,24,56,32,36,24,4,28,36,36,0,60,36,36,36,0,4,4,32,28,36,60,28,60,4,28,24,56,32,36,24,4,28,36,36,0,60,36,36,36,0,4,4,32,28,36,60,28,60,4,28,24,56,32,36,24,4,28,36,36,0,60,36,36,36,0,4,4,32,28,36,60,28,60,4,28,24,56,32,36,24,4,28,36,36,0,60,36,36,36,0,4,4,32,28,36,60,0,60,4,4,60,56,0,4,4,56,0,0,0,60,60,4,60,56,56,56,60,0,4,56,0,0,60,4,4,60,56,0,4,4,56,0,0,0,60,60,4,60,56,56,56,60,0,4,56,0,0,60,4,4,60,56,0,4,4,56,0,0,0,60,60,4,60,56,56,56,60,0,4,56,0,0,60,4,4,60,56,0,4,4,56,0,0,0,60,60,4,60,56,56,56,60,0,4,56,0,0,60,4,4,60,56,0,4,4,56,0,0,0,60,60,4,60,56,56,56,60,0,4,56,0,0,0,28,24,28,4,36,36,28,0,56,28,28,32,0,60,4,28,36,24,24,32,4,4,32,0,0,28,24,28,4,36,36,28,0,56,28,28,32,0,60,4,28,36,24,24,32,4,4,32,0,0,28,24,28,4,36,36,28,0,56,28,28,32,0,60,4,28,36,24,24,32,4,4,32,0,0,28,24,28,4,36,36,28,0,56,28,28,32,0,60,4,28,36,24,24,32,4,4,32,0,0,28,24,28,4,36,36,28,0,56,28,28,32,0,60,4,28,36,24,24,32,4,4,32,56,60,60,56,0,4,4,0,0,0,60,4,56,60,60,0,4,4,56,56,56,0,4,0,60,56,60,60,56,0,4,4,0,0,0,60,4,56,60,60,0,4,4,56,56,56,0,4,0,60,56,60,60,56,0,4,4,0,0,0,60,4,56,60,60,0,4,4,56,56,56,0,4,0,60,56,60,60,56,0,4,4,0,0,0,60,4,56,60,60,0,4,4,56,56,56,0,4,0,60,56,60,60,56,0,4,4,0,0,0,60,4,56,60,60,0,4,4,56,56,56,0,4,0,60,24,4,56,32,28,32,56,60,36,24,28,32,0,4,32,56,24,28,32,4,32,32,0,60,36,24,4,56,32,28,32,56,60,36,24,28,32,0,4,32,56,24,28,32,4,32,32,0,60,36,24,4,56,32,28,32,56,60,36,24,28,32,0,4,32,56,24,28,32,4,32,32,0,60,36,24,4,56,32,28,32,56,60,36,24,28,32,0,4,32,56,24,28,32,4,32,32,0,60,36,24,4,56,32,28,32,56,60,36,24,28,32,0,4,32,56,24,28,32,4,32,32,0,60,36,0,60,0,56,4,0,56,0,60,4,0,4,56,4,56,4,60,0,4,60,0,0,60,0,60,0,60,0,56,4,0,56,0,60,4,0,4,56,4,56,4,60,0,4,60,0,0,60,0,60,0,60,0,56,4,0,56,0,60,4,0,4,56,4,56,4,60,0,4,60,0,0,60,0,60,0,60,0,56,4,0,56,0,60,4,0,4,56,4,56,4,60,0,4,60,0,0,60,0,60,0,60,0,56,4,0,56,0,60,4,0,4,56,4,56,4,60,0,4,60,0,0,60,0,60,28,36,56,0,28,56,28,32,28,4,24,32,60,60,36,24,60,0,28,36,28,0,60,32,28,28,36,56,0,28,56,28,32,28,4,24,32,60,60,36,24,60,0,28,36,28,0,60,32,28,28,36,56,0,28,56,28,32,28,4,24,32,60,60,36,24,60,0,28,36,28,0,60,32,28,28,36,56,0,28,56,28,32,28,4,24,32,60,60,36,24,60,0,28,36,28,0,60,32,28,28,36,56,0,28,56,28,32,28,4,24,32,60,60,36,24,60,0,28,36,28,0,60,32,28,0,4,0,0,4,0,0,4,60,56,60,4,0,56,0,60,56,60,4,60,60,0,56,0,4,0,4,0,0,4,0,0,4,60,56,60,4,0,56,0,60,56,60,4,60,60,0,56,0,4,0,4,0,0,4,0,0,4,60,56,60,4,0,56,0,60,56,60,4,60,60,0,56,0,4,0,4,0,0,4,0,0,4,60,56,60,4,0,56,0,60,56,60,4,60,60,0,56,0,4,0,4,0,0,4,0,0,4,60,56,60,4,0,56,0,60,56,60,4,60,60,0,56,0,4,58,4,30,38,34,2,26,30,36,6,6,28,26,26,62,4,62,26,26,30,28,26,62,58,38,58,4,30,38,34,2,26,30,36,6,6,28,26,26,62,4,62,26,26,30,28,26,62,58,38,58,4,30,38,34,2,26,30,36,6,6,28,26,26,62,4,62,26,26,30,28,26,62,58,38,58,4,30,38,34,2,26,30,36,6,6,28,26,26,62,4,62,26,26,30,28,26,62,58,38,58,4,30,38,34,2,26,30,36,6,6,28,26,26,62,4,62,26,26,30,28,26,62,58,38,62,56,2,58,62,62,6,62,0,6,6,0,62,58,2,56,62,62,6,62,0,6,62,62,6,62,56,2,58,62,62,6,62,0,6,6,0,62,58,2,56,62,62,6,62,0,6,62,62,6,62,56,2,58,62,62,6,62,0,6,6,0,62,58,2,56,62,62,6,62,0,6,62,62,6,62,56,2,58,62,62,6,62,0,6,6,0,62,58,2,56,62,62,6,62,0,6,62,62,6,62,56,2,58,62,62,6,62,0,6,6,0,62,58,2,56,62,62,6,62,0,6,62,62,6,28,0,4,32,36,28,4,60,36,28,32,36,60,56,28,0,28,36,28,56,32,24,0,60,24,28,0,4,32,36,28,4,60,36,28,32,36,60,56,28,0,28,36,28,56,32,24,0,60,24,28,0,4,32,36,28,4,60,36,28,32,36,60,56,28,0,28,36,28,56,32,24,0,60,24,28,0,4,32,36,28,4,60,36,28,32,36,60,56,28,0,28,36,28,56,32,24,0,60,24,28,0,4,32,36,28,4,60,36,28,32,36,60,56,28,0,28,36,28,56,32,24,0,60,24,0,60,0,56,4,0,60,4,60,4,4,0,60,4,60,4,56,0,0,60,4,0,60,4,60,0,60,0,56,4,0,60,4,60,4,4,0,60,4,60,4,56,0,0,60,4,0,60,4,60,0,60,0,56,4,0,60,4,60,4,4,0,60,4,60,4,56,0,0,60,4,0,60,4,60,0,60,0,56,4,0,60,4,60,4,4,0,60,4,60,4,56,0,0,60,4,0,60,4,60,0,60,0,56,4,0,60,4,60,4,4,0,60,4,60,4,56,0,0,60,4,0,60,4,60,4,32,24,36,60,0,4,28,32,28,24,32,4,56,32,60,0,24,36,36,56,36,32,24,0,4,32,24,36,60,0,4,28,32,28,24,32,4,56,32,60,0,24,36,36,56,36,32,24,0,4,32,24,36,60,0,4,28,32,28,24,32,4,56,32,60,0,24,36,36,56,36,32,24,0,4,32,24,36,60,0,4,28,32,28,24,32,4,56,32,60,0,24,36,36,56,36,32,24,0,4,32,24,36,60,0,4,28,32,28,24,32,4,56,32,60,0,24,36,36,56,36,32,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,36,0,36,36,36,36,36,36,0,36,36,0,36,36,36,0,36,36,36,36,0,36,36,36,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,24,24,24,0,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,24,24,24,0,24,0,0,24,24,0,24,24,24,0,24,24,24,0,0,24,24,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,24,24,24,0,0,0,0,24,24,24,24,24,24,0,0,24,24,0,0,24,24,24,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,2,2,0,2,2,58,56,58,58,2,58,56,0,0,2,58,58,0,2,0,58,56,56,58,2,2,2,0,2,2,58,56,58,58,2,58,56,0,0,2,58,58,0,2,0,58,56,56,58,2,2,2,0,2,2,58,56,58,58,2,58,56,0,0,2,58,58,0,2,0,58,56,56,58,2,2,2,0,2,2,58,56,58,58,2,58,56,0,0,2,58,58,0,2,0,58,56,56,58,2,2,2,0,2,2,58,56,58,58,2,58,56,0,0,2,58,58,0,2,0,58,56,56,58,26,2,58,24,24,32,26,0,56,32,56,34,26,32,2,26,26,58,58,34,24,2,2,32,26,26,2,58,24,24,32,26,0,56,32,56,34,26,32,2,26,26,58,58,34,24,2,2,32,26,26,2,58,24,24,32,26,0,56,32,56,34,26,32,2,26,26,58,58,34,24,2,2,32,26,26,2,58,24,24,32,26,0,56,32,56,34,26,32,2,26,26,58,58,34,24,2,2,32,26,26,2,58,24,24,32,26,0,56,32,56,34,26,32,2,26,26,58,58,34,24,2,2,32,26,58,0,0,56,2,2,0,58,58,2,56,2,56,56,58,0,58,58,58,58,2,0,2,2,2,58,0,0,56,2,2,0,58,58,2,56,2,56,56,58,0,58,58,58,58,2,0,2,2,2,58,0,0,56,2,2,0,58,58,2,56,2,56,56,58,0,58,58,58,58,2,0,2,2,2,58,0,0,56,2,2,0,58,58,2,56,2,56,56,58,0,58,58,58,58,2,0,2,2,2,58,0,0,56,2,2,0,58,58,2,56,2,56,56,58,0,58,58,58,58,2,0,2,2,2,26,58,2,24,24,56,32,32,26,0,26,34,34,0,56,32,34,32,2,2,0,32,24,32,58,26,58,2,24,24,56,32,32,26,0,26,34,34,0,56,32,34,32,2,2,0,32,24,32,58,26,58,2,24,24,56,32,32,26,0,26,34,34,0,56,32,34,32,2,2,0,32,24,32,58,26,58,2,24,24,56,32,32,26,0,26,34,34,0,56,32,34,32,2,2,0,32,24,32,58,26,58,2,24,24,56,32,32,26,0,26,34,34,0,56,32,34,32,2,2,0,32,24,32,58,0,58,0,0,58,56,2,2,0,56,0,0,2,56,58,2,56,58,58,58,56,2,0,56,2,0,58,0,0,58,56,2,2,0,56,0,0,2,56,58,2,56,58,58,58,56,2,0,56,2,0,58,0,0,58,56,2,2,0,56,0,0,2,56,58,2,56,58,58,58,56,2,0,56,2,0,58,0,0,58,56,2,2,0,56,0,0,2,56,58,2,56,58,58,58,56,2,0,56,2,0,58,0,0,58,56,2,2,0,56,0,0,2,56,58,2,56,58,58,58,56,2,0,56,2,34,34,58,56,24,34,0,2,26,32,26,58,56,32,34,24,34,56,2,26,58,32,34,34,0,34,34,58,56,24,34,0,2,26,32,26,58,56,32,34,24,34,56,2,26,58,32,34,34,0,34,34,58,56,24,34,0,2,26,32,26,58,56,32,34,24,34,56,2,26,58,32,34,34,0,34,34,58,56,24,34,0,2,26,32,26,58,56,32,34,24,34,56,2,26,58,32,34,34,0,34,34,58,56,24,34,0,2,26,32,26,58,56,32,34,24,34,56,2,26,58,32,34,34,0,56,58,56,58,0,0,2,2,0,0,56,2,58,56,56,2,2,2,58,56,58,0,0,0,58,56,58,56,58,0,0,2,2,0,0,56,2,58,56,56,2,2,2,58,56,58,0,0,0,58,56,58,56,58,0,0,2,2,0,0,56,2,58,56,56,2,2,2,58,56,58,0,0,0,58,56,58,56,58,0,0,2,2,0,0,56,2,58,56,56,2,2,2,58,56,58,0,0,0,58,56,58,56,58,0,0,2,2,0,0,56,2,58,56,56,2,2,2,58,56,58,0,0,0,58,24,2,58,34,24,34,58,56,32,26,26,32,0,2,34,58,26,26,32,0,34,32,2,58,32,24,2,58,34,24,34,58,56,32,26,26,32,0,2,34,58,26,26,32,0,34,32,2,58,32,24,2,58,34,24,34,58,56,32,26,26,32,0,2,34,58,26,26,32,0,34,32,2,58,32,24,2,58,34,24,34,58,56,32,26,26,32,0,2,34,58,26,26,32,0,34,32,2,58,32,24,2,58,34,24,34,58,56,32,26,26,32,0,2,34,58,26,26,32,0,34,32,2,58,32,0,56,0,56,0,0,56,6,62,0,0,0,56,0,56,6,56,0,0,62,0,0,56,0,56,0,56,0,56,0,0,56,6,62,0,0,0,56,0,56,6,56,0,0,62,0,0,56,0,56,0,56,0,56,0,0,56,6,62,0,0,0,56,0,56,6,56,0,0,62,0,0,56,0,56,0,56,0,56,0,0,56,6,62,0,0,0,56,0,56,6,56,0,0,62,0,0,56,0,56,0,56,0,56,0,0,56,6,62,0,0,0,56,0,56,6,56,0,0,62,0,0,56,0,56,24,38,62,6,30,56,30,32,30,0,24,32,56,56,32,24,62,0,24,38,24,0,56,38,30,24,38,62,6,30,56,30,32,30,0,24,32,56,56,32,24,62,0,24,38,24,0,56,38,30,24,38,62,6,30,56,30,32,30,0,24,32,56,56,32,24,62,0,24,38,24,0,56,38,30,24,38,62,6,30,56,30,32,30,0,24,32,56,56,32,24,62,0,24,38,24,0,56,38,30,24,38,62,6,30,56,30,32,30,0,24,32,56,56,32,24,62,0,24,38,24,0,56,38,30,6,0,0,6,0,0,6,0,56,62,56,0,6,62,0,56,62,56,0,62,62,6,62,6,0,6,0,0,6,0,0,6,0,56,62,56,0,6,62,0,56,62,56,0,62,62,6,62,6,0,6,0,0,6,0,0,6,0,56,62,56,0,6,62,0,56,62,56,0,62,62,6,62,6,0,6,0,0,6,0,0,6,0,56,62,56,0,6,62,0,56,62,56,0,62,62,6,62,6,0,6,0,0,6,0,0,6,0,56,62,56,0,6,62,0,56,62,56,0,62,62,6,62,6,0,62,6,30,38,32,0,24,30,32,6,6,30,30,24,62,6,62,30,24,30,30,24,62,62,38,62,6,30,38,32,0,24,30,32,6,6,30,30,24,62,6,62,30,24,30,30,24,62,62,38,62,6,30,38,32,0,24,30,32,6,6,30,30,24,62,6,62,30,24,30,30,24,62,62,38,62,6,30,38,32,0,24,30,32,6,6,30,30,24,62,6,62,30,24,30,30,24,62,62,38,62,6,30,38,32,0,24,30,32,6,6,30,30,24,62,6,62,30,24,30,30,24,62,62,38,56,62,6,62,62,56,0,62,6,0,0,0,56,62,6,62,62,56,0,56,6,0,62,56,0,56,62,6,62,62,56,0,62,6,0,0,0,56,62,6,62,62,56,0,56,6,0,62,56,0,56,62,6,62,62,56,0,62,6,0,0,0,56,62,6,62,62,56,0,56,6,0,62,56,0,56,62,6,62,62,56,0,62,6,0,0,0,56,62,6,62,62,56,0,56,6,0,62,56,0,56,62,6,62,62,56,0,62,6,0,0,0,56,62,6,62,62,56,0,56,6,0,62,56,0,24,0,6,32,38,30,6,62,38,24,32,38,62,56,24,6,30,38,30,56,32,24,6,62,24,24,0,6,32,38,30,6,62,38,24,32,38,62,56,24,6,30,38,30,56,32,24,6,62,24,24,0,6,32,38,30,6,62,38,24,32,38,62,56,24,6,30,38,30,56,32,24,6,62,24,24,0,6,32,38,30,6,62,38,24,32,38,62,56,24,6,30,38,30,56,32,24,6,62,24,24,0,6,32,38,30,6,62,38,24,32,38,62,56,24,6,30,38,30,56,32,24,6,62,24,0,62,6,56,0,6,62,0,56,0,6,6,56,6,62,0,62,6,0,56,0,0,62,0,62,0,62,6,56,0,6,62,0,56,0,6,6,56,6,62,0,62,6,0,56,0,0,62,0,62,0,62,6,56,0,6,62,0,56,0,6,6,56,6,62,0,62,6,0,56,0,0,62,0,62,0,62,6,56,0,6,62,0,56,0,6,6,56,6,62,0,62,6,0,56,0,0,62,0,62,0,62,6,56,0,6,62,0,56,0,6,6,56,6,62,0,62,6,0,56,0,0,62,0,62,0,38,24,32,62,0,0,30,38,24,30,32,0,62,32,56,0,30,32,38,56,32,32,30,6,0,38,24,32,62,0,0,30,38,24,30,32,0,62,32,56,0,30,32,38,56,32,32,30,6,0,38,24,32,62,0,0,30,38,24,30,32,0,62,32,56,0,30,32,38,56,32,32,30,6,0,38,24,32,62,0,0,30,38,24,30,32,0,62,32,56,0,30,32,38,56,32,32,30,6,0,38,24,32,62,0,0,30,38,24,30,32,0,62,32,56,0,30,32,38,56,32,32,30,6],"parent":"heisenberg5b","n":24000,"k":4000,"quotient_subgroup":[25],"character":317080320019177472,"source_dimension":59}
#|
# END MEMBER
# BEGIN MEMBER  double/enumerate_words.cpp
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
# BEGIN MEMBER  double/native_x_words.txt
#|X 19 0 96 1006410717 16 0
#|X logical 250 646 1146 1250 1646 2184 2243 3146 4446 4661 4966 5184 5453 5729 6243 6646 6750 7453 7999
#|X logical 250 646 1146 1250 1646 2184 2243 3146 4661 4966 5184 5453 6243 6646 6750 7453 9623 10998 11588
#|X logical 250 681 1250 1681 1841 2750 2810 3841 4060 4293 4607 5356 5511 5750 6243 6250 6810 7092 7511
#|X logical 250 681 1250 1681 1841 2750 2810 3841 4060 4293 5511 5750 6243 6250 6810 7511 9184 10313 11309
#|X logical 250 1250 1841 2750 2810 3841 4060 4293 4607 5356 5511 5750 6250 6810 7092 7511 8681 9681 10681
#|X logical 250 1250 1841 2750 2810 3841 4060 4293 5511 5750 6250 6810 7511 8681 9184 9681 10313 10681 11309
#|X logical 375 500 1000 1375 1500 2063 2122 3000 4261 4542 4781 5063 5291 5605 6122 6500 6875 7291 7812
#|X logical 375 500 1000 1375 1500 2063 2122 3000 4542 4781 5063 5291 6122 6500 6875 7291 9740 10874 11672
#|X logical 375 560 1375 1560 1966 2875 2935 3966 4148 4415 4694 5483 5721 5875 6122 6375 6935 7153 7721
#|X logical 375 560 1375 1560 1966 2875 2935 3966 4148 4415 5721 5875 6122 6375 6935 7721 9004 10379 11431
#|X logical 375 1375 1966 2875 2935 3966 4148 4415 4694 5483 5721 5875 6375 6935 7153 7721 8560 9560 10560
#|X logical 375 1375 1966 2875 2935 3966 4148 4415 5721 5875 6375 6935 7721 8560 9004 9560 10379 10560 11431
#|X logical 500 1000 1500 2063 2122 3000 4261 4542 4781 5063 5291 5605 6122 6500 7291 7812 8375 9375 10375
#|X logical 500 1000 1500 2063 2122 3000 4542 4781 5063 5291 6122 6500 7291 8375 9375 9740 10375 10874 11672
#|X logical 625 1125 1625 2185 2246 3125 4427 4666 4973 5185 5455 5732 6246 6625 7455 7977 8259 9259 10259
#|X logical 625 1125 1625 2185 2246 3125 4666 4973 5185 5455 6246 6625 7455 8259 9259 9601 10259 10976 11590
#|
# END MEMBER
# BEGIN MEMBER  double/native_z_words.txt
#|Z 19 0 96 1032373602 19 0
#|Z logical 0 469 500 1469 1909 2844 3000 3063 4063 4573 4812 5322 5514 6063 6469 6500 7322 7514 7844
#|Z logical 0 469 500 1469 1909 2844 3000 3063 4063 4573 5322 6063 6469 6500 7322 7844 9753 10753 11116
#|Z logical 0 469 1469 2844 3000 3063 4063 4573 4812 5322 5514 6063 6469 7322 7514 7844 8000 9909 10500
#|Z logical 0 469 1469 2844 3000 3063 4063 4573 5322 6063 6469 7322 7844 8000 9753 9909 10500 10753 11116
#|Z logical 125 346 625 1346 1789 2882 3125 3185 4185 4698 4977 5489 5637 6185 6346 6625 7489 7637 7882
#|Z logical 125 346 625 1346 1789 2882 3125 3185 4185 4698 5489 6185 6346 6625 7489 7882 9881 10881 11244
#|Z logical 125 346 1346 2882 3125 3185 4185 4698 4977 5489 5637 6185 6346 7489 7637 7882 8125 9789 10625
#|Z logical 125 346 1346 2882 3125 3185 4185 4698 5489 6185 6346 7489 7882 8125 9789 9881 10625 10881 11244
#|Z logical 250 646 841 1146 1646 2120 3750 3841 4092 4324 4750 5260 5541 6250 6646 6750 7120 7260 7541
#|Z logical 250 646 841 1146 1646 2120 3750 3841 4324 4750 5541 6250 6646 6750 7120 7541 9340 10340 11960
#|Z logical 375 457 929 1902 2176 2690 2929 3176 3375 3690 4209 4375 4668 4690 5457 8457 9902 10375 10929
#|Z logical 375 446 998 1972 2245 2739 2998 3245 3446 3739 4127 4446 4713 4739 5375 8375 9972 10446 10998
#|Z logical 375 998 1446 1972 2245 2729 2739 2998 3245 3739 4127 4713 4739 5375 5729 8375 9972 10446 10998
#|Z logical 375 500 966 1000 1500 2184 3875 3966 4153 4446 4875 5387 5729 6375 6500 6875 7184 7387 7729
#|Z logical 375 500 966 1000 1500 2184 3875 3966 4446 4875 5729 6375 6500 6875 7184 7729 9409 10409 11779
#|Z logical 500 966 1500 2184 3875 3966 4153 4446 4875 5387 5729 6500 6875 7184 7387 7729 8966 9000 10375
#|Z logical 500 966 1500 2184 3875 3966 4446 4875 5729 6500 6875 7184 7729 8966 9000 9409 10375 10409 11779
#|Z logical 625 848 1625 2103 3759 3848 4099 4300 4759 5269 5546 6625 6759 7103 7269 7546 8848 9125 10259
#|Z logical 625 848 1625 2103 3759 3848 4300 4759 5546 6625 6759 7103 7546 8848 9125 9347 10259 10347 11967
#|
# END MEMBER
# BEGIN MEMBER  double/parent_12000_sparse.json
#|{"n":12000,"k":2000,"d_X_lower":19,"d_Z_lower":19,"d_X_upper":19,"d_Z_upper":19,"index_base":0,"lift_degree_from_96":125,"root_12_projection_divisor":1000,"indexing":"For data and for each check sector, index // lift_degree_from_96 gives the 96-site parent type. index // root_12_projection_divisor gives the original 12-site type.","X":[[0,2000,3000,5000,6000,7000],[1,2001,3001,5001,6001,7001],[2,2002,3002,5002,6002,7002],[3,2003,3003,5003,6003,7003],[4,2004,3004,5004,6004,7004],[5,2005,3005,5005,6005,7005],[6,2006,3006,5006,6006,7006],[7,2007,3007,5007,6007,7007],[8,2008,3008,5008,6008,7008],[9,2009,3009,5009,6009,7009],[10,2010,3010,5010,6010,7010],[11,2011,3011,5011,6011,7011],[12,2012,3012,5012,6012,7012],[13,2013,3013,5013,6013,7013],[14,2014,3014,5014,6014,7014],[15,2015,3015,5015,6015,7015],[16,2016,3016,5016,6016,7016],[17,2017,3017,5017,6017,7017],[18,2018,3018,5018,6018,7018],[19,2019,3019,5019,6019,7019],[20,2020,3020,5020,6020,7020],[21,2021,3021,5021,6021,7021],[22,2022,3022,5022,6022,7022],[23,2023,3023,5023,6023,7023],[24,2024,3024,5024,6024,7024],[25,2025,3025,5025,6025,7025],[26,2026,3026,5026,6026,7026],[27,2027,3027,5027,6027,7027],[28,2028,3028,5028,6028,7028],[29,2029,3029,5029,6029,7029],[30,2030,3030,5030,6030,7030],[31,2031,3031,5031,6031,7031],[32,2032,3032,5032,6032,7032],[33,2033,3033,5033,6033,7033],[34,2034,3034,5034,6034,7034],[35,2035,3035,5035,6035,7035],[36,2036,3036,5036,6036,7036],[37,2037,3037,5037,6037,7037],[38,2038,3038,5038,6038,7038],[39,2039,3039,5039,6039,7039],[40,2040,3040,5040,6040,7040],[41,2041,3041,5041,6041,7041],[42,2042,3042,5042,6042,7042],[43,2043,3043,5043,6043,7043],[44,2044,3044,5044,6044,7044],[45,2045,3045,5045,6045,7045],[46,2046,3046,5046,6046,7046],[47,2047,3047,5047,6047,7047],[48,2048,3048,5048,6048,7048],[49,2049,3049,5049,6049,7049],[50,2050,3050,5050,6050,7050],[51,2051,3051,5051,6051,7051],[52,2052,3052,5052,6052,7052],[53,2053,3053,5053,6053,7053],[54,2054,3054,5054,6054,7054],[55,2055,3055,5055,6055,7055],[56,2056,3056,5056,6056,7056],[57,2057,3057,5057,6057,7057],[58,2058,3058,5058,6058,7058],[59,2059,3059,5059,6059,7059],[60,2060,3060,5060,6060,7060],[61,2061,3061,5061,6061,7061],[62,2062,3062,5062,6062,7062],[63,2063,3063,5063,6063,7063],[64,2064,3064,5064,6064,7064],[65,2065,3065,5065,6065,7065],[66,2066,3066,5066,6066,7066],[67,2067,3067,5067,6067,7067],[68,2068,3068,5068,6068,7068],[69,2069,3069,5069,6069,7069],[70,2070,3070,5070,6070,7070],[71,2071,3071,5071,6071,7071],[72,2072,3072,5072,6072,7072],[73,2073,3073,5073,6073,7073],[74,2074,3074,5074,6074,7074],[75,2075,3075,5075,6075,7075],[76,2076,3076,5076,6076,7076],[77,2077,3077,5077,6077,7077],[78,2078,3078,5078,6078,7078],[79,2079,3079,5079,6079,7079],[80,2080,3080,5080,6080,7080],[81,2081,3081,5081,6081,7081],[82,2082,3082,5082,6082,7082],[83,2083,3083,5083,6083,7083],[84,2084,3084,5084,6084,7084],[85,2085,3085,5085,6085,7085],[86,2086,3086,5086,6086,7086],[87,2087,3087,5087,6087,7087],[88,2088,3088,5088,6088,7088],[89,2089,3089,5089,6089,7089],[90,2090,3090,5090,6090,7090],[91,2091,3091,5091,6091,7091],[92,2092,3092,5092,6092,7092],[93,2093,3093,5093,6093,7093],[94,2094,3094,5094,6094,7094],[95,2095,3095,5095,6095,7095],[96,2096,3096,5096,6096,7096],[97,2097,3097,5097,6097,7097],[98,2098,3098,5098,6098,7098],[99,2099,3099,5099,6099,7099],[100,2100,3100,5100,6100,7100],[101,2101,3101,5101,6101,7101],[102,2102,3102,5102,6102,7102],[103,2103,3103,5103,6103,7103],[104,2104,3104,5104,6104,7104],[105,2105,3105,5105,6105,7105],[106,2106,3106,5106,6106,7106],[107,2107,3107,5107,6107,7107],[108,2108,3108,5108,6108,7108],[109,2109,3109,5109,6109,7109],[110,2110,3110,5110,6110,7110],[111,2111,3111,5111,6111,7111],[112,2112,3112,5112,6112,7112],[113,2113,3113,5113,6113,7113],[114,2114,3114,5114,6114,7114],[115,2115,3115,5115,6115,7115],[116,2116,3116,5116,6116,7116],[117,2117,3117,5117,6117,7117],[118,2118,3118,5118,6118,7118],[119,2119,3119,5119,6119,7119],[120,2120,3120,5120,6120,7120],[121,2121,3121,5121,6121,7121],[122,2122,3122,5122,6122,7122],[123,2123,3123,5123,6123,7123],[124,2124,3124,5124,6124,7124],[125,2125,3125,5125,6125,7125],[126,2126,3126,5126,6126,7126],[127,2127,3127,5127,6127,7127],[128,2128,3128,5128,6128,7128],[129,2129,3129,5129,6129,7129],[130,2130,3130,5130,6130,7130],[131,2131,3131,5131,6131,7131],[132,2132,3132,5132,6132,7132],[133,2133,3133,5133,6133,7133],[134,2134,3134,5134,6134,7134],[135,2135,3135,5135,6135,7135],[136,2136,3136,5136,6136,7136],[137,2137,3137,5137,6137,7137],[138,2138,3138,5138,6138,7138],[139,2139,3139,5139,6139,7139],[140,2140,3140,5140,6140,7140],[141,2141,3141,5141,6141,7141],[142,2142,3142,5142,6142,7142],[143,2143,3143,5143,6143,7143],[144,2144,3144,5144,6144,7144],[145,2145,3145,5145,6145,7145],[146,2146,3146,5146,6146,7146],[147,2147,3147,5147,6147,7147],[148,2148,3148,5148,6148,7148],[149,2149,3149,5149,6149,7149],[150,2150,3150,5150,6150,7150],[151,2151,3151,5151,6151,7151],[152,2152,3152,5152,6152,7152],[153,2153,3153,5153,6153,7153],[154,2154,3154,5154,6154,7154],[155,2155,3155,5155,6155,7155],[156,2156,3156,5156,6156,7156],[157,2157,3157,5157,6157,7157],[158,2158,3158,5158,6158,7158],[159,2159,3159,5159,6159,7159],[160,2160,3160,5160,6160,7160],[161,2161,3161,5161,6161,7161],[162,2162,3162,5162,6162,7162],[163,2163,3163,5163,6163,7163],[164,2164,3164,5164,6164,7164],[165,2165,3165,5165,6165,7165],[166,2166,3166,5166,6166,7166],[167,2167,3167,5167,6167,7167],[168,2168,3168,5168,6168,7168],[169,2169,3169,5169,6169,7169],[170,2170,3170,5170,6170,7170],[171,2171,3171,5171,6171,7171],[172,2172,3172,5172,6172,7172],[173,2173,3173,5173,6173,7173],[174,2174,3174,5174,6174,7174],[175,2175,3175,5175,6175,7175],[176,2176,3176,5176,6176,7176],[177,2177,3177,5177,6177,7177],[178,2178,3178,5178,6178,7178],[179,2179,3179,5179,6179,7179],[180,2180,3180,5180,6180,7180],[181,2181,3181,5181,6181,7181],[182,2182,3182,5182,6182,7182],[183,2183,3183,5183,6183,7183],[184,2184,3184,5184,6184,7184],[185,2185,3185,5185,6185,7185],[186,2186,3186,5186,6186,7186],[187,2187,3187,5187,6187,7187],[188,2188,3188,5188,6188,7188],[189,2189,3189,5189,6189,7189],[190,2190,3190,5190,6190,7190],[191,2191,3191,5191,6191,7191],[192,2192,3192,5192,6192,7192],[193,2193,3193,5193,6193,7193],[194,2194,3194,5194,6194,7194],[195,2195,3195,5195,6195,7195],[196,2196,3196,5196,6196,7196],[197,2197,3197,5197,6197,7197],[198,2198,3198,5198,6198,7198],[199,2199,3199,5199,6199,7199],[200,2200,3200,5200,6200,7200],[201,2201,3201,5201,6201,7201],[202,2202,3202,5202,6202,7202],[203,2203,3203,5203,6203,7203],[204,2204,3204,5204,6204,7204],[205,2205,3205,5205,6205,7205],[206,2206,3206,5206,6206,7206],[207,2207,3207,5207,6207,7207],[208,2208,3208,5208,6208,7208],[209,2209,3209,5209,6209,7209],[210,2210,3210,5210,6210,7210],[211,2211,3211,5211,6211,7211],[212,2212,3212,5212,6212,7212],[213,2213,3213,5213,6213,7213],[214,2214,3214,5214,6214,7214],[215,2215,3215,5215,6215,7215],[216,2216,3216,5216,6216,7216],[217,2217,3217,5217,6217,7217],[218,2218,3218,5218,6218,7218],[219,2219,3219,5219,6219,7219],[220,2220,3220,5220,6220,7220],[221,2221,3221,5221,6221,7221],[222,2222,3222,5222,6222,7222],[223,2223,3223,5223,6223,7223],[224,2224,3224,5224,6224,7224],[225,2225,3225,5225,6225,7225],[226,2226,3226,5226,6226,7226],[227,2227,3227,5227,6227,7227],[228,2228,3228,5228,6228,7228],[229,2229,3229,5229,6229,7229],[230,2230,3230,5230,6230,7230],[231,2231,3231,5231,6231,7231],[232,2232,3232,5232,6232,7232],[233,2233,3233,5233,6233,7233],[234,2234,3234,5234,6234,7234],[235,2235,3235,5235,6235,7235],[236,2236,3236,5236,6236,7236],[237,2237,3237,5237,6237,7237],[238,2238,3238,5238,6238,7238],[239,2239,3239,5239,6239,7239],[240,2240,3240,5240,6240,7240],[241,2241,3241,5241,6241,7241],[242,2242,3242,5242,6242,7242],[243,2243,3243,5243,6243,7243],[244,2244,3244,5244,6244,7244],[245,2245,3245,5245,6245,7245],[246,2246,3246,5246,6246,7246],[247,2247,3247,5247,6247,7247],[248,2248,3248,5248,6248,7248],[249,2249,3249,5249,6249,7249],[250,2250,3250,5250,6250,7250],[251,2251,3251,5251,6251,7251],[252,2252,3252,5252,6252,7252],[253,2253,3253,5253,6253,7253],[254,2254,3254,5254,6254,7254],[255,2255,3255,5255,6255,7255],[256,2256,3256,5256,6256,7256],[257,2257,3257,5257,6257,7257],[258,2258,3258,5258,6258,7258],[259,2259,3259,5259,6259,7259],[260,2260,3260,5260,6260,7260],[261,2261,3261,5261,6261,7261],[262,2262,3262,5262,6262,7262],[263,2263,3263,5263,6263,7263],[264,2264,3264,5264,6264,7264],[265,2265,3265,5265,6265,7265],[266,2266,3266,5266,6266,7266],[267,2267,3267,5267,6267,7267],[268,2268,3268,5268,6268,7268],[269,2269,3269,5269,6269,7269],[270,2270,3270,5270,6270,7270],[271,2271,3271,5271,6271,7271],[272,2272,3272,5272,6272,7272],[273,2273,3273,5273,6273,7273],[274,2274,3274,5274,6274,7274],[275,2275,3275,5275,6275,7275],[276,2276,3276,5276,6276,7276],[277,2277,3277,5277,6277,7277],[278,2278,3278,5278,6278,7278],[279,2279,3279,5279,6279,7279],[280,2280,3280,5280,6280,7280],[281,2281,3281,5281,6281,7281],[282,2282,3282,5282,6282,7282],[283,2283,3283,5283,6283,7283],[284,2284,3284,5284,6284,7284],[285,2285,3285,5285,6285,7285],[286,2286,3286,5286,6286,7286],[287,2287,3287,5287,6287,7287],[288,2288,3288,5288,6288,7288],[289,2289,3289,5289,6289,7289],[290,2290,3290,5290,6290,7290],[291,2291,3291,5291,6291,7291],[292,2292,3292,5292,6292,7292],[293,2293,3293,5293,6293,7293],[294,2294,3294,5294,6294,7294],[295,2295,3295,5295,6295,7295],[296,2296,3296,5296,6296,7296],[297,2297,3297,5297,6297,7297],[298,2298,3298,5298,6298,7298],[299,2299,3299,5299,6299,7299],[300,2300,3300,5300,6300,7300],[301,2301,3301,5301,6301,7301],[302,2302,3302,5302,6302,7302],[303,2303,3303,5303,6303,7303],[304,2304,3304,5304,6304,7304],[305,2305,3305,5305,6305,7305],[306,2306,3306,5306,6306,7306],[307,2307,3307,5307,6307,7307],[308,2308,3308,5308,6308,7308],[309,2309,3309,5309,6309,7309],[310,2310,3310,5310,6310,7310],[311,2311,3311,5311,6311,7311],[312,2312,3312,5312,6312,7312],[313,2313,3313,5313,6313,7313],[314,2314,3314,5314,6314,7314],[315,2315,3315,5315,6315,7315],[316,2316,3316,5316,6316,7316],[317,2317,3317,5317,6317,7317],[318,2318,3318,5318,6318,7318],[319,2319,3319,5319,6319,7319],[320,2320,3320,5320,6320,7320],[321,2321,3321,5321,6321,7321],[322,2322,3322,5322,6322,7322],[323,2323,3323,5323,6323,7323],[324,2324,3324,5324,6324,7324],[325,2325,3325,5325,6325,7325],[326,2326,3326,5326,6326,7326],[327,2327,3327,5327,6327,7327],[328,2328,3328,5328,6328,7328],[329,2329,3329,5329,6329,7329],[330,2330,3330,5330,6330,7330],[331,2331,3331,5331,6331,7331],[332,2332,3332,5332,6332,7332],[333,2333,3333,5333,6333,7333],[334,2334,3334,5334,6334,7334],[335,2335,3335,5335,6335,7335],[336,2336,3336,5336,6336,7336],[337,2337,3337,5337,6337,7337],[338,2338,3338,5338,6338,7338],[339,2339,3339,5339,6339,7339],[340,2340,3340,5340,6340,7340],[341,2341,3341,5341,6341,7341],[342,2342,3342,5342,6342,7342],[343,2343,3343,5343,6343,7343],[344,2344,3344,5344,6344,7344],[345,2345,3345,5345,6345,7345],[346,2346,3346,5346,6346,7346],[347,2347,3347,5347,6347,7347],[348,2348,3348,5348,6348,7348],[349,2349,3349,5349,6349,7349],[350,2350,3350,5350,6350,7350],[351,2351,3351,5351,6351,7351],[352,2352,3352,5352,6352,7352],[353,2353,3353,5353,6353,7353],[354,2354,3354,5354,6354,7354],[355,2355,3355,5355,6355,7355],[356,2356,3356,5356,6356,7356],[357,2357,3357,5357,6357,7357],[358,2358,3358,5358,6358,7358],[359,2359,3359,5359,6359,7359],[360,2360,3360,5360,6360,7360],[361,2361,3361,5361,6361,7361],[362,2362,3362,5362,6362,7362],[363,2363,3363,5363,6363,7363],[364,2364,3364,5364,6364,7364],[365,2365,3365,5365,6365,7365],[366,2366,3366,5366,6366,7366],[367,2367,3367,5367,6367,7367],[368,2368,3368,5368,6368,7368],[369,2369,3369,5369,6369,7369],[370,2370,3370,5370,6370,7370],[371,2371,3371,5371,6371,7371],[372,2372,3372,5372,6372,7372],[373,2373,3373,5373,6373,7373],[374,2374,3374,5374,6374,7374],[375,2375,3375,5375,6375,7375],[376,2376,3376,5376,6376,7376],[377,2377,3377,5377,6377,7377],[378,2378,3378,5378,6378,7378],[379,2379,3379,5379,6379,7379],[380,2380,3380,5380,6380,7380],[381,2381,3381,5381,6381,7381],[382,2382,3382,5382,6382,7382],[383,2383,3383,5383,6383,7383],[384,2384,3384,5384,6384,7384],[385,2385,3385,5385,6385,7385],[386,2386,3386,5386,6386,7386],[387,2387,3387,5387,6387,7387],[388,2388,3388,5388,6388,7388],[389,2389,3389,5389,6389,7389],[390,2390,3390,5390,6390,7390],[391,2391,3391,5391,6391,7391],[392,2392,3392,5392,6392,7392],[393,2393,3393,5393,6393,7393],[394,2394,3394,5394,6394,7394],[395,2395,3395,5395,6395,7395],[396,2396,3396,5396,6396,7396],[397,2397,3397,5397,6397,7397],[398,2398,3398,5398,6398,7398],[399,2399,3399,5399,6399,7399],[400,2400,3400,5400,6400,7400],[401,2401,3401,5401,6401,7401],[402,2402,3402,5402,6402,7402],[403,2403,3403,5403,6403,7403],[404,2404,3404,5404,6404,7404],[405,2405,3405,5405,6405,7405],[406,2406,3406,5406,6406,7406],[407,2407,3407,5407,6407,7407],[408,2408,3408,5408,6408,7408],[409,2409,3409,5409,6409,7409],[410,2410,3410,5410,6410,7410],[411,2411,3411,5411,6411,7411],[412,2412,3412,5412,6412,7412],[413,2413,3413,5413,6413,7413],[414,2414,3414,5414,6414,7414],[415,2415,3415,5415,6415,7415],[416,2416,3416,5416,6416,7416],[417,2417,3417,5417,6417,7417],[418,2418,3418,5418,6418,7418],[419,2419,3419,5419,6419,7419],[420,2420,3420,5420,6420,7420],[421,2421,3421,5421,6421,7421],[422,2422,3422,5422,6422,7422],[423,2423,3423,5423,6423,7423],[424,2424,3424,5424,6424,7424],[425,2425,3425,5425,6425,7425],[426,2426,3426,5426,6426,7426],[427,2427,3427,5427,6427,7427],[428,2428,3428,5428,6428,7428],[429,2429,3429,5429,6429,7429],[430,2430,3430,5430,6430,7430],[431,2431,3431,5431,6431,7431],[432,2432,3432,5432,6432,7432],[433,2433,3433,5433,6433,7433],[434,2434,3434,5434,6434,7434],[435,2435,3435,5435,6435,7435],[436,2436,3436,5436,6436,7436],[437,2437,3437,5437,6437,7437],[438,2438,3438,5438,6438,7438],[439,2439,3439,5439,6439,7439],[440,2440,3440,5440,6440,7440],[441,2441,3441,5441,6441,7441],[442,2442,3442,5442,6442,7442],[443,2443,3443,5443,6443,7443],[444,2444,3444,5444,6444,7444],[445,2445,3445,5445,6445,7445],[446,2446,3446,5446,6446,7446],[447,2447,3447,5447,6447,7447],[448,2448,3448,5448,6448,7448],[449,2449,3449,5449,6449,7449],[450,2450,3450,5450,6450,7450],[451,2451,3451,5451,6451,7451],[452,2452,3452,5452,6452,7452],[453,2453,3453,5453,6453,7453],[454,2454,3454,5454,6454,7454],[455,2455,3455,5455,6455,7455],[456,2456,3456,5456,6456,7456],[457,2457,3457,5457,6457,7457],[458,2458,3458,5458,6458,7458],[459,2459,3459,5459,6459,7459],[460,2460,3460,5460,6460,7460],[461,2461,3461,5461,6461,7461],[462,2462,3462,5462,6462,7462],[463,2463,3463,5463,6463,7463],[464,2464,3464,5464,6464,7464],[465,2465,3465,5465,6465,7465],[466,2466,3466,5466,6466,7466],[467,2467,3467,5467,6467,7467],[468,2468,3468,5468,6468,7468],[469,2469,3469,5469,6469,7469],[470,2470,3470,5470,6470,7470],[471,2471,3471,5471,6471,7471],[472,2472,3472,5472,6472,7472],[473,2473,3473,5473,6473,7473],[474,2474,3474,5474,6474,7474],[475,2475,3475,5475,6475,7475],[476,2476,3476,5476,6476,7476],[477,2477,3477,5477,6477,7477],[478,2478,3478,5478,6478,7478],[479,2479,3479,5479,6479,7479],[480,2480,3480,5480,6480,7480],[481,2481,3481,5481,6481,7481],[482,2482,3482,5482,6482,7482],[483,2483,3483,5483,6483,7483],[484,2484,3484,5484,6484,7484],[485,2485,3485,5485,6485,7485],[486,2486,3486,5486,6486,7486],[487,2487,3487,5487,6487,7487],[488,2488,3488,5488,6488,7488],[489,2489,3489,5489,6489,7489],[490,2490,3490,5490,6490,7490],[491,2491,3491,5491,6491,7491],[492,2492,3492,5492,6492,7492],[493,2493,3493,5493,6493,7493],[494,2494,3494,5494,6494,7494],[495,2495,3495,5495,6495,7495],[496,2496,3496,5496,6496,7496],[497,2497,3497,5497,6497,7497],[498,2498,3498,5498,6498,7498],[499,2499,3499,5499,6499,7499],[500,2500,3500,5500,6500,7500],[501,2501,3501,5501,6501,7501],[502,2502,3502,5502,6502,7502],[503,2503,3503,5503,6503,7503],[504,2504,3504,5504,6504,7504],[505,2505,3505,5505,6505,7505],[506,2506,3506,5506,6506,7506],[507,2507,3507,5507,6507,7507],[508,2508,3508,5508,6508,7508],[509,2509,3509,5509,6509,7509],[510,2510,3510,5510,6510,7510],[511,2511,3511,5511,6511,7511],[512,2512,3512,5512,6512,7512],[513,2513,3513,5513,6513,7513],[514,2514,3514,5514,6514,7514],[515,2515,3515,5515,6515,7515],[516,2516,3516,5516,6516,7516],[517,2517,3517,5517,6517,7517],[518,2518,3518,5518,6518,7518],[519,2519,3519,5519,6519,7519],[520,2520,3520,5520,6520,7520],[521,2521,3521,5521,6521,7521],[522,2522,3522,5522,6522,7522],[523,2523,3523,5523,6523,7523],[524,2524,3524,5524,6524,7524],[525,2525,3525,5525,6525,7525],[526,2526,3526,5526,6526,7526],[527,2527,3527,5527,6527,7527],[528,2528,3528,5528,6528,7528],[529,2529,3529,5529,6529,7529],[530,2530,3530,5530,6530,7530],[531,2531,3531,5531,6531,7531],[532,2532,3532,5532,6532,7532],[533,2533,3533,5533,6533,7533],[534,2534,3534,5534,6534,7534],[535,2535,3535,5535,6535,7535],[536,2536,3536,5536,6536,7536],[537,2537,3537,5537,6537,7537],[538,2538,3538,5538,6538,7538],[539,2539,3539,5539,6539,7539],[540,2540,3540,5540,6540,7540],[541,2541,3541,5541,6541,7541],[542,2542,3542,5542,6542,7542],[543,2543,3543,5543,6543,7543],[544,2544,3544,5544,6544,7544],[545,2545,3545,5545,6545,7545],[546,2546,3546,5546,6546,7546],[547,2547,3547,5547,6547,7547],[548,2548,3548,5548,6548,7548],[549,2549,3549,5549,6549,7549],[550,2550,3550,5550,6550,7550],[551,2551,3551,5551,6551,7551],[552,2552,3552,5552,6552,7552],[553,2553,3553,5553,6553,7553],[554,2554,3554,5554,6554,7554],[555,2555,3555,5555,6555,7555],[556,2556,3556,5556,6556,7556],[557,2557,3557,5557,6557,7557],[558,2558,3558,5558,6558,7558],[559,2559,3559,5559,6559,7559],[560,2560,3560,5560,6560,7560],[561,2561,3561,5561,6561,7561],[562,2562,3562,5562,6562,7562],[563,2563,3563,5563,6563,7563],[564,2564,3564,5564,6564,7564],[565,2565,3565,5565,6565,7565],[566,2566,3566,5566,6566,7566],[567,2567,3567,5567,6567,7567],[568,2568,3568,5568,6568,7568],[569,2569,3569,5569,6569,7569],[570,2570,3570,5570,6570,7570],[571,2571,3571,5571,6571,7571],[572,2572,3572,5572,6572,7572],[573,2573,3573,5573,6573,7573],[574,2574,3574,5574,6574,7574],[575,2575,3575,5575,6575,7575],[576,2576,3576,5576,6576,7576],[577,2577,3577,5577,6577,7577],[578,2578,3578,5578,6578,7578],[579,2579,3579,5579,6579,7579],[580,2580,3580,5580,6580,7580],[581,2581,3581,5581,6581,7581],[582,2582,3582,5582,6582,7582],[583,2583,3583,5583,6583,7583],[584,2584,3584,5584,6584,7584],[585,2585,3585,5585,6585,7585],[586,2586,3586,5586,6586,7586],[587,2587,3587,5587,6587,7587],[588,2588,3588,5588,6588,7588],[589,2589,3589,5589,6589,7589],[590,2590,3590,5590,6590,7590],[591,2591,3591,5591,6591,7591],[592,2592,3592,5592,6592,7592],[593,2593,3593,5593,6593,7593],[594,2594,3594,5594,6594,7594],[595,2595,3595,5595,6595,7595],[596,2596,3596,5596,6596,7596],[597,2597,3597,5597,6597,7597],[598,2598,3598,5598,6598,7598],[599,2599,3599,5599,6599,7599],[600,2600,3600,5600,6600,7600],[601,2601,3601,5601,6601,7601],[602,2602,3602,5602,6602,7602],[603,2603,3603,5603,6603,7603],[604,2604,3604,5604,6604,7604],[605,2605,3605,5605,6605,7605],[606,2606,3606,5606,6606,7606],[607,2607,3607,5607,6607,7607],[608,2608,3608,5608,6608,7608],[609,2609,3609,5609,6609,7609],[610,2610,3610,5610,6610,7610],[611,2611,3611,5611,6611,7611],[612,2612,3612,5612,6612,7612],[613,2613,3613,5613,6613,7613],[614,2614,3614,5614,6614,7614],[615,2615,3615,5615,6615,7615],[616,2616,3616,5616,6616,7616],[617,2617,3617,5617,6617,7617],[618,2618,3618,5618,6618,7618],[619,2619,3619,5619,6619,7619],[620,2620,3620,5620,6620,7620],[621,2621,3621,5621,6621,7621],[622,2622,3622,5622,6622,7622],[623,2623,3623,5623,6623,7623],[624,2624,3624,5624,6624,7624],[625,2625,3625,5625,6625,7625],[626,2626,3626,5626,6626,7626],[627,2627,3627,5627,6627,7627],[628,2628,3628,5628,6628,7628],[629,2629,3629,5629,6629,7629],[630,2630,3630,5630,6630,7630],[631,2631,3631,5631,6631,7631],[632,2632,3632,5632,6632,7632],[633,2633,3633,5633,6633,7633],[634,2634,3634,5634,6634,7634],[635,2635,3635,5635,6635,7635],[636,2636,3636,5636,6636,7636],[637,2637,3637,5637,6637,7637],[638,2638,3638,5638,6638,7638],[639,2639,3639,5639,6639,7639],[640,2640,3640,5640,6640,7640],[641,2641,3641,5641,6641,7641],[642,2642,3642,5642,6642,7642],[643,2643,3643,5643,6643,7643],[644,2644,3644,5644,6644,7644],[645,2645,3645,5645,6645,7645],[646,2646,3646,5646,6646,7646],[647,2647,3647,5647,6647,7647],[648,2648,3648,5648,6648,7648],[649,2649,3649,5649,6649,7649],[650,2650,3650,5650,6650,7650],[651,2651,3651,5651,6651,7651],[652,2652,3652,5652,6652,7652],[653,2653,3653,5653,6653,7653],[654,2654,3654,5654,6654,7654],[655,2655,3655,5655,6655,7655],[656,2656,3656,5656,6656,7656],[657,2657,3657,5657,6657,7657],[658,2658,3658,5658,6658,7658],[659,2659,3659,5659,6659,7659],[660,2660,3660,5660,6660,7660],[661,2661,3661,5661,6661,7661],[662,2662,3662,5662,6662,7662],[663,2663,3663,5663,6663,7663],[664,2664,3664,5664,6664,7664],[665,2665,3665,5665,6665,7665],[666,2666,3666,5666,6666,7666],[667,2667,3667,5667,6667,7667],[668,2668,3668,5668,6668,7668],[669,2669,3669,5669,6669,7669],[670,2670,3670,5670,6670,7670],[671,2671,3671,5671,6671,7671],[672,2672,3672,5672,6672,7672],[673,2673,3673,5673,6673,7673],[674,2674,3674,5674,6674,7674],[675,2675,3675,5675,6675,7675],[676,2676,3676,5676,6676,7676],[677,2677,3677,5677,6677,7677],[678,2678,3678,5678,6678,7678],[679,2679,3679,5679,6679,7679],[680,2680,3680,5680,6680,7680],[681,2681,3681,5681,6681,7681],[682,2682,3682,5682,6682,7682],[683,2683,3683,5683,6683,7683],[684,2684,3684,5684,6684,7684],[685,2685,3685,5685,6685,7685],[686,2686,3686,5686,6686,7686],[687,2687,3687,5687,6687,7687],[688,2688,3688,5688,6688,7688],[689,2689,3689,5689,6689,7689],[690,2690,3690,5690,6690,7690],[691,2691,3691,5691,6691,7691],[692,2692,3692,5692,6692,7692],[693,2693,3693,5693,6693,7693],[694,2694,3694,5694,6694,7694],[695,2695,3695,5695,6695,7695],[696,2696,3696,5696,6696,7696],[697,2697,3697,5697,6697,7697],[698,2698,3698,5698,6698,7698],[699,2699,3699,5699,6699,7699],[700,2700,3700,5700,6700,7700],[701,2701,3701,5701,6701,7701],[702,2702,3702,5702,6702,7702],[703,2703,3703,5703,6703,7703],[704,2704,3704,5704,6704,7704],[705,2705,3705,5705,6705,7705],[706,2706,3706,5706,6706,7706],[707,2707,3707,5707,6707,7707],[708,2708,3708,5708,6708,7708],[709,2709,3709,5709,6709,7709],[710,2710,3710,5710,6710,7710],[711,2711,3711,5711,6711,7711],[712,2712,3712,5712,6712,7712],[713,2713,3713,5713,6713,7713],[714,2714,3714,5714,6714,7714],[715,2715,3715,5715,6715,7715],[716,2716,3716,5716,6716,7716],[717,2717,3717,5717,6717,7717],[718,2718,3718,5718,6718,7718],[719,2719,3719,5719,6719,7719],[720,2720,3720,5720,6720,7720],[721,2721,3721,5721,6721,7721],[722,2722,3722,5722,6722,7722],[723,2723,3723,5723,6723,7723],[724,2724,3724,5724,6724,7724],[725,2725,3725,5725,6725,7725],[726,2726,3726,5726,6726,7726],[727,2727,3727,5727,6727,7727],[728,2728,3728,5728,6728,7728],[729,2729,3729,5729,6729,7729],[730,2730,3730,5730,6730,7730],[731,2731,3731,5731,6731,7731],[732,2732,3732,5732,6732,7732],[733,2733,3733,5733,6733,7733],[734,2734,3734,5734,6734,7734],[735,2735,3735,5735,6735,7735],[736,2736,3736,5736,6736,7736],[737,2737,3737,5737,6737,7737],[738,2738,3738,5738,6738,7738],[739,2739,3739,5739,6739,7739],[740,2740,3740,5740,6740,7740],[741,2741,3741,5741,6741,7741],[742,2742,3742,5742,6742,7742],[743,2743,3743,5743,6743,7743],[744,2744,3744,5744,6744,7744],[745,2745,3745,5745,6745,7745],[746,2746,3746,5746,6746,7746],[747,2747,3747,5747,6747,7747],[748,2748,3748,5748,6748,7748],[749,2749,3749,5749,6749,7749],[750,2750,3750,5750,6750,7750],[751,2751,3751,5751,6751,7751],[752,2752,3752,5752,6752,7752],[753,2753,3753,5753,6753,7753],[754,2754,3754,5754,6754,7754],[755,2755,3755,5755,6755,7755],[756,2756,3756,5756,6756,7756],[757,2757,3757,5757,6757,7757],[758,2758,3758,5758,6758,7758],[759,2759,3759,5759,6759,7759],[760,2760,3760,5760,6760,7760],[761,2761,3761,5761,6761,7761],[762,2762,3762,5762,6762,7762],[763,2763,3763,5763,6763,7763],[764,2764,3764,5764,6764,7764],[765,2765,3765,5765,6765,7765],[766,2766,3766,5766,6766,7766],[767,2767,3767,5767,6767,7767],[768,2768,3768,5768,6768,7768],[769,2769,3769,5769,6769,7769],[770,2770,3770,5770,6770,7770],[771,2771,3771,5771,6771,7771],[772,2772,3772,5772,6772,7772],[773,2773,3773,5773,6773,7773],[774,2774,3774,5774,6774,7774],[775,2775,3775,5775,6775,7775],[776,2776,3776,5776,6776,7776],[777,2777,3777,5777,6777,7777],[778,2778,3778,5778,6778,7778],[779,2779,3779,5779,6779,7779],[780,2780,3780,5780,6780,7780],[781,2781,3781,5781,6781,7781],[782,2782,3782,5782,6782,7782],[783,2783,3783,5783,6783,7783],[784,2784,3784,5784,6784,7784],[785,2785,3785,5785,6785,7785],[786,2786,3786,5786,6786,7786],[787,2787,3787,5787,6787,7787],[788,2788,3788,5788,6788,7788],[789,2789,3789,5789,6789,7789],[790,2790,3790,5790,6790,7790],[791,2791,3791,5791,6791,7791],[792,2792,3792,5792,6792,7792],[793,2793,3793,5793,6793,7793],[794,2794,3794,5794,6794,7794],[795,2795,3795,5795,6795,7795],[796,2796,3796,5796,6796,7796],[797,2797,3797,5797,6797,7797],[798,2798,3798,5798,6798,7798],[799,2799,3799,5799,6799,7799],[800,2800,3800,5800,6800,7800],[801,2801,3801,5801,6801,7801],[802,2802,3802,5802,6802,7802],[803,2803,3803,5803,6803,7803],[804,2804,3804,5804,6804,7804],[805,2805,3805,5805,6805,7805],[806,2806,3806,5806,6806,7806],[807,2807,3807,5807,6807,7807],[808,2808,3808,5808,6808,7808],[809,2809,3809,5809,6809,7809],[810,2810,3810,5810,6810,7810],[811,2811,3811,5811,6811,7811],[812,2812,3812,5812,6812,7812],[813,2813,3813,5813,6813,7813],[814,2814,3814,5814,6814,7814],[815,2815,3815,5815,6815,7815],[816,2816,3816,5816,6816,7816],[817,2817,3817,5817,6817,7817],[818,2818,3818,5818,6818,7818],[819,2819,3819,5819,6819,7819],[820,2820,3820,5820,6820,7820],[821,2821,3821,5821,6821,7821],[822,2822,3822,5822,6822,7822],[823,2823,3823,5823,6823,7823],[824,2824,3824,5824,6824,7824],[825,2825,3825,5825,6825,7825],[826,2826,3826,5826,6826,7826],[827,2827,3827,5827,6827,7827],[828,2828,3828,5828,6828,7828],[829,2829,3829,5829,6829,7829],[830,2830,3830,5830,6830,7830],[831,2831,3831,5831,6831,7831],[832,2832,3832,5832,6832,7832],[833,2833,3833,5833,6833,7833],[834,2834,3834,5834,6834,7834],[835,2835,3835,5835,6835,7835],[836,2836,3836,5836,6836,7836],[837,2837,3837,5837,6837,7837],[838,2838,3838,5838,6838,7838],[839,2839,3839,5839,6839,7839],[840,2840,3840,5840,6840,7840],[841,2841,3841,5841,6841,7841],[842,2842,3842,5842,6842,7842],[843,2843,3843,5843,6843,7843],[844,2844,3844,5844,6844,7844],[845,2845,3845,5845,6845,7845],[846,2846,3846,5846,6846,7846],[847,2847,3847,5847,6847,7847],[848,2848,3848,5848,6848,7848],[849,2849,3849,5849,6849,7849],[850,2850,3850,5850,6850,7850],[851,2851,3851,5851,6851,7851],[852,2852,3852,5852,6852,7852],[853,2853,3853,5853,6853,7853],[854,2854,3854,5854,6854,7854],[855,2855,3855,5855,6855,7855],[856,2856,3856,5856,6856,7856],[857,2857,3857,5857,6857,7857],[858,2858,3858,5858,6858,7858],[859,2859,3859,5859,6859,7859],[860,2860,3860,5860,6860,7860],[861,2861,3861,5861,6861,7861],[862,2862,3862,5862,6862,7862],[863,2863,3863,5863,6863,7863],[864,2864,3864,5864,6864,7864],[865,2865,3865,5865,6865,7865],[866,2866,3866,5866,6866,7866],[867,2867,3867,5867,6867,7867],[868,2868,3868,5868,6868,7868],[869,2869,3869,5869,6869,7869],[870,2870,3870,5870,6870,7870],[871,2871,3871,5871,6871,7871],[872,2872,3872,5872,6872,7872],[873,2873,3873,5873,6873,7873],[874,2874,3874,5874,6874,7874],[875,2875,3875,5875,6875,7875],[876,2876,3876,5876,6876,7876],[877,2877,3877,5877,6877,7877],[878,2878,3878,5878,6878,7878],[879,2879,3879,5879,6879,7879],[880,2880,3880,5880,6880,7880],[881,2881,3881,5881,6881,7881],[882,2882,3882,5882,6882,7882],[883,2883,3883,5883,6883,7883],[884,2884,3884,5884,6884,7884],[885,2885,3885,5885,6885,7885],[886,2886,3886,5886,6886,7886],[887,2887,3887,5887,6887,7887],[888,2888,3888,5888,6888,7888],[889,2889,3889,5889,6889,7889],[890,2890,3890,5890,6890,7890],[891,2891,3891,5891,6891,7891],[892,2892,3892,5892,6892,7892],[893,2893,3893,5893,6893,7893],[894,2894,3894,5894,6894,7894],[895,2895,3895,5895,6895,7895],[896,2896,3896,5896,6896,7896],[897,2897,3897,5897,6897,7897],[898,2898,3898,5898,6898,7898],[899,2899,3899,5899,6899,7899],[900,2900,3900,5900,6900,7900],[901,2901,3901,5901,6901,7901],[902,2902,3902,5902,6902,7902],[903,2903,3903,5903,6903,7903],[904,2904,3904,5904,6904,7904],[905,2905,3905,5905,6905,7905],[906,2906,3906,5906,6906,7906],[907,2907,3907,5907,6907,7907],[908,2908,3908,5908,6908,7908],[909,2909,3909,5909,6909,7909],[910,2910,3910,5910,6910,7910],[911,2911,3911,5911,6911,7911],[912,2912,3912,5912,6912,7912],[913,2913,3913,5913,6913,7913],[914,2914,3914,5914,6914,7914],[915,2915,3915,5915,6915,7915],[916,2916,3916,5916,6916,7916],[917,2917,3917,5917,6917,7917],[918,2918,3918,5918,6918,7918],[919,2919,3919,5919,6919,7919],[920,2920,3920,5920,6920,7920],[921,2921,3921,5921,6921,7921],[922,2922,3922,5922,6922,7922],[923,2923,3923,5923,6923,7923],[924,2924,3924,5924,6924,7924],[925,2925,3925,5925,6925,7925],[926,2926,3926,5926,6926,7926],[927,2927,3927,5927,6927,7927],[928,2928,3928,5928,6928,7928],[929,2929,3929,5929,6929,7929],[930,2930,3930,5930,6930,7930],[931,2931,3931,5931,6931,7931],[932,2932,3932,5932,6932,7932],[933,2933,3933,5933,6933,7933],[934,2934,3934,5934,6934,7934],[935,2935,3935,5935,6935,7935],[936,2936,3936,5936,6936,7936],[937,2937,3937,5937,6937,7937],[938,2938,3938,5938,6938,7938],[939,2939,3939,5939,6939,7939],[940,2940,3940,5940,6940,7940],[941,2941,3941,5941,6941,7941],[942,2942,3942,5942,6942,7942],[943,2943,3943,5943,6943,7943],[944,2944,3944,5944,6944,7944],[945,2945,3945,5945,6945,7945],[946,2946,3946,5946,6946,7946],[947,2947,3947,5947,6947,7947],[948,2948,3948,5948,6948,7948],[949,2949,3949,5949,6949,7949],[950,2950,3950,5950,6950,7950],[951,2951,3951,5951,6951,7951],[952,2952,3952,5952,6952,7952],[953,2953,3953,5953,6953,7953],[954,2954,3954,5954,6954,7954],[955,2955,3955,5955,6955,7955],[956,2956,3956,5956,6956,7956],[957,2957,3957,5957,6957,7957],[958,2958,3958,5958,6958,7958],[959,2959,3959,5959,6959,7959],[960,2960,3960,5960,6960,7960],[961,2961,3961,5961,6961,7961],[962,2962,3962,5962,6962,7962],[963,2963,3963,5963,6963,7963],[964,2964,3964,5964,6964,7964],[965,2965,3965,5965,6965,7965],[966,2966,3966,5966,6966,7966],[967,2967,3967,5967,6967,7967],[968,2968,3968,5968,6968,7968],[969,2969,3969,5969,6969,7969],[970,2970,3970,5970,6970,7970],[971,2971,3971,5971,6971,7971],[972,2972,3972,5972,6972,7972],[973,2973,3973,5973,6973,7973],[974,2974,3974,5974,6974,7974],[975,2975,3975,5975,6975,7975],[976,2976,3976,5976,6976,7976],[977,2977,3977,5977,6977,7977],[978,2978,3978,5978,6978,7978],[979,2979,3979,5979,6979,7979],[980,2980,3980,5980,6980,7980],[981,2981,3981,5981,6981,7981],[982,2982,3982,5982,6982,7982],[983,2983,3983,5983,6983,7983],[984,2984,3984,5984,6984,7984],[985,2985,3985,5985,6985,7985],[986,2986,3986,5986,6986,7986],[987,2987,3987,5987,6987,7987],[988,2988,3988,5988,6988,7988],[989,2989,3989,5989,6989,7989],[990,2990,3990,5990,6990,7990],[991,2991,3991,5991,6991,7991],[992,2992,3992,5992,6992,7992],[993,2993,3993,5993,6993,7993],[994,2994,3994,5994,6994,7994],[995,2995,3995,5995,6995,7995],[996,2996,3996,5996,6996,7996],[997,2997,3997,5997,6997,7997],[998,2998,3998,5998,6998,7998],[999,2999,3999,5999,6999,7999],[0,1000,6500,8000,9000,10000],[1,1001,6501,8001,9001,10001],[2,1002,6502,8002,9002,10002],[3,1003,6503,8003,9003,10003],[4,1004,6504,8004,9004,10004],[5,1005,6505,8005,9005,10005],[6,1006,6506,8006,9006,10006],[7,1007,6507,8007,9007,10007],[8,1008,6508,8008,9008,10008],[9,1009,6509,8009,9009,10009],[10,1010,6510,8010,9010,10010],[11,1011,6511,8011,9011,10011],[12,1012,6512,8012,9012,10012],[13,1013,6513,8013,9013,10013],[14,1014,6514,8014,9014,10014],[15,1015,6515,8015,9015,10015],[16,1016,6516,8016,9016,10016],[17,1017,6517,8017,9017,10017],[18,1018,6518,8018,9018,10018],[19,1019,6519,8019,9019,10019],[20,1020,6520,8020,9020,10020],[21,1021,6521,8021,9021,10021],[22,1022,6522,8022,9022,10022],[23,1023,6523,8023,9023,10023],[24,1024,6524,8024,9024,10024],[25,1025,6525,8025,9025,10025],[26,1026,6526,8026,9026,10026],[27,1027,6527,8027,9027,10027],[28,1028,6528,8028,9028,10028],[29,1029,6529,8029,9029,10029],[30,1030,6530,8030,9030,10030],[31,1031,6531,8031,9031,10031],[32,1032,6532,8032,9032,10032],[33,1033,6533,8033,9033,10033],[34,1034,6534,8034,9034,10034],[35,1035,6535,8035,9035,10035],[36,1036,6536,8036,9036,10036],[37,1037,6537,8037,9037,10037],[38,1038,6538,8038,9038,10038],[39,1039,6539,8039,9039,10039],[40,1040,6540,8040,9040,10040],[41,1041,6541,8041,9041,10041],[42,1042,6542,8042,9042,10042],[43,1043,6543,8043,9043,10043],[44,1044,6544,8044,9044,10044],[45,1045,6545,8045,9045,10045],[46,1046,6546,8046,9046,10046],[47,1047,6547,8047,9047,10047],[48,1048,6548,8048,9048,10048],[49,1049,6549,8049,9049,10049],[50,1050,6550,8050,9050,10050],[51,1051,6551,8051,9051,10051],[52,1052,6552,8052,9052,10052],[53,1053,6553,8053,9053,10053],[54,1054,6554,8054,9054,10054],[55,1055,6555,8055,9055,10055],[56,1056,6556,8056,9056,10056],[57,1057,6557,8057,9057,10057],[58,1058,6558,8058,9058,10058],[59,1059,6559,8059,9059,10059],[60,1060,6560,8060,9060,10060],[61,1061,6561,8061,9061,10061],[62,1062,6562,8062,9062,10062],[63,1063,6563,8063,9063,10063],[64,1064,6564,8064,9064,10064],[65,1065,6565,8065,9065,10065],[66,1066,6566,8066,9066,10066],[67,1067,6567,8067,9067,10067],[68,1068,6568,8068,9068,10068],[69,1069,6569,8069,9069,10069],[70,1070,6570,8070,9070,10070],[71,1071,6571,8071,9071,10071],[72,1072,6572,8072,9072,10072],[73,1073,6573,8073,9073,10073],[74,1074,6574,8074,9074,10074],[75,1075,6575,8075,9075,10075],[76,1076,6576,8076,9076,10076],[77,1077,6577,8077,9077,10077],[78,1078,6578,8078,9078,10078],[79,1079,6579,8079,9079,10079],[80,1080,6580,8080,9080,10080],[81,1081,6581,8081,9081,10081],[82,1082,6582,8082,9082,10082],[83,1083,6583,8083,9083,10083],[84,1084,6584,8084,9084,10084],[85,1085,6585,8085,9085,10085],[86,1086,6586,8086,9086,10086],[87,1087,6587,8087,9087,10087],[88,1088,6588,8088,9088,10088],[89,1089,6589,8089,9089,10089],[90,1090,6590,8090,9090,10090],[91,1091,6591,8091,9091,10091],[92,1092,6592,8092,9092,10092],[93,1093,6593,8093,9093,10093],[94,1094,6594,8094,9094,10094],[95,1095,6595,8095,9095,10095],[96,1096,6596,8096,9096,10096],[97,1097,6597,8097,9097,10097],[98,1098,6598,8098,9098,10098],[99,1099,6599,8099,9099,10099],[100,1100,6600,8100,9100,10100],[101,1101,6601,8101,9101,10101],[102,1102,6602,8102,9102,10102],[103,1103,6603,8103,9103,10103],[104,1104,6604,8104,9104,10104],[105,1105,6605,8105,9105,10105],[106,1106,6606,8106,9106,10106],[107,1107,6607,8107,9107,10107],[108,1108,6608,8108,9108,10108],[109,1109,6609,8109,9109,10109],[110,1110,6610,8110,9110,10110],[111,1111,6611,8111,9111,10111],[112,1112,6612,8112,9112,10112],[113,1113,6613,8113,9113,10113],[114,1114,6614,8114,9114,10114],[115,1115,6615,8115,9115,10115],[116,1116,6616,8116,9116,10116],[117,1117,6617,8117,9117,10117],[118,1118,6618,8118,9118,10118],[119,1119,6619,8119,9119,10119],[120,1120,6620,8120,9120,10120],[121,1121,6621,8121,9121,10121],[122,1122,6622,8122,9122,10122],[123,1123,6623,8123,9123,10123],[124,1124,6624,8124,9124,10124],[125,1125,6625,8125,9125,10125],[126,1126,6626,8126,9126,10126],[127,1127,6627,8127,9127,10127],[128,1128,6628,8128,9128,10128],[129,1129,6629,8129,9129,10129],[130,1130,6630,8130,9130,10130],[131,1131,6631,8131,9131,10131],[132,1132,6632,8132,9132,10132],[133,1133,6633,8133,9133,10133],[134,1134,6634,8134,9134,10134],[135,1135,6635,8135,9135,10135],[136,1136,6636,8136,9136,10136],[137,1137,6637,8137,9137,10137],[138,1138,6638,8138,9138,10138],[139,1139,6639,8139,9139,10139],[140,1140,6640,8140,9140,10140],[141,1141,6641,8141,9141,10141],[142,1142,6642,8142,9142,10142],[143,1143,6643,8143,9143,10143],[144,1144,6644,8144,9144,10144],[145,1145,6645,8145,9145,10145],[146,1146,6646,8146,9146,10146],[147,1147,6647,8147,9147,10147],[148,1148,6648,8148,9148,10148],[149,1149,6649,8149,9149,10149],[150,1150,6650,8150,9150,10150],[151,1151,6651,8151,9151,10151],[152,1152,6652,8152,9152,10152],[153,1153,6653,8153,9153,10153],[154,1154,6654,8154,9154,10154],[155,1155,6655,8155,9155,10155],[156,1156,6656,8156,9156,10156],[157,1157,6657,8157,9157,10157],[158,1158,6658,8158,9158,10158],[159,1159,6659,8159,9159,10159],[160,1160,6660,8160,9160,10160],[161,1161,6661,8161,9161,10161],[162,1162,6662,8162,9162,10162],[163,1163,6663,8163,9163,10163],[164,1164,6664,8164,9164,10164],[165,1165,6665,8165,9165,10165],[166,1166,6666,8166,9166,10166],[167,1167,6667,8167,9167,10167],[168,1168,6668,8168,9168,10168],[169,1169,6669,8169,9169,10169],[170,1170,6670,8170,9170,10170],[171,1171,6671,8171,9171,10171],[172,1172,6672,8172,9172,10172],[173,1173,6673,8173,9173,10173],[174,1174,6674,8174,9174,10174],[175,1175,6675,8175,9175,10175],[176,1176,6676,8176,9176,10176],[177,1177,6677,8177,9177,10177],[178,1178,6678,8178,9178,10178],[179,1179,6679,8179,9179,10179],[180,1180,6680,8180,9180,10180],[181,1181,6681,8181,9181,10181],[182,1182,6682,8182,9182,10182],[183,1183,6683,8183,9183,10183],[184,1184,6684,8184,9184,10184],[185,1185,6685,8185,9185,10185],[186,1186,6686,8186,9186,10186],[187,1187,6687,8187,9187,10187],[188,1188,6688,8188,9188,10188],[189,1189,6689,8189,9189,10189],[190,1190,6690,8190,9190,10190],[191,1191,6691,8191,9191,10191],[192,1192,6692,8192,9192,10192],[193,1193,6693,8193,9193,10193],[194,1194,6694,8194,9194,10194],[195,1195,6695,8195,9195,10195],[196,1196,6696,8196,9196,10196],[197,1197,6697,8197,9197,10197],[198,1198,6698,8198,9198,10198],[199,1199,6699,8199,9199,10199],[200,1200,6700,8200,9200,10200],[201,1201,6701,8201,9201,10201],[202,1202,6702,8202,9202,10202],[203,1203,6703,8203,9203,10203],[204,1204,6704,8204,9204,10204],[205,1205,6705,8205,9205,10205],[206,1206,6706,8206,9206,10206],[207,1207,6707,8207,9207,10207],[208,1208,6708,8208,9208,10208],[209,1209,6709,8209,9209,10209],[210,1210,6710,8210,9210,10210],[211,1211,6711,8211,9211,10211],[212,1212,6712,8212,9212,10212],[213,1213,6713,8213,9213,10213],[214,1214,6714,8214,9214,10214],[215,1215,6715,8215,9215,10215],[216,1216,6716,8216,9216,10216],[217,1217,6717,8217,9217,10217],[218,1218,6718,8218,9218,10218],[219,1219,6719,8219,9219,10219],[220,1220,6720,8220,9220,10220],[221,1221,6721,8221,9221,10221],[222,1222,6722,8222,9222,10222],[223,1223,6723,8223,9223,10223],[224,1224,6724,8224,9224,10224],[225,1225,6725,8225,9225,10225],[226,1226,6726,8226,9226,10226],[227,1227,6727,8227,9227,10227],[228,1228,6728,8228,9228,10228],[229,1229,6729,8229,9229,10229],[230,1230,6730,8230,9230,10230],[231,1231,6731,8231,9231,10231],[232,1232,6732,8232,9232,10232],[233,1233,6733,8233,9233,10233],[234,1234,6734,8234,9234,10234],[235,1235,6735,8235,9235,10235],[236,1236,6736,8236,9236,10236],[237,1237,6737,8237,9237,10237],[238,1238,6738,8238,9238,10238],[239,1239,6739,8239,9239,10239],[240,1240,6740,8240,9240,10240],[241,1241,6741,8241,9241,10241],[242,1242,6742,8242,9242,10242],[243,1243,6743,8243,9243,10243],[244,1244,6744,8244,9244,10244],[245,1245,6745,8245,9245,10245],[246,1246,6746,8246,9246,10246],[247,1247,6747,8247,9247,10247],[248,1248,6748,8248,9248,10248],[249,1249,6749,8249,9249,10249],[250,1250,6750,8250,9250,10250],[251,1251,6751,8251,9251,10251],[252,1252,6752,8252,9252,10252],[253,1253,6753,8253,9253,10253],[254,1254,6754,8254,9254,10254],[255,1255,6755,8255,9255,10255],[256,1256,6756,8256,9256,10256],[257,1257,6757,8257,9257,10257],[258,1258,6758,8258,9258,10258],[259,1259,6759,8259,9259,10259],[260,1260,6760,8260,9260,10260],[261,1261,6761,8261,9261,10261],[262,1262,6762,8262,9262,10262],[263,1263,6763,8263,9263,10263],[264,1264,6764,8264,9264,10264],[265,1265,6765,8265,9265,10265],[266,1266,6766,8266,9266,10266],[267,1267,6767,8267,9267,10267],[268,1268,6768,8268,9268,10268],[269,1269,6769,8269,9269,10269],[270,1270,6770,8270,9270,10270],[271,1271,6771,8271,9271,10271],[272,1272,6772,8272,9272,10272],[273,1273,6773,8273,9273,10273],[274,1274,6774,8274,9274,10274],[275,1275,6775,8275,9275,10275],[276,1276,6776,8276,9276,10276],[277,1277,6777,8277,9277,10277],[278,1278,6778,8278,9278,10278],[279,1279,6779,8279,9279,10279],[280,1280,6780,8280,9280,10280],[281,1281,6781,8281,9281,10281],[282,1282,6782,8282,9282,10282],[283,1283,6783,8283,9283,10283],[284,1284,6784,8284,9284,10284],[285,1285,6785,8285,9285,10285],[286,1286,6786,8286,9286,10286],[287,1287,6787,8287,9287,10287],[288,1288,6788,8288,9288,10288],[289,1289,6789,8289,9289,10289],[290,1290,6790,8290,9290,10290],[291,1291,6791,8291,9291,10291],[292,1292,6792,8292,9292,10292],[293,1293,6793,8293,9293,10293],[294,1294,6794,8294,9294,10294],[295,1295,6795,8295,9295,10295],[296,1296,6796,8296,9296,10296],[297,1297,6797,8297,9297,10297],[298,1298,6798,8298,9298,10298],[299,1299,6799,8299,9299,10299],[300,1300,6800,8300,9300,10300],[301,1301,6801,8301,9301,10301],[302,1302,6802,8302,9302,10302],[303,1303,6803,8303,9303,10303],[304,1304,6804,8304,9304,10304],[305,1305,6805,8305,9305,10305],[306,1306,6806,8306,9306,10306],[307,1307,6807,8307,9307,10307],[308,1308,6808,8308,9308,10308],[309,1309,6809,8309,9309,10309],[310,1310,6810,8310,9310,10310],[311,1311,6811,8311,9311,10311],[312,1312,6812,8312,9312,10312],[313,1313,6813,8313,9313,10313],[314,1314,6814,8314,9314,10314],[315,1315,6815,8315,9315,10315],[316,1316,6816,8316,9316,10316],[317,1317,6817,8317,9317,10317],[318,1318,6818,8318,9318,10318],[319,1319,6819,8319,9319,10319],[320,1320,6820,8320,9320,10320],[321,1321,6821,8321,9321,10321],[322,1322,6822,8322,9322,10322],[323,1323,6823,8323,9323,10323],[324,1324,6824,8324,9324,10324],[325,1325,6825,8325,9325,10325],[326,1326,6826,8326,9326,10326],[327,1327,6827,8327,9327,10327],[328,1328,6828,8328,9328,10328],[329,1329,6829,8329,9329,10329],[330,1330,6830,8330,9330,10330],[331,1331,6831,8331,9331,10331],[332,1332,6832,8332,9332,10332],[333,1333,6833,8333,9333,10333],[334,1334,6834,8334,9334,10334],[335,1335,6835,8335,9335,10335],[336,1336,6836,8336,9336,10336],[337,1337,6837,8337,9337,10337],[338,1338,6838,8338,9338,10338],[339,1339,6839,8339,9339,10339],[340,1340,6840,8340,9340,10340],[341,1341,6841,8341,9341,10341],[342,1342,6842,8342,9342,10342],[343,1343,6843,8343,9343,10343],[344,1344,6844,8344,9344,10344],[345,1345,6845,8345,9345,10345],[346,1346,6846,8346,9346,10346],[347,1347,6847,8347,9347,10347],[348,1348,6848,8348,9348,10348],[349,1349,6849,8349,9349,10349],[350,1350,6850,8350,9350,10350],[351,1351,6851,8351,9351,10351],[352,1352,6852,8352,9352,10352],[353,1353,6853,8353,9353,10353],[354,1354,6854,8354,9354,10354],[355,1355,6855,8355,9355,10355],[356,1356,6856,8356,9356,10356],[357,1357,6857,8357,9357,10357],[358,1358,6858,8358,9358,10358],[359,1359,6859,8359,9359,10359],[360,1360,6860,8360,9360,10360],[361,1361,6861,8361,9361,10361],[362,1362,6862,8362,9362,10362],[363,1363,6863,8363,9363,10363],[364,1364,6864,8364,9364,10364],[365,1365,6865,8365,9365,10365],[366,1366,6866,8366,9366,10366],[367,1367,6867,8367,9367,10367],[368,1368,6868,8368,9368,10368],[369,1369,6869,8369,9369,10369],[370,1370,6870,8370,9370,10370],[371,1371,6871,8371,9371,10371],[372,1372,6872,8372,9372,10372],[373,1373,6873,8373,9373,10373],[374,1374,6874,8374,9374,10374],[375,1375,6875,8375,9375,10375],[376,1376,6876,8376,9376,10376],[377,1377,6877,8377,9377,10377],[378,1378,6878,8378,9378,10378],[379,1379,6879,8379,9379,10379],[380,1380,6880,8380,9380,10380],[381,1381,6881,8381,9381,10381],[382,1382,6882,8382,9382,10382],[383,1383,6883,8383,9383,10383],[384,1384,6884,8384,9384,10384],[385,1385,6885,8385,9385,10385],[386,1386,6886,8386,9386,10386],[387,1387,6887,8387,9387,10387],[388,1388,6888,8388,9388,10388],[389,1389,6889,8389,9389,10389],[390,1390,6890,8390,9390,10390],[391,1391,6891,8391,9391,10391],[392,1392,6892,8392,9392,10392],[393,1393,6893,8393,9393,10393],[394,1394,6894,8394,9394,10394],[395,1395,6895,8395,9395,10395],[396,1396,6896,8396,9396,10396],[397,1397,6897,8397,9397,10397],[398,1398,6898,8398,9398,10398],[399,1399,6899,8399,9399,10399],[400,1400,6900,8400,9400,10400],[401,1401,6901,8401,9401,10401],[402,1402,6902,8402,9402,10402],[403,1403,6903,8403,9403,10403],[404,1404,6904,8404,9404,10404],[405,1405,6905,8405,9405,10405],[406,1406,6906,8406,9406,10406],[407,1407,6907,8407,9407,10407],[408,1408,6908,8408,9408,10408],[409,1409,6909,8409,9409,10409],[410,1410,6910,8410,9410,10410],[411,1411,6911,8411,9411,10411],[412,1412,6912,8412,9412,10412],[413,1413,6913,8413,9413,10413],[414,1414,6914,8414,9414,10414],[415,1415,6915,8415,9415,10415],[416,1416,6916,8416,9416,10416],[417,1417,6917,8417,9417,10417],[418,1418,6918,8418,9418,10418],[419,1419,6919,8419,9419,10419],[420,1420,6920,8420,9420,10420],[421,1421,6921,8421,9421,10421],[422,1422,6922,8422,9422,10422],[423,1423,6923,8423,9423,10423],[424,1424,6924,8424,9424,10424],[425,1425,6925,8425,9425,10425],[426,1426,6926,8426,9426,10426],[427,1427,6927,8427,9427,10427],[428,1428,6928,8428,9428,10428],[429,1429,6929,8429,9429,10429],[430,1430,6930,8430,9430,10430],[431,1431,6931,8431,9431,10431],[432,1432,6932,8432,9432,10432],[433,1433,6933,8433,9433,10433],[434,1434,6934,8434,9434,10434],[435,1435,6935,8435,9435,10435],[436,1436,6936,8436,9436,10436],[437,1437,6937,8437,9437,10437],[438,1438,6938,8438,9438,10438],[439,1439,6939,8439,9439,10439],[440,1440,6940,8440,9440,10440],[441,1441,6941,8441,9441,10441],[442,1442,6942,8442,9442,10442],[443,1443,6943,8443,9443,10443],[444,1444,6944,8444,9444,10444],[445,1445,6945,8445,9445,10445],[446,1446,6946,8446,9446,10446],[447,1447,6947,8447,9447,10447],[448,1448,6948,8448,9448,10448],[449,1449,6949,8449,9449,10449],[450,1450,6950,8450,9450,10450],[451,1451,6951,8451,9451,10451],[452,1452,6952,8452,9452,10452],[453,1453,6953,8453,9453,10453],[454,1454,6954,8454,9454,10454],[455,1455,6955,8455,9455,10455],[456,1456,6956,8456,9456,10456],[457,1457,6957,8457,9457,10457],[458,1458,6958,8458,9458,10458],[459,1459,6959,8459,9459,10459],[460,1460,6960,8460,9460,10460],[461,1461,6961,8461,9461,10461],[462,1462,6962,8462,9462,10462],[463,1463,6963,8463,9463,10463],[464,1464,6964,8464,9464,10464],[465,1465,6965,8465,9465,10465],[466,1466,6966,8466,9466,10466],[467,1467,6967,8467,9467,10467],[468,1468,6968,8468,9468,10468],[469,1469,6969,8469,9469,10469],[470,1470,6970,8470,9470,10470],[471,1471,6971,8471,9471,10471],[472,1472,6972,8472,9472,10472],[473,1473,6973,8473,9473,10473],[474,1474,6974,8474,9474,10474],[475,1475,6975,8475,9475,10475],[476,1476,6976,8476,9476,10476],[477,1477,6977,8477,9477,10477],[478,1478,6978,8478,9478,10478],[479,1479,6979,8479,9479,10479],[480,1480,6980,8480,9480,10480],[481,1481,6981,8481,9481,10481],[482,1482,6982,8482,9482,10482],[483,1483,6983,8483,9483,10483],[484,1484,6984,8484,9484,10484],[485,1485,6985,8485,9485,10485],[486,1486,6986,8486,9486,10486],[487,1487,6987,8487,9487,10487],[488,1488,6988,8488,9488,10488],[489,1489,6989,8489,9489,10489],[490,1490,6990,8490,9490,10490],[491,1491,6991,8491,9491,10491],[492,1492,6992,8492,9492,10492],[493,1493,6993,8493,9493,10493],[494,1494,6994,8494,9494,10494],[495,1495,6995,8495,9495,10495],[496,1496,6996,8496,9496,10496],[497,1497,6997,8497,9497,10497],[498,1498,6998,8498,9498,10498],[499,1499,6999,8499,9499,10499],[500,1500,6063,8500,9500,10500],[501,1501,6064,8501,9501,10501],[502,1502,6060,8502,9502,10502],[503,1503,6061,8503,9503,10503],[504,1504,6062,8504,9504,10504],[505,1505,6065,8505,9505,10505],[506,1506,6066,8506,9506,10506],[507,1507,6067,8507,9507,10507],[508,1508,6068,8508,9508,10508],[509,1509,6069,8509,9509,10509],[510,1510,6072,8510,9510,10510],[511,1511,6073,8511,9511,10511],[512,1512,6074,8512,9512,10512],[513,1513,6070,8513,9513,10513],[514,1514,6071,8514,9514,10514],[515,1515,6054,8515,9515,10515],[516,1516,6050,8516,9516,10516],[517,1517,6051,8517,9517,10517],[518,1518,6052,8518,9518,10518],[519,1519,6053,8519,9519,10519],[520,1520,6056,8520,9520,10520],[521,1521,6057,8521,9521,10521],[522,1522,6058,8522,9522,10522],[523,1523,6059,8523,9523,10523],[524,1524,6055,8524,9524,10524],[525,1525,6088,8525,9525,10525],[526,1526,6089,8526,9526,10526],[527,1527,6085,8527,9527,10527],[528,1528,6086,8528,9528,10528],[529,1529,6087,8529,9529,10529],[530,1530,6090,8530,9530,10530],[531,1531,6091,8531,9531,10531],[532,1532,6092,8532,9532,10532],[533,1533,6093,8533,9533,10533],[534,1534,6094,8534,9534,10534],[535,1535,6097,8535,9535,10535],[536,1536,6098,8536,9536,10536],[537,1537,6099,8537,9537,10537],[538,1538,6095,8538,9538,10538],[539,1539,6096,8539,9539,10539],[540,1540,6079,8540,9540,10540],[541,1541,6075,8541,9541,10541],[542,1542,6076,8542,9542,10542],[543,1543,6077,8543,9543,10543],[544,1544,6078,8544,9544,10544],[545,1545,6081,8545,9545,10545],[546,1546,6082,8546,9546,10546],[547,1547,6083,8547,9547,10547],[548,1548,6084,8548,9548,10548],[549,1549,6080,8549,9549,10549],[550,1550,6113,8550,9550,10550],[551,1551,6114,8551,9551,10551],[552,1552,6110,8552,9552,10552],[553,1553,6111,8553,9553,10553],[554,1554,6112,8554,9554,10554],[555,1555,6115,8555,9555,10555],[556,1556,6116,8556,9556,10556],[557,1557,6117,8557,9557,10557],[558,1558,6118,8558,9558,10558],[559,1559,6119,8559,9559,10559],[560,1560,6122,8560,9560,10560],[561,1561,6123,8561,9561,10561],[562,1562,6124,8562,9562,10562],[563,1563,6120,8563,9563,10563],[564,1564,6121,8564,9564,10564],[565,1565,6104,8565,9565,10565],[566,1566,6100,8566,9566,10566],[567,1567,6101,8567,9567,10567],[568,1568,6102,8568,9568,10568],[569,1569,6103,8569,9569,10569],[570,1570,6106,8570,9570,10570],[571,1571,6107,8571,9571,10571],[572,1572,6108,8572,9572,10572],[573,1573,6109,8573,9573,10573],[574,1574,6105,8574,9574,10574],[575,1575,6013,8575,9575,10575],[576,1576,6014,8576,9576,10576],[577,1577,6010,8577,9577,10577],[578,1578,6011,8578,9578,10578],[579,1579,6012,8579,9579,10579],[580,1580,6015,8580,9580,10580],[581,1581,6016,8581,9581,10581],[582,1582,6017,8582,9582,10582],[583,1583,6018,8583,9583,10583],[584,1584,6019,8584,9584,10584],[585,1585,6022,8585,9585,10585],[586,1586,6023,8586,9586,10586],[587,1587,6024,8587,9587,10587],[588,1588,6020,8588,9588,10588],[589,1589,6021,8589,9589,10589],[590,1590,6004,8590,9590,10590],[591,1591,6000,8591,9591,10591],[592,1592,6001,8592,9592,10592],[593,1593,6002,8593,9593,10593],[594,1594,6003,8594,9594,10594],[595,1595,6006,8595,9595,10595],[596,1596,6007,8596,9596,10596],[597,1597,6008,8597,9597,10597],[598,1598,6009,8598,9598,10598],[599,1599,6005,8599,9599,10599],[600,1600,6038,8600,9600,10600],[601,1601,6039,8601,9601,10601],[602,1602,6035,8602,9602,10602],[603,1603,6036,8603,9603,10603],[604,1604,6037,8604,9604,10604],[605,1605,6040,8605,9605,10605],[606,1606,6041,8606,9606,10606],[607,1607,6042,8607,9607,10607],[608,1608,6043,8608,9608,10608],[609,1609,6044,8609,9609,10609],[610,1610,6047,8610,9610,10610],[611,1611,6048,8611,9611,10611],[612,1612,6049,8612,9612,10612],[613,1613,6045,8613,9613,10613],[614,1614,6046,8614,9614,10614],[615,1615,6029,8615,9615,10615],[616,1616,6025,8616,9616,10616],[617,1617,6026,8617,9617,10617],[618,1618,6027,8618,9618,10618],[619,1619,6028,8619,9619,10619],[620,1620,6031,8620,9620,10620],[621,1621,6032,8621,9621,10621],[622,1622,6033,8622,9622,10622],[623,1623,6034,8623,9623,10623],[624,1624,6030,8624,9624,10624],[625,1625,6185,8625,9625,10625],[626,1626,6186,8626,9626,10626],[627,1627,6187,8627,9627,10627],[628,1628,6188,8628,9628,10628],[629,1629,6189,8629,9629,10629],[630,1630,6192,8630,9630,10630],[631,1631,6193,8631,9631,10631],[632,1632,6194,8632,9632,10632],[633,1633,6190,8633,9633,10633],[634,1634,6191,8634,9634,10634],[635,1635,6199,8635,9635,10635],[636,1636,6195,8636,9636,10636],[637,1637,6196,8637,9637,10637],[638,1638,6197,8638,9638,10638],[639,1639,6198,8639,9639,10639],[640,1640,6176,8640,9640,10640],[641,1641,6177,8641,9641,10641],[642,1642,6178,8642,9642,10642],[643,1643,6179,8643,9643,10643],[644,1644,6175,8644,9644,10644],[645,1645,6183,8645,9645,10645],[646,1646,6184,8646,9646,10646],[647,1647,6180,8647,9647,10647],[648,1648,6181,8648,9648,10648],[649,1649,6182,8649,9649,10649],[650,1650,6210,8650,9650,10650],[651,1651,6211,8651,9651,10651],[652,1652,6212,8652,9652,10652],[653,1653,6213,8653,9653,10653],[654,1654,6214,8654,9654,10654],[655,1655,6217,8655,9655,10655],[656,1656,6218,8656,9656,10656],[657,1657,6219,8657,9657,10657],[658,1658,6215,8658,9658,10658],[659,1659,6216,8659,9659,10659],[660,1660,6224,8660,9660,10660],[661,1661,6220,8661,9661,10661],[662,1662,6221,8662,9662,10662],[663,1663,6222,8663,9663,10663],[664,1664,6223,8664,9664,10664],[665,1665,6201,8665,9665,10665],[666,1666,6202,8666,9666,10666],[667,1667,6203,8667,9667,10667],[668,1668,6204,8668,9668,10668],[669,1669,6200,8669,9669,10669],[670,1670,6208,8670,9670,10670],[671,1671,6209,8671,9671,10671],[672,1672,6205,8672,9672,10672],[673,1673,6206,8673,9673,10673],[674,1674,6207,8674,9674,10674],[675,1675,6235,8675,9675,10675],[676,1676,6236,8676,9676,10676],[677,1677,6237,8677,9677,10677],[678,1678,6238,8678,9678,10678],[679,1679,6239,8679,9679,10679],[680,1680,6242,8680,9680,10680],[681,1681,6243,8681,9681,10681],[682,1682,6244,8682,9682,10682],[683,1683,6240,8683,9683,10683],[684,1684,6241,8684,9684,10684],[685,1685,6249,8685,9685,10685],[686,1686,6245,8686,9686,10686],[687,1687,6246,8687,9687,10687],[688,1688,6247,8688,9688,10688],[689,1689,6248,8689,9689,10689],[690,1690,6226,8690,9690,10690],[691,1691,6227,8691,9691,10691],[692,1692,6228,8692,9692,10692],[693,1693,6229,8693,9693,10693],[694,1694,6225,8694,9694,10694],[695,1695,6233,8695,9695,10695],[696,1696,6234,8696,9696,10696],[697,1697,6230,8697,9697,10697],[698,1698,6231,8698,9698,10698],[699,1699,6232,8699,9699,10699],[700,1700,6135,8700,9700,10700],[701,1701,6136,8701,9701,10701],[702,1702,6137,8702,9702,10702],[703,1703,6138,8703,9703,10703],[704,1704,6139,8704,9704,10704],[705,1705,6142,8705,9705,10705],[706,1706,6143,8706,9706,10706],[707,1707,6144,8707,9707,10707],[708,1708,6140,8708,9708,10708],[709,1709,6141,8709,9709,10709],[710,1710,6149,8710,9710,10710],[711,1711,6145,8711,9711,10711],[712,1712,6146,8712,9712,10712],[713,1713,6147,8713,9713,10713],[714,1714,6148,8714,9714,10714],[715,1715,6126,8715,9715,10715],[716,1716,6127,8716,9716,10716],[717,1717,6128,8717,9717,10717],[718,1718,6129,8718,9718,10718],[719,1719,6125,8719,9719,10719],[720,1720,6133,8720,9720,10720],[721,1721,6134,8721,9721,10721],[722,1722,6130,8722,9722,10722],[723,1723,6131,8723,9723,10723],[724,1724,6132,8724,9724,10724],[725,1725,6160,8725,9725,10725],[726,1726,6161,8726,9726,10726],[727,1727,6162,8727,9727,10727],[728,1728,6163,8728,9728,10728],[729,1729,6164,8729,9729,10729],[730,1730,6167,8730,9730,10730],[731,1731,6168,8731,9731,10731],[732,1732,6169,8732,9732,10732],[733,1733,6165,8733,9733,10733],[734,1734,6166,8734,9734,10734],[735,1735,6174,8735,9735,10735],[736,1736,6170,8736,9736,10736],[737,1737,6171,8737,9737,10737],[738,1738,6172,8738,9738,10738],[739,1739,6173,8739,9739,10739],[740,1740,6151,8740,9740,10740],[741,1741,6152,8741,9741,10741],[742,1742,6153,8742,9742,10742],[743,1743,6154,8743,9743,10743],[744,1744,6150,8744,9744,10744],[745,1745,6158,8745,9745,10745],[746,1746,6159,8746,9746,10746],[747,1747,6155,8747,9747,10747],[748,1748,6156,8748,9748,10748],[749,1749,6157,8749,9749,10749],[750,1750,6313,8750,9750,10750],[751,1751,6314,8751,9751,10751],[752,1752,6310,8752,9752,10752],[753,1753,6311,8753,9753,10753],[754,1754,6312,8754,9754,10754],[755,1755,6315,8755,9755,10755],[756,1756,6316,8756,9756,10756],[757,1757,6317,8757,9757,10757],[758,1758,6318,8758,9758,10758],[759,1759,6319,8759,9759,10759],[760,1760,6322,8760,9760,10760],[761,1761,6323,8761,9761,10761],[762,1762,6324,8762,9762,10762],[763,1763,6320,8763,9763,10763],[764,1764,6321,8764,9764,10764],[765,1765,6304,8765,9765,10765],[766,1766,6300,8766,9766,10766],[767,1767,6301,8767,9767,10767],[768,1768,6302,8768,9768,10768],[769,1769,6303,8769,9769,10769],[770,1770,6306,8770,9770,10770],[771,1771,6307,8771,9771,10771],[772,1772,6308,8772,9772,10772],[773,1773,6309,8773,9773,10773],[774,1774,6305,8774,9774,10774],[775,1775,6338,8775,9775,10775],[776,1776,6339,8776,9776,10776],[777,1777,6335,8777,9777,10777],[778,1778,6336,8778,9778,10778],[779,1779,6337,8779,9779,10779],[780,1780,6340,8780,9780,10780],[781,1781,6341,8781,9781,10781],[782,1782,6342,8782,9782,10782],[783,1783,6343,8783,9783,10783],[784,1784,6344,8784,9784,10784],[785,1785,6347,8785,9785,10785],[786,1786,6348,8786,9786,10786],[787,1787,6349,8787,9787,10787],[788,1788,6345,8788,9788,10788],[789,1789,6346,8789,9789,10789],[790,1790,6329,8790,9790,10790],[791,1791,6325,8791,9791,10791],[792,1792,6326,8792,9792,10792],[793,1793,6327,8793,9793,10793],[794,1794,6328,8794,9794,10794],[795,1795,6331,8795,9795,10795],[796,1796,6332,8796,9796,10796],[797,1797,6333,8797,9797,10797],[798,1798,6334,8798,9798,10798],[799,1799,6330,8799,9799,10799],[800,1800,6363,8800,9800,10800],[801,1801,6364,8801,9801,10801],[802,1802,6360,8802,9802,10802],[803,1803,6361,8803,9803,10803],[804,1804,6362,8804,9804,10804],[805,1805,6365,8805,9805,10805],[806,1806,6366,8806,9806,10806],[807,1807,6367,8807,9807,10807],[808,1808,6368,8808,9808,10808],[809,1809,6369,8809,9809,10809],[810,1810,6372,8810,9810,10810],[811,1811,6373,8811,9811,10811],[812,1812,6374,8812,9812,10812],[813,1813,6370,8813,9813,10813],[814,1814,6371,8814,9814,10814],[815,1815,6354,8815,9815,10815],[816,1816,6350,8816,9816,10816],[817,1817,6351,8817,9817,10817],[818,1818,6352,8818,9818,10818],[819,1819,6353,8819,9819,10819],[820,1820,6356,8820,9820,10820],[821,1821,6357,8821,9821,10821],[822,1822,6358,8822,9822,10822],[823,1823,6359,8823,9823,10823],[824,1824,6355,8824,9824,10824],[825,1825,6263,8825,9825,10825],[826,1826,6264,8826,9826,10826],[827,1827,6260,8827,9827,10827],[828,1828,6261,8828,9828,10828],[829,1829,6262,8829,9829,10829],[830,1830,6265,8830,9830,10830],[831,1831,6266,8831,9831,10831],[832,1832,6267,8832,9832,10832],[833,1833,6268,8833,9833,10833],[834,1834,6269,8834,9834,10834],[835,1835,6272,8835,9835,10835],[836,1836,6273,8836,9836,10836],[837,1837,6274,8837,9837,10837],[838,1838,6270,8838,9838,10838],[839,1839,6271,8839,9839,10839],[840,1840,6254,8840,9840,10840],[841,1841,6250,8841,9841,10841],[842,1842,6251,8842,9842,10842],[843,1843,6252,8843,9843,10843],[844,1844,6253,8844,9844,10844],[845,1845,6256,8845,9845,10845],[846,1846,6257,8846,9846,10846],[847,1847,6258,8847,9847,10847],[848,1848,6259,8848,9848,10848],[849,1849,6255,8849,9849,10849],[850,1850,6288,8850,9850,10850],[851,1851,6289,8851,9851,10851],[852,1852,6285,8852,9852,10852],[853,1853,6286,8853,9853,10853],[854,1854,6287,8854,9854,10854],[855,1855,6290,8855,9855,10855],[856,1856,6291,8856,9856,10856],[857,1857,6292,8857,9857,10857],[858,1858,6293,8858,9858,10858],[859,1859,6294,8859,9859,10859],[860,1860,6297,8860,9860,10860],[861,1861,6298,8861,9861,10861],[862,1862,6299,8862,9862,10862],[863,1863,6295,8863,9863,10863],[864,1864,6296,8864,9864,10864],[865,1865,6279,8865,9865,10865],[866,1866,6275,8866,9866,10866],[867,1867,6276,8867,9867,10867],[868,1868,6277,8868,9868,10868],[869,1869,6278,8869,9869,10869],[870,1870,6281,8870,9870,10870],[871,1871,6282,8871,9871,10871],[872,1872,6283,8872,9872,10872],[873,1873,6284,8873,9873,10873],[874,1874,6280,8874,9874,10874],[875,1875,6438,8875,9875,10875],[876,1876,6439,8876,9876,10876],[877,1877,6435,8877,9877,10877],[878,1878,6436,8878,9878,10878],[879,1879,6437,8879,9879,10879],[880,1880,6440,8880,9880,10880],[881,1881,6441,8881,9881,10881],[882,1882,6442,8882,9882,10882],[883,1883,6443,8883,9883,10883],[884,1884,6444,8884,9884,10884],[885,1885,6447,8885,9885,10885],[886,1886,6448,8886,9886,10886],[887,1887,6449,8887,9887,10887],[888,1888,6445,8888,9888,10888],[889,1889,6446,8889,9889,10889],[890,1890,6429,8890,9890,10890],[891,1891,6425,8891,9891,10891],[892,1892,6426,8892,9892,10892],[893,1893,6427,8893,9893,10893],[894,1894,6428,8894,9894,10894],[895,1895,6431,8895,9895,10895],[896,1896,6432,8896,9896,10896],[897,1897,6433,8897,9897,10897],[898,1898,6434,8898,9898,10898],[899,1899,6430,8899,9899,10899],[900,1900,6463,8900,9900,10900],[901,1901,6464,8901,9901,10901],[902,1902,6460,8902,9902,10902],[903,1903,6461,8903,9903,10903],[904,1904,6462,8904,9904,10904],[905,1905,6465,8905,9905,10905],[906,1906,6466,8906,9906,10906],[907,1907,6467,8907,9907,10907],[908,1908,6468,8908,9908,10908],[909,1909,6469,8909,9909,10909],[910,1910,6472,8910,9910,10910],[911,1911,6473,8911,9911,10911],[912,1912,6474,8912,9912,10912],[913,1913,6470,8913,9913,10913],[914,1914,6471,8914,9914,10914],[915,1915,6454,8915,9915,10915],[916,1916,6450,8916,9916,10916],[917,1917,6451,8917,9917,10917],[918,1918,6452,8918,9918,10918],[919,1919,6453,8919,9919,10919],[920,1920,6456,8920,9920,10920],[921,1921,6457,8921,9921,10921],[922,1922,6458,8922,9922,10922],[923,1923,6459,8923,9923,10923],[924,1924,6455,8924,9924,10924],[925,1925,6488,8925,9925,10925],[926,1926,6489,8926,9926,10926],[927,1927,6485,8927,9927,10927],[928,1928,6486,8928,9928,10928],[929,1929,6487,8929,9929,10929],[930,1930,6490,8930,9930,10930],[931,1931,6491,8931,9931,10931],[932,1932,6492,8932,9932,10932],[933,1933,6493,8933,9933,10933],[934,1934,6494,8934,9934,10934],[935,1935,6497,8935,9935,10935],[936,1936,6498,8936,9936,10936],[937,1937,6499,8937,9937,10937],[938,1938,6495,8938,9938,10938],[939,1939,6496,8939,9939,10939],[940,1940,6479,8940,9940,10940],[941,1941,6475,8941,9941,10941],[942,1942,6476,8942,9942,10942],[943,1943,6477,8943,9943,10943],[944,1944,6478,8944,9944,10944],[945,1945,6481,8945,9945,10945],[946,1946,6482,8946,9946,10946],[947,1947,6483,8947,9947,10947],[948,1948,6484,8948,9948,10948],[949,1949,6480,8949,9949,10949],[950,1950,6388,8950,9950,10950],[951,1951,6389,8951,9951,10951],[952,1952,6385,8952,9952,10952],[953,1953,6386,8953,9953,10953],[954,1954,6387,8954,9954,10954],[955,1955,6390,8955,9955,10955],[956,1956,6391,8956,9956,10956],[957,1957,6392,8957,9957,10957],[958,1958,6393,8958,9958,10958],[959,1959,6394,8959,9959,10959],[960,1960,6397,8960,9960,10960],[961,1961,6398,8961,9961,10961],[962,1962,6399,8962,9962,10962],[963,1963,6395,8963,9963,10963],[964,1964,6396,8964,9964,10964],[965,1965,6379,8965,9965,10965],[966,1966,6375,8966,9966,10966],[967,1967,6376,8967,9967,10967],[968,1968,6377,8968,9968,10968],[969,1969,6378,8969,9969,10969],[970,1970,6381,8970,9970,10970],[971,1971,6382,8971,9971,10971],[972,1972,6383,8972,9972,10972],[973,1973,6384,8973,9973,10973],[974,1974,6380,8974,9974,10974],[975,1975,6413,8975,9975,10975],[976,1976,6414,8976,9976,10976],[977,1977,6410,8977,9977,10977],[978,1978,6411,8978,9978,10978],[979,1979,6412,8979,9979,10979],[980,1980,6415,8980,9980,10980],[981,1981,6416,8981,9981,10981],[982,1982,6417,8982,9982,10982],[983,1983,6418,8983,9983,10983],[984,1984,6419,8984,9984,10984],[985,1985,6422,8985,9985,10985],[986,1986,6423,8986,9986,10986],[987,1987,6424,8987,9987,10987],[988,1988,6420,8988,9988,10988],[989,1989,6421,8989,9989,10989],[990,1990,6404,8990,9990,10990],[991,1991,6400,8991,9991,10991],[992,1992,6401,8992,9992,10992],[993,1993,6402,8993,9993,10993],[994,1994,6403,8994,9994,10994],[995,1995,6406,8995,9995,10995],[996,1996,6407,8996,9996,10996],[997,1997,6408,8997,9997,10997],[998,1998,6409,8998,9998,10998],[999,1999,6405,8999,9999,10999],[1000,2750,6375,8125,9789,11000],[1001,2751,6376,8126,9785,11001],[1002,2752,6377,8127,9786,11002],[1003,2753,6378,8128,9787,11003],[1004,2754,6379,8129,9788,11004],[1005,2755,6380,8130,9790,11005],[1006,2756,6381,8131,9791,11006],[1007,2757,6382,8132,9792,11007],[1008,2758,6383,8133,9793,11008],[1009,2759,6384,8134,9794,11009],[1010,2760,6385,8135,9796,11010],[1011,2761,6386,8136,9797,11011],[1012,2762,6387,8137,9798,11012],[1013,2763,6388,8138,9799,11013],[1014,2764,6389,8139,9795,11014],[1015,2765,6390,8140,9777,11015],[1016,2766,6391,8141,9778,11016],[1017,2767,6392,8142,9779,11017],[1018,2768,6393,8143,9775,11018],[1019,2769,6394,8144,9776,11019],[1020,2770,6395,8145,9783,11020],[1021,2771,6396,8146,9784,11021],[1022,2772,6397,8147,9780,11022],[1023,2773,6398,8148,9781,11023],[1024,2774,6399,8149,9782,11024],[1025,2775,6400,8150,9814,11025],[1026,2776,6401,8151,9810,11026],[1027,2777,6402,8152,9811,11027],[1028,2778,6403,8153,9812,11028],[1029,2779,6404,8154,9813,11029],[1030,2780,6405,8155,9815,11030],[1031,2781,6406,8156,9816,11031],[1032,2782,6407,8157,9817,11032],[1033,2783,6408,8158,9818,11033],[1034,2784,6409,8159,9819,11034],[1035,2785,6410,8160,9821,11035],[1036,2786,6411,8161,9822,11036],[1037,2787,6412,8162,9823,11037],[1038,2788,6413,8163,9824,11038],[1039,2789,6414,8164,9820,11039],[1040,2790,6415,8165,9802,11040],[1041,2791,6416,8166,9803,11041],[1042,2792,6417,8167,9804,11042],[1043,2793,6418,8168,9800,11043],[1044,2794,6419,8169,9801,11044],[1045,2795,6420,8170,9808,11045],[1046,2796,6421,8171,9809,11046],[1047,2797,6422,8172,9805,11047],[1048,2798,6423,8173,9806,11048],[1049,2799,6424,8174,9807,11049],[1050,2800,6425,8175,9839,11050],[1051,2801,6426,8176,9835,11051],[1052,2802,6427,8177,9836,11052],[1053,2803,6428,8178,9837,11053],[1054,2804,6429,8179,9838,11054],[1055,2805,6430,8180,9840,11055],[1056,2806,6431,8181,9841,11056],[1057,2807,6432,8182,9842,11057],[1058,2808,6433,8183,9843,11058],[1059,2809,6434,8184,9844,11059],[1060,2810,6435,8185,9846,11060],[1061,2811,6436,8186,9847,11061],[1062,2812,6437,8187,9848,11062],[1063,2813,6438,8188,9849,11063],[1064,2814,6439,8189,9845,11064],[1065,2815,6440,8190,9827,11065],[1066,2816,6441,8191,9828,11066],[1067,2817,6442,8192,9829,11067],[1068,2818,6443,8193,9825,11068],[1069,2819,6444,8194,9826,11069],[1070,2820,6445,8195,9833,11070],[1071,2821,6446,8196,9834,11071],[1072,2822,6447,8197,9830,11072],[1073,2823,6448,8198,9831,11073],[1074,2824,6449,8199,9832,11074],[1075,2825,6450,8200,9864,11075],[1076,2826,6451,8201,9860,11076],[1077,2827,6452,8202,9861,11077],[1078,2828,6453,8203,9862,11078],[1079,2829,6454,8204,9863,11079],[1080,2830,6455,8205,9865,11080],[1081,2831,6456,8206,9866,11081],[1082,2832,6457,8207,9867,11082],[1083,2833,6458,8208,9868,11083],[1084,2834,6459,8209,9869,11084],[1085,2835,6460,8210,9871,11085],[1086,2836,6461,8211,9872,11086],[1087,2837,6462,8212,9873,11087],[1088,2838,6463,8213,9874,11088],[1089,2839,6464,8214,9870,11089],[1090,2840,6465,8215,9852,11090],[1091,2841,6466,8216,9853,11091],[1092,2842,6467,8217,9854,11092],[1093,2843,6468,8218,9850,11093],[1094,2844,6469,8219,9851,11094],[1095,2845,6470,8220,9858,11095],[1096,2846,6471,8221,9859,11096],[1097,2847,6472,8222,9855,11097],[1098,2848,6473,8223,9856,11098],[1099,2849,6474,8224,9857,11099],[1100,2850,6475,8225,9764,11100],[1101,2851,6476,8226,9760,11101],[1102,2852,6477,8227,9761,11102],[1103,2853,6478,8228,9762,11103],[1104,2854,6479,8229,9763,11104],[1105,2855,6480,8230,9765,11105],[1106,2856,6481,8231,9766,11106],[1107,2857,6482,8232,9767,11107],[1108,2858,6483,8233,9768,11108],[1109,2859,6484,8234,9769,11109],[1110,2860,6485,8235,9771,11110],[1111,2861,6486,8236,9772,11111],[1112,2862,6487,8237,9773,11112],[1113,2863,6488,8238,9774,11113],[1114,2864,6489,8239,9770,11114],[1115,2865,6490,8240,9752,11115],[1116,2866,6491,8241,9753,11116],[1117,2867,6492,8242,9754,11117],[1118,2868,6493,8243,9750,11118],[1119,2869,6494,8244,9751,11119],[1120,2870,6495,8245,9758,11120],[1121,2871,6496,8246,9759,11121],[1122,2872,6497,8247,9755,11122],[1123,2873,6498,8248,9756,11123],[1124,2874,6499,8249,9757,11124],[1125,2944,6259,8013,9919,11125],[1126,2940,6255,8014,9915,11126],[1127,2941,6256,8010,9916,11127],[1128,2942,6257,8011,9917,11128],[1129,2943,6258,8012,9918,11129],[1130,2946,6264,8018,9920,11130],[1131,2947,6260,8019,9921,11131],[1132,2948,6261,8015,9922,11132],[1133,2949,6262,8016,9923,11133],[1134,2945,6263,8017,9924,11134],[1135,2928,6269,8023,9901,11135],[1136,2929,6265,8024,9902,11136],[1137,2925,6266,8020,9903,11137],[1138,2926,6267,8021,9904,11138],[1139,2927,6268,8022,9900,11139],[1140,2930,6274,8003,9907,11140],[1141,2931,6270,8004,9908,11141],[1142,2932,6271,8000,9909,11142],[1143,2933,6272,8001,9905,11143],[1144,2934,6273,8002,9906,11144],[1145,2937,6254,8008,9913,11145],[1146,2938,6250,8009,9914,11146],[1147,2939,6251,8005,9910,11147],[1148,2935,6252,8006,9911,11148],[1149,2936,6253,8007,9912,11149],[1150,2969,6284,8038,9944,11150],[1151,2965,6280,8039,9940,11151],[1152,2966,6281,8035,9941,11152],[1153,2967,6282,8036,9942,11153],[1154,2968,6283,8037,9943,11154],[1155,2971,6289,8043,9945,11155],[1156,2972,6285,8044,9946,11156],[1157,2973,6286,8040,9947,11157],[1158,2974,6287,8041,9948,11158],[1159,2970,6288,8042,9949,11159],[1160,2953,6294,8048,9926,11160],[1161,2954,6290,8049,9927,11161],[1162,2950,6291,8045,9928,11162],[1163,2951,6292,8046,9929,11163],[1164,2952,6293,8047,9925,11164],[1165,2955,6299,8028,9932,11165],[1166,2956,6295,8029,9933,11166],[1167,2957,6296,8025,9934,11167],[1168,2958,6297,8026,9930,11168],[1169,2959,6298,8027,9931,11169],[1170,2962,6279,8033,9938,11170],[1171,2963,6275,8034,9939,11171],[1172,2964,6276,8030,9935,11172],[1173,2960,6277,8031,9936,11173],[1174,2961,6278,8032,9937,11174],[1175,2994,6309,8063,9969,11175],[1176,2990,6305,8064,9965,11176],[1177,2991,6306,8060,9966,11177],[1178,2992,6307,8061,9967,11178],[1179,2993,6308,8062,9968,11179],[1180,2996,6314,8068,9970,11180],[1181,2997,6310,8069,9971,11181],[1182,2998,6311,8065,9972,11182],[1183,2999,6312,8066,9973,11183],[1184,2995,6313,8067,9974,11184],[1185,2978,6319,8073,9951,11185],[1186,2979,6315,8074,9952,11186],[1187,2975,6316,8070,9953,11187],[1188,2976,6317,8071,9954,11188],[1189,2977,6318,8072,9950,11189],[1190,2980,6324,8053,9957,11190],[1191,2981,6320,8054,9958,11191],[1192,2982,6321,8050,9959,11192],[1193,2983,6322,8051,9955,11193],[1194,2984,6323,8052,9956,11194],[1195,2987,6304,8058,9963,11195],[1196,2988,6300,8059,9964,11196],[1197,2989,6301,8055,9960,11197],[1198,2985,6302,8056,9961,11198],[1199,2986,6303,8057,9962,11199],[1200,2894,6334,8088,9994,11200],[1201,2890,6330,8089,9990,11201],[1202,2891,6331,8085,9991,11202],[1203,2892,6332,8086,9992,11203],[1204,2893,6333,8087,9993,11204],[1205,2896,6339,8093,9995,11205],[1206,2897,6335,8094,9996,11206],[1207,2898,6336,8090,9997,11207],[1208,2899,6337,8091,9998,11208],[1209,2895,6338,8092,9999,11209],[1210,2878,6344,8098,9976,11210],[1211,2879,6340,8099,9977,11211],[1212,2875,6341,8095,9978,11212],[1213,2876,6342,8096,9979,11213],[1214,2877,6343,8097,9975,11214],[1215,2880,6349,8078,9982,11215],[1216,2881,6345,8079,9983,11216],[1217,2882,6346,8075,9984,11217],[1218,2883,6347,8076,9980,11218],[1219,2884,6348,8077,9981,11219],[1220,2887,6329,8083,9988,11220],[1221,2888,6325,8084,9989,11221],[1222,2889,6326,8080,9985,11222],[1223,2885,6327,8081,9986,11223],[1224,2886,6328,8082,9987,11224],[1225,2919,6359,8113,9894,11225],[1226,2915,6355,8114,9890,11226],[1227,2916,6356,8110,9891,11227],[1228,2917,6357,8111,9892,11228],[1229,2918,6358,8112,9893,11229],[1230,2921,6364,8118,9895,11230],[1231,2922,6360,8119,9896,11231],[1232,2923,6361,8115,9897,11232],[1233,2924,6362,8116,9898,11233],[1234,2920,6363,8117,9899,11234],[1235,2903,6369,8123,9876,11235],[1236,2904,6365,8124,9877,11236],[1237,2900,6366,8120,9878,11237],[1238,2901,6367,8121,9879,11238],[1239,2902,6368,8122,9875,11239],[1240,2905,6374,8103,9882,11240],[1241,2906,6370,8104,9883,11241],[1242,2907,6371,8100,9884,11242],[1243,2908,6372,8101,9880,11243],[1244,2909,6373,8102,9881,11244],[1245,2912,6354,8108,9888,11245],[1246,2913,6350,8109,9889,11246],[1247,2914,6351,8105,9885,11247],[1248,2910,6352,8106,9886,11248],[1249,2911,6353,8107,9887,11249],[1250,2621,6243,8259,9625,11250],[1251,2622,6244,8255,9626,11251],[1252,2623,6240,8256,9627,11252],[1253,2624,6241,8257,9628,11253],[1254,2620,6242,8258,9629,11254],[1255,2600,6247,8264,9630,11255],[1256,2601,6248,8260,9631,11256],[1257,2602,6249,8261,9632,11257],[1258,2603,6245,8262,9633,11258],[1259,2604,6246,8263,9634,11259],[1260,2609,6226,8269,9635,11260],[1261,2605,6227,8265,9636,11261],[1262,2606,6228,8266,9637,11262],[1263,2607,6229,8267,9638,11263],[1264,2608,6225,8268,9639,11264],[1265,2613,6230,8274,9640,11265],[1266,2614,6231,8270,9641,11266],[1267,2610,6232,8271,9642,11267],[1268,2611,6233,8272,9643,11268],[1269,2612,6234,8273,9644,11269],[1270,2617,6239,8254,9645,11270],[1271,2618,6235,8250,9646,11271],[1272,2619,6236,8251,9647,11272],[1273,2615,6237,8252,9648,11273],[1274,2616,6238,8253,9649,11274],[1275,2521,6143,8284,9650,11275],[1276,2522,6144,8280,9651,11276],[1277,2523,6140,8281,9652,11277],[1278,2524,6141,8282,9653,11278],[1279,2520,6142,8283,9654,11279],[1280,2500,6147,8289,9655,11280],[1281,2501,6148,8285,9656,11281],[1282,2502,6149,8286,9657,11282],[1283,2503,6145,8287,9658,11283],[1284,2504,6146,8288,9659,11284],[1285,2509,6126,8294,9660,11285],[1286,2505,6127,8290,9661,11286],[1287,2506,6128,8291,9662,11287],[1288,2507,6129,8292,9663,11288],[1289,2508,6125,8293,9664,11289],[1290,2513,6130,8299,9665,11290],[1291,2514,6131,8295,9666,11291],[1292,2510,6132,8296,9667,11292],[1293,2511,6133,8297,9668,11293],[1294,2512,6134,8298,9669,11294],[1295,2517,6139,8279,9670,11295],[1296,2518,6135,8275,9671,11296],[1297,2519,6136,8276,9672,11297],[1298,2515,6137,8277,9673,11298],[1299,2516,6138,8278,9674,11299],[1300,2546,6168,8309,9675,11300],[1301,2547,6169,8305,9676,11301],[1302,2548,6165,8306,9677,11302],[1303,2549,6166,8307,9678,11303],[1304,2545,6167,8308,9679,11304],[1305,2525,6172,8314,9680,11305],[1306,2526,6173,8310,9681,11306],[1307,2527,6174,8311,9682,11307],[1308,2528,6170,8312,9683,11308],[1309,2529,6171,8313,9684,11309],[1310,2534,6151,8319,9685,11310],[1311,2530,6152,8315,9686,11311],[1312,2531,6153,8316,9687,11312],[1313,2532,6154,8317,9688,11313],[1314,2533,6150,8318,9689,11314],[1315,2538,6155,8324,9690,11315],[1316,2539,6156,8320,9691,11316],[1317,2535,6157,8321,9692,11317],[1318,2536,6158,8322,9693,11318],[1319,2537,6159,8323,9694,11319],[1320,2542,6164,8304,9695,11320],[1321,2543,6160,8300,9696,11321],[1322,2544,6161,8301,9697,11322],[1323,2540,6162,8302,9698,11323],[1324,2541,6163,8303,9699,11324],[1325,2571,6193,8334,9700,11325],[1326,2572,6194,8330,9701,11326],[1327,2573,6190,8331,9702,11327],[1328,2574,6191,8332,9703,11328],[1329,2570,6192,8333,9704,11329],[1330,2550,6197,8339,9705,11330],[1331,2551,6198,8335,9706,11331],[1332,2552,6199,8336,9707,11332],[1333,2553,6195,8337,9708,11333],[1334,2554,6196,8338,9709,11334],[1335,2559,6176,8344,9710,11335],[1336,2555,6177,8340,9711,11336],[1337,2556,6178,8341,9712,11337],[1338,2557,6179,8342,9713,11338],[1339,2558,6175,8343,9714,11339],[1340,2563,6180,8349,9715,11340],[1341,2564,6181,8345,9716,11341],[1342,2560,6182,8346,9717,11342],[1343,2561,6183,8347,9718,11343],[1344,2562,6184,8348,9719,11344],[1345,2567,6189,8329,9720,11345],[1346,2568,6185,8325,9721,11346],[1347,2569,6186,8326,9722,11347],[1348,2565,6187,8327,9723,11348],[1349,2566,6188,8328,9724,11349],[1350,2596,6218,8359,9725,11350],[1351,2597,6219,8355,9726,11351],[1352,2598,6215,8356,9727,11352],[1353,2599,6216,8357,9728,11353],[1354,2595,6217,8358,9729,11354],[1355,2575,6222,8364,9730,11355],[1356,2576,6223,8360,9731,11356],[1357,2577,6224,8361,9732,11357],[1358,2578,6220,8362,9733,11358],[1359,2579,6221,8363,9734,11359],[1360,2584,6201,8369,9735,11360],[1361,2580,6202,8365,9736,11361],[1362,2581,6203,8366,9737,11362],[1363,2582,6204,8367,9738,11363],[1364,2583,6200,8368,9739,11364],[1365,2588,6205,8374,9740,11365],[1366,2589,6206,8370,9741,11366],[1367,2585,6207,8371,9742,11367],[1368,2586,6208,8372,9743,11368],[1369,2587,6209,8373,9744,11369],[1370,2592,6214,8354,9745,11370],[1371,2593,6210,8350,9746,11371],[1372,2594,6211,8351,9747,11372],[1373,2590,6212,8352,9748,11373],[1374,2591,6213,8353,9749,11374],[1375,2680,6122,8470,9595,11375],[1376,2681,6123,8471,9596,11376],[1377,2682,6124,8472,9597,11377],[1378,2683,6120,8473,9598,11378],[1379,2684,6121,8474,9599,11379],[1380,2687,6101,8453,9578,11380],[1381,2688,6102,8454,9579,11381],[1382,2689,6103,8450,9575,11382],[1383,2685,6104,8451,9576,11383],[1384,2686,6100,8452,9577,11384],[1385,2694,6105,8456,9581,11385],[1386,2690,6106,8457,9582,11386],[1387,2691,6107,8458,9583,11387],[1388,2692,6108,8459,9584,11388],[1389,2693,6109,8455,9580,11389],[1390,2696,6114,8464,9589,11390],[1391,2697,6110,8460,9585,11391],[1392,2698,6111,8461,9586,11392],[1393,2699,6112,8462,9587,11393],[1394,2695,6113,8463,9588,11394],[1395,2678,6118,8467,9592,11395],[1396,2679,6119,8468,9593,11396],[1397,2675,6115,8469,9594,11397],[1398,2676,6116,8465,9590,11398],[1399,2677,6117,8466,9591,11399],[1400,2705,6022,8495,9620,11400],[1401,2706,6023,8496,9621,11401],[1402,2707,6024,8497,9622,11402],[1403,2708,6020,8498,9623,11403],[1404,2709,6021,8499,9624,11404],[1405,2712,6001,8478,9603,11405],[1406,2713,6002,8479,9604,11406],[1407,2714,6003,8475,9600,11407],[1408,2710,6004,8476,9601,11408],[1409,2711,6000,8477,9602,11409],[1410,2719,6005,8481,9606,11410],[1411,2715,6006,8482,9607,11411],[1412,2716,6007,8483,9608,11412],[1413,2717,6008,8484,9609,11413],[1414,2718,6009,8480,9605,11414],[1415,2721,6014,8489,9614,11415],[1416,2722,6010,8485,9610,11416],[1417,2723,6011,8486,9611,11417],[1418,2724,6012,8487,9612,11418],[1419,2720,6013,8488,9613,11419],[1420,2703,6018,8492,9617,11420],[1421,2704,6019,8493,9618,11421],[1422,2700,6015,8494,9619,11422],[1423,2701,6016,8490,9615,11423],[1424,2702,6017,8491,9616,11424],[1425,2730,6047,8395,9520,11425],[1426,2731,6048,8396,9521,11426],[1427,2732,6049,8397,9522,11427],[1428,2733,6045,8398,9523,11428],[1429,2734,6046,8399,9524,11429],[1430,2737,6026,8378,9503,11430],[1431,2738,6027,8379,9504,11431],[1432,2739,6028,8375,9500,11432],[1433,2735,6029,8376,9501,11433],[1434,2736,6025,8377,9502,11434],[1435,2744,6030,8381,9506,11435],[1436,2740,6031,8382,9507,11436],[1437,2741,6032,8383,9508,11437],[1438,2742,6033,8384,9509,11438],[1439,2743,6034,8380,9505,11439],[1440,2746,6039,8389,9514,11440],[1441,2747,6035,8385,9510,11441],[1442,2748,6036,8386,9511,11442],[1443,2749,6037,8387,9512,11443],[1444,2745,6038,8388,9513,11444],[1445,2728,6043,8392,9517,11445],[1446,2729,6044,8393,9518,11446],[1447,2725,6040,8394,9519,11447],[1448,2726,6041,8390,9515,11448],[1449,2727,6042,8391,9516,11449],[1450,2630,6072,8420,9545,11450],[1451,2631,6073,8421,9546,11451],[1452,2632,6074,8422,9547,11452],[1453,2633,6070,8423,9548,11453],[1454,2634,6071,8424,9549,11454],[1455,2637,6051,8403,9528,11455],[1456,2638,6052,8404,9529,11456],[1457,2639,6053,8400,9525,11457],[1458,2635,6054,8401,9526,11458],[1459,2636,6050,8402,9527,11459],[1460,2644,6055,8406,9531,11460],[1461,2640,6056,8407,9532,11461],[1462,2641,6057,8408,9533,11462],[1463,2642,6058,8409,9534,11463],[1464,2643,6059,8405,9530,11464],[1465,2646,6064,8414,9539,11465],[1466,2647,6060,8410,9535,11466],[1467,2648,6061,8411,9536,11467],[1468,2649,6062,8412,9537,11468],[1469,2645,6063,8413,9538,11469],[1470,2628,6068,8417,9542,11470],[1471,2629,6069,8418,9543,11471],[1472,2625,6065,8419,9544,11472],[1473,2626,6066,8415,9540,11473],[1474,2627,6067,8416,9541,11474],[1475,2655,6097,8445,9570,11475],[1476,2656,6098,8446,9571,11476],[1477,2657,6099,8447,9572,11477],[1478,2658,6095,8448,9573,11478],[1479,2659,6096,8449,9574,11479],[1480,2662,6076,8428,9553,11480],[1481,2663,6077,8429,9554,11481],[1482,2664,6078,8425,9550,11482],[1483,2660,6079,8426,9551,11483],[1484,2661,6075,8427,9552,11484],[1485,2669,6080,8431,9556,11485],[1486,2665,6081,8432,9557,11486],[1487,2666,6082,8433,9558,11487],[1488,2667,6083,8434,9559,11488],[1489,2668,6084,8430,9555,11489],[1490,2671,6089,8439,9564,11490],[1491,2672,6085,8435,9560,11491],[1492,2673,6086,8436,9561,11492],[1493,2674,6087,8437,9562,11493],[1494,2670,6088,8438,9563,11494],[1495,2653,6093,8442,9567,11495],[1496,2654,6094,8443,9568,11496],[1497,2650,6090,8444,9569,11497],[1498,2651,6091,8440,9565,11498],[1499,2652,6092,8441,9566,11499],[1500,2254,6875,8913,9095,11500],[1501,2250,6876,8914,9096,11501],[1502,2251,6877,8910,9097,11502],[1503,2252,6878,8911,9098,11503],[1504,2253,6879,8912,9099,11504],[1505,2259,6880,8919,9078,11505],[1506,2255,6881,8915,9079,11506],[1507,2256,6882,8916,9075,11507],[1508,2257,6883,8917,9076,11508],[1509,2258,6884,8918,9077,11509],[1510,2264,6885,8920,9081,11510],[1511,2260,6886,8921,9082,11511],[1512,2261,6887,8922,9083,11512],[1513,2262,6888,8923,9084,11513],[1514,2263,6889,8924,9080,11514],[1515,2269,6890,8901,9089,11515],[1516,2265,6891,8902,9085,11516],[1517,2266,6892,8903,9086,11517],[1518,2267,6893,8904,9087,11518],[1519,2268,6894,8900,9088,11519],[1520,2274,6895,8907,9092,11520],[1521,2270,6896,8908,9093,11521],[1522,2271,6897,8909,9094,11522],[1523,2272,6898,8905,9090,11523],[1524,2273,6899,8906,9091,11524],[1525,2279,6900,8938,9120,11525],[1526,2275,6901,8939,9121,11526],[1527,2276,6902,8935,9122,11527],[1528,2277,6903,8936,9123,11528],[1529,2278,6904,8937,9124,11529],[1530,2284,6905,8944,9103,11530],[1531,2280,6906,8940,9104,11531],[1532,2281,6907,8941,9100,11532],[1533,2282,6908,8942,9101,11533],[1534,2283,6909,8943,9102,11534],[1535,2289,6910,8945,9106,11535],[1536,2285,6911,8946,9107,11536],[1537,2286,6912,8947,9108,11537],[1538,2287,6913,8948,9109,11538],[1539,2288,6914,8949,9105,11539],[1540,2294,6915,8926,9114,11540],[1541,2290,6916,8927,9110,11541],[1542,2291,6917,8928,9111,11542],[1543,2292,6918,8929,9112,11543],[1544,2293,6919,8925,9113,11544],[1545,2299,6920,8932,9117,11545],[1546,2295,6921,8933,9118,11546],[1547,2296,6922,8934,9119,11547],[1548,2297,6923,8930,9115,11548],[1549,2298,6924,8931,9116,11549],[1550,2304,6925,8963,9020,11550],[1551,2300,6926,8964,9021,11551],[1552,2301,6927,8960,9022,11552],[1553,2302,6928,8961,9023,11553],[1554,2303,6929,8962,9024,11554],[1555,2309,6930,8969,9003,11555],[1556,2305,6931,8965,9004,11556],[1557,2306,6932,8966,9000,11557],[1558,2307,6933,8967,9001,11558],[1559,2308,6934,8968,9002,11559],[1560,2314,6935,8970,9006,11560],[1561,2310,6936,8971,9007,11561],[1562,2311,6937,8972,9008,11562],[1563,2312,6938,8973,9009,11563],[1564,2313,6939,8974,9005,11564],[1565,2319,6940,8951,9014,11565],[1566,2315,6941,8952,9010,11566],[1567,2316,6942,8953,9011,11567],[1568,2317,6943,8954,9012,11568],[1569,2318,6944,8950,9013,11569],[1570,2324,6945,8957,9017,11570],[1571,2320,6946,8958,9018,11571],[1572,2321,6947,8959,9019,11572],[1573,2322,6948,8955,9015,11573],[1574,2323,6949,8956,9016,11574],[1575,2329,6950,8988,9045,11575],[1576,2325,6951,8989,9046,11576],[1577,2326,6952,8985,9047,11577],[1578,2327,6953,8986,9048,11578],[1579,2328,6954,8987,9049,11579],[1580,2334,6955,8994,9028,11580],[1581,2330,6956,8990,9029,11581],[1582,2331,6957,8991,9025,11582],[1583,2332,6958,8992,9026,11583],[1584,2333,6959,8993,9027,11584],[1585,2339,6960,8995,9031,11585],[1586,2335,6961,8996,9032,11586],[1587,2336,6962,8997,9033,11587],[1588,2337,6963,8998,9034,11588],[1589,2338,6964,8999,9030,11589],[1590,2344,6965,8976,9039,11590],[1591,2340,6966,8977,9035,11591],[1592,2341,6967,8978,9036,11592],[1593,2342,6968,8979,9037,11593],[1594,2343,6969,8975,9038,11594],[1595,2349,6970,8982,9042,11595],[1596,2345,6971,8983,9043,11596],[1597,2346,6972,8984,9044,11597],[1598,2347,6973,8980,9040,11598],[1599,2348,6974,8981,9041,11599],[1600,2354,6975,8888,9070,11600],[1601,2350,6976,8889,9071,11601],[1602,2351,6977,8885,9072,11602],[1603,2352,6978,8886,9073,11603],[1604,2353,6979,8887,9074,11604],[1605,2359,6980,8894,9053,11605],[1606,2355,6981,8890,9054,11606],[1607,2356,6982,8891,9050,11607],[1608,2357,6983,8892,9051,11608],[1609,2358,6984,8893,9052,11609],[1610,2364,6985,8895,9056,11610],[1611,2360,6986,8896,9057,11611],[1612,2361,6987,8897,9058,11612],[1613,2362,6988,8898,9059,11613],[1614,2363,6989,8899,9055,11614],[1615,2369,6990,8876,9064,11615],[1616,2365,6991,8877,9060,11616],[1617,2366,6992,8878,9061,11617],[1618,2367,6993,8879,9062,11618],[1619,2368,6994,8875,9063,11619],[1620,2374,6995,8882,9067,11620],[1621,2370,6996,8883,9068,11621],[1622,2371,6997,8884,9069,11622],[1623,2372,6998,8880,9065,11623],[1624,2373,6999,8881,9066,11624],[1625,2443,6759,8825,9134,11625],[1626,2444,6755,8826,9130,11626],[1627,2440,6756,8827,9131,11627],[1628,2441,6757,8828,9132,11628],[1629,2442,6758,8829,9133,11629],[1630,2445,6764,8833,9139,11630],[1631,2446,6760,8834,9135,11631],[1632,2447,6761,8830,9136,11632],[1633,2448,6762,8831,9137,11633],[1634,2449,6763,8832,9138,11634],[1635,2427,6769,8836,9144,11635],[1636,2428,6765,8837,9140,11636],[1637,2429,6766,8838,9141,11637],[1638,2425,6767,8839,9142,11638],[1639,2426,6768,8835,9143,11639],[1640,2434,6774,8844,9149,11640],[1641,2430,6770,8840,9145,11641],[1642,2431,6771,8841,9146,11642],[1643,2432,6772,8842,9147,11643],[1644,2433,6773,8843,9148,11644],[1645,2436,6754,8847,9129,11645],[1646,2437,6750,8848,9125,11646],[1647,2438,6751,8849,9126,11647],[1648,2439,6752,8845,9127,11648],[1649,2435,6753,8846,9128,11649],[1650,2468,6784,8850,9159,11650],[1651,2469,6780,8851,9155,11651],[1652,2465,6781,8852,9156,11652],[1653,2466,6782,8853,9157,11653],[1654,2467,6783,8854,9158,11654],[1655,2470,6789,8858,9164,11655],[1656,2471,6785,8859,9160,11656],[1657,2472,6786,8855,9161,11657],[1658,2473,6787,8856,9162,11658],[1659,2474,6788,8857,9163,11659],[1660,2452,6794,8861,9169,11660],[1661,2453,6790,8862,9165,11661],[1662,2454,6791,8863,9166,11662],[1663,2450,6792,8864,9167,11663],[1664,2451,6793,8860,9168,11664],[1665,2459,6799,8869,9174,11665],[1666,2455,6795,8865,9170,11666],[1667,2456,6796,8866,9171,11667],[1668,2457,6797,8867,9172,11668],[1669,2458,6798,8868,9173,11669],[1670,2461,6779,8872,9154,11670],[1671,2462,6775,8873,9150,11671],[1672,2463,6776,8874,9151,11672],[1673,2464,6777,8870,9152,11673],[1674,2460,6778,8871,9153,11674],[1675,2493,6809,8750,9184,11675],[1676,2494,6805,8751,9180,11676],[1677,2490,6806,8752,9181,11677],[1678,2491,6807,8753,9182,11678],[1679,2492,6808,8754,9183,11679],[1680,2495,6814,8758,9189,11680],[1681,2496,6810,8759,9185,11681],[1682,2497,6811,8755,9186,11682],[1683,2498,6812,8756,9187,11683],[1684,2499,6813,8757,9188,11684],[1685,2477,6819,8761,9194,11685],[1686,2478,6815,8762,9190,11686],[1687,2479,6816,8763,9191,11687],[1688,2475,6817,8764,9192,11688],[1689,2476,6818,8760,9193,11689],[1690,2484,6824,8769,9199,11690],[1691,2480,6820,8765,9195,11691],[1692,2481,6821,8766,9196,11692],[1693,2482,6822,8767,9197,11693],[1694,2483,6823,8768,9198,11694],[1695,2486,6804,8772,9179,11695],[1696,2487,6800,8773,9175,11696],[1697,2488,6801,8774,9176,11697],[1698,2489,6802,8770,9177,11698],[1699,2485,6803,8771,9178,11699],[1700,2393,6834,8775,9209,11700],[1701,2394,6830,8776,9205,11701],[1702,2390,6831,8777,9206,11702],[1703,2391,6832,8778,9207,11703],[1704,2392,6833,8779,9208,11704],[1705,2395,6839,8783,9214,11705],[1706,2396,6835,8784,9210,11706],[1707,2397,6836,8780,9211,11707],[1708,2398,6837,8781,9212,11708],[1709,2399,6838,8782,9213,11709],[1710,2377,6844,8786,9219,11710],[1711,2378,6840,8787,9215,11711],[1712,2379,6841,8788,9216,11712],[1713,2375,6842,8789,9217,11713],[1714,2376,6843,8785,9218,11714],[1715,2384,6849,8794,9224,11715],[1716,2380,6845,8790,9220,11716],[1717,2381,6846,8791,9221,11717],[1718,2382,6847,8792,9222,11718],[1719,2383,6848,8793,9223,11719],[1720,2386,6829,8797,9204,11720],[1721,2387,6825,8798,9200,11721],[1722,2388,6826,8799,9201,11722],[1723,2389,6827,8795,9202,11723],[1724,2385,6828,8796,9203,11724],[1725,2418,6859,8800,9234,11725],[1726,2419,6855,8801,9230,11726],[1727,2415,6856,8802,9231,11727],[1728,2416,6857,8803,9232,11728],[1729,2417,6858,8804,9233,11729],[1730,2420,6864,8808,9239,11730],[1731,2421,6860,8809,9235,11731],[1732,2422,6861,8805,9236,11732],[1733,2423,6862,8806,9237,11733],[1734,2424,6863,8807,9238,11734],[1735,2402,6869,8811,9244,11735],[1736,2403,6865,8812,9240,11736],[1737,2404,6866,8813,9241,11737],[1738,2400,6867,8814,9242,11738],[1739,2401,6868,8810,9243,11739],[1740,2409,6874,8819,9249,11740],[1741,2405,6870,8815,9245,11741],[1742,2406,6871,8816,9246,11742],[1743,2407,6872,8817,9247,11743],[1744,2408,6873,8818,9248,11744],[1745,2411,6854,8822,9229,11745],[1746,2412,6850,8823,9225,11746],[1747,2413,6851,8824,9226,11747],[1748,2414,6852,8820,9227,11748],[1749,2410,6853,8821,9228,11749],[1750,2093,6743,8567,9380,11750],[1751,2094,6744,8568,9381,11751],[1752,2090,6740,8569,9382,11752],[1753,2091,6741,8565,9383,11753],[1754,2092,6742,8566,9384,11754],[1755,2096,6747,8574,9385,11755],[1756,2097,6748,8570,9386,11756],[1757,2098,6749,8571,9387,11757],[1758,2099,6745,8572,9388,11758],[1759,2095,6746,8573,9389,11759],[1760,2079,6726,8551,9390,11760],[1761,2075,6727,8552,9391,11761],[1762,2076,6728,8553,9392,11762],[1763,2077,6729,8554,9393,11763],[1764,2078,6725,8550,9394,11764],[1765,2082,6730,8558,9395,11765],[1766,2083,6731,8559,9396,11766],[1767,2084,6732,8555,9397,11767],[1768,2080,6733,8556,9398,11768],[1769,2081,6734,8557,9399,11769],[1770,2085,6739,8560,9375,11770],[1771,2086,6735,8561,9376,11771],[1772,2087,6736,8562,9377,11772],[1773,2088,6737,8563,9378,11773],[1774,2089,6738,8564,9379,11774],[1775,2118,6643,8592,9405,11775],[1776,2119,6644,8593,9406,11776],[1777,2115,6640,8594,9407,11777],[1778,2116,6641,8590,9408,11778],[1779,2117,6642,8591,9409,11779],[1780,2121,6647,8599,9410,11780],[1781,2122,6648,8595,9411,11781],[1782,2123,6649,8596,9412,11782],[1783,2124,6645,8597,9413,11783],[1784,2120,6646,8598,9414,11784],[1785,2104,6626,8576,9415,11785],[1786,2100,6627,8577,9416,11786],[1787,2101,6628,8578,9417,11787],[1788,2102,6629,8579,9418,11788],[1789,2103,6625,8575,9419,11789],[1790,2107,6630,8583,9420,11790],[1791,2108,6631,8584,9421,11791],[1792,2109,6632,8580,9422,11792],[1793,2105,6633,8581,9423,11793],[1794,2106,6634,8582,9424,11794],[1795,2110,6639,8585,9400,11795],[1796,2111,6635,8586,9401,11796],[1797,2112,6636,8587,9402,11797],[1798,2113,6637,8588,9403,11798],[1799,2114,6638,8589,9404,11799],[1800,2018,6668,8617,9430,11800],[1801,2019,6669,8618,9431,11801],[1802,2015,6665,8619,9432,11802],[1803,2016,6666,8615,9433,11803],[1804,2017,6667,8616,9434,11804],[1805,2021,6672,8624,9435,11805],[1806,2022,6673,8620,9436,11806],[1807,2023,6674,8621,9437,11807],[1808,2024,6670,8622,9438,11808],[1809,2020,6671,8623,9439,11809],[1810,2004,6651,8601,9440,11810],[1811,2000,6652,8602,9441,11811],[1812,2001,6653,8603,9442,11812],[1813,2002,6654,8604,9443,11813],[1814,2003,6650,8600,9444,11814],[1815,2007,6655,8608,9445,11815],[1816,2008,6656,8609,9446,11816],[1817,2009,6657,8605,9447,11817],[1818,2005,6658,8606,9448,11818],[1819,2006,6659,8607,9449,11819],[1820,2010,6664,8610,9425,11820],[1821,2011,6660,8611,9426,11821],[1822,2012,6661,8612,9427,11822],[1823,2013,6662,8613,9428,11823],[1824,2014,6663,8614,9429,11824],[1825,2043,6693,8517,9455,11825],[1826,2044,6694,8518,9456,11826],[1827,2040,6690,8519,9457,11827],[1828,2041,6691,8515,9458,11828],[1829,2042,6692,8516,9459,11829],[1830,2046,6697,8524,9460,11830],[1831,2047,6698,8520,9461,11831],[1832,2048,6699,8521,9462,11832],[1833,2049,6695,8522,9463,11833],[1834,2045,6696,8523,9464,11834],[1835,2029,6676,8501,9465,11835],[1836,2025,6677,8502,9466,11836],[1837,2026,6678,8503,9467,11837],[1838,2027,6679,8504,9468,11838],[1839,2028,6675,8500,9469,11839],[1840,2032,6680,8508,9470,11840],[1841,2033,6681,8509,9471,11841],[1842,2034,6682,8505,9472,11842],[1843,2030,6683,8506,9473,11843],[1844,2031,6684,8507,9474,11844],[1845,2035,6689,8510,9450,11845],[1846,2036,6685,8511,9451,11846],[1847,2037,6686,8512,9452,11847],[1848,2038,6687,8513,9453,11848],[1849,2039,6688,8514,9454,11849],[1850,2068,6718,8542,9480,11850],[1851,2069,6719,8543,9481,11851],[1852,2065,6715,8544,9482,11852],[1853,2066,6716,8540,9483,11853],[1854,2067,6717,8541,9484,11854],[1855,2071,6722,8549,9485,11855],[1856,2072,6723,8545,9486,11856],[1857,2073,6724,8546,9487,11857],[1858,2074,6720,8547,9488,11858],[1859,2070,6721,8548,9489,11859],[1860,2054,6701,8526,9490,11860],[1861,2050,6702,8527,9491,11861],[1862,2051,6703,8528,9492,11862],[1863,2052,6704,8529,9493,11863],[1864,2053,6700,8525,9494,11864],[1865,2057,6705,8533,9495,11865],[1866,2058,6706,8534,9496,11866],[1867,2059,6707,8530,9497,11867],[1868,2055,6708,8531,9498,11868],[1869,2056,6709,8532,9499,11869],[1870,2060,6714,8535,9475,11870],[1871,2061,6710,8536,9476,11871],[1872,2062,6711,8537,9477,11872],[1873,2063,6712,8538,9478,11873],[1874,2064,6713,8539,9479,11874],[1875,2154,6622,8688,9255,11875],[1876,2150,6623,8689,9256,11876],[1877,2151,6624,8685,9257,11877],[1878,2152,6620,8686,9258,11878],[1879,2153,6621,8687,9259,11879],[1880,2155,6601,8690,9260,11880],[1881,2156,6602,8691,9261,11881],[1882,2157,6603,8692,9262,11882],[1883,2158,6604,8693,9263,11883],[1884,2159,6600,8694,9264,11884],[1885,2161,6605,8697,9265,11885],[1886,2162,6606,8698,9266,11886],[1887,2163,6607,8699,9267,11887],[1888,2164,6608,8695,9268,11888],[1889,2160,6609,8696,9269,11889],[1890,2167,6614,8679,9270,11890],[1891,2168,6610,8675,9271,11891],[1892,2169,6611,8676,9272,11892],[1893,2165,6612,8677,9273,11893],[1894,2166,6613,8678,9274,11894],[1895,2173,6618,8681,9250,11895],[1896,2174,6619,8682,9251,11896],[1897,2170,6615,8683,9252,11897],[1898,2171,6616,8684,9253,11898],[1899,2172,6617,8680,9254,11899],[1900,2179,6522,8713,9280,11900],[1901,2175,6523,8714,9281,11901],[1902,2176,6524,8710,9282,11902],[1903,2177,6520,8711,9283,11903],[1904,2178,6521,8712,9284,11904],[1905,2180,6501,8715,9285,11905],[1906,2181,6502,8716,9286,11906],[1907,2182,6503,8717,9287,11907],[1908,2183,6504,8718,9288,11908],[1909,2184,6500,8719,9289,11909],[1910,2186,6505,8722,9290,11910],[1911,2187,6506,8723,9291,11911],[1912,2188,6507,8724,9292,11912],[1913,2189,6508,8720,9293,11913],[1914,2185,6509,8721,9294,11914],[1915,2192,6514,8704,9295,11915],[1916,2193,6510,8700,9296,11916],[1917,2194,6511,8701,9297,11917],[1918,2190,6512,8702,9298,11918],[1919,2191,6513,8703,9299,11919],[1920,2198,6518,8706,9275,11920],[1921,2199,6519,8707,9276,11921],[1922,2195,6515,8708,9277,11922],[1923,2196,6516,8709,9278,11923],[1924,2197,6517,8705,9279,11924],[1925,2204,6547,8738,9305,11925],[1926,2200,6548,8739,9306,11926],[1927,2201,6549,8735,9307,11927],[1928,2202,6545,8736,9308,11928],[1929,2203,6546,8737,9309,11929],[1930,2205,6526,8740,9310,11930],[1931,2206,6527,8741,9311,11931],[1932,2207,6528,8742,9312,11932],[1933,2208,6529,8743,9313,11933],[1934,2209,6525,8744,9314,11934],[1935,2211,6530,8747,9315,11935],[1936,2212,6531,8748,9316,11936],[1937,2213,6532,8749,9317,11937],[1938,2214,6533,8745,9318,11938],[1939,2210,6534,8746,9319,11939],[1940,2217,6539,8729,9320,11940],[1941,2218,6535,8725,9321,11941],[1942,2219,6536,8726,9322,11942],[1943,2215,6537,8727,9323,11943],[1944,2216,6538,8728,9324,11944],[1945,2223,6543,8731,9300,11945],[1946,2224,6544,8732,9301,11946],[1947,2220,6540,8733,9302,11947],[1948,2221,6541,8734,9303,11948],[1949,2222,6542,8730,9304,11949],[1950,2229,6572,8638,9330,11950],[1951,2225,6573,8639,9331,11951],[1952,2226,6574,8635,9332,11952],[1953,2227,6570,8636,9333,11953],[1954,2228,6571,8637,9334,11954],[1955,2230,6551,8640,9335,11955],[1956,2231,6552,8641,9336,11956],[1957,2232,6553,8642,9337,11957],[1958,2233,6554,8643,9338,11958],[1959,2234,6550,8644,9339,11959],[1960,2236,6555,8647,9340,11960],[1961,2237,6556,8648,9341,11961],[1962,2238,6557,8649,9342,11962],[1963,2239,6558,8645,9343,11963],[1964,2235,6559,8646,9344,11964],[1965,2242,6564,8629,9345,11965],[1966,2243,6560,8625,9346,11966],[1967,2244,6561,8626,9347,11967],[1968,2240,6562,8627,9348,11968],[1969,2241,6563,8628,9349,11969],[1970,2248,6568,8631,9325,11970],[1971,2249,6569,8632,9326,11971],[1972,2245,6565,8633,9327,11972],[1973,2246,6566,8634,9328,11973],[1974,2247,6567,8630,9329,11974],[1975,2129,6597,8663,9355,11975],[1976,2125,6598,8664,9356,11976],[1977,2126,6599,8660,9357,11977],[1978,2127,6595,8661,9358,11978],[1979,2128,6596,8662,9359,11979],[1980,2130,6576,8665,9360,11980],[1981,2131,6577,8666,9361,11981],[1982,2132,6578,8667,9362,11982],[1983,2133,6579,8668,9363,11983],[1984,2134,6575,8669,9364,11984],[1985,2136,6580,8672,9365,11985],[1986,2137,6581,8673,9366,11986],[1987,2138,6582,8674,9367,11987],[1988,2139,6583,8670,9368,11988],[1989,2135,6584,8671,9369,11989],[1990,2142,6589,8654,9370,11990],[1991,2143,6585,8650,9371,11991],[1992,2144,6586,8651,9372,11992],[1993,2140,6587,8652,9373,11993],[1994,2141,6588,8653,9374,11994],[1995,2148,6593,8656,9350,11995],[1996,2149,6594,8657,9351,11996],[1997,2145,6590,8658,9352,11997],[1998,2146,6591,8659,9353,11998],[1999,2147,6592,8655,9354,11999],[3000,4000,7322,8272,10772,11111],[3001,4001,7323,8273,10773,11112],[3002,4002,7324,8274,10774,11113],[3003,4003,7320,8270,10770,11114],[3004,4004,7321,8271,10771,11110],[3005,4005,7304,8252,10752,11115],[3006,4006,7300,8253,10753,11116],[3007,4007,7301,8254,10754,11117],[3008,4008,7302,8250,10750,11118],[3009,4009,7303,8251,10751,11119],[3010,4010,7306,8257,10757,11124],[3011,4011,7307,8258,10758,11120],[3012,4012,7308,8259,10759,11121],[3013,4013,7309,8255,10755,11122],[3014,4014,7305,8256,10756,11123],[3015,4015,7313,8262,10762,11103],[3016,4016,7314,8263,10763,11104],[3017,4017,7310,8264,10764,11100],[3018,4018,7311,8260,10760,11101],[3019,4019,7312,8261,10761,11102],[3020,4020,7315,8267,10767,11107],[3021,4021,7316,8268,10768,11108],[3022,4022,7317,8269,10769,11109],[3023,4023,7318,8265,10765,11105],[3024,4024,7319,8266,10766,11106],[3025,4025,7347,8297,10797,11011],[3026,4026,7348,8298,10798,11012],[3027,4027,7349,8299,10799,11013],[3028,4028,7345,8295,10795,11014],[3029,4029,7346,8296,10796,11010],[3030,4030,7329,8277,10777,11015],[3031,4031,7325,8278,10778,11016],[3032,4032,7326,8279,10779,11017],[3033,4033,7327,8275,10775,11018],[3034,4034,7328,8276,10776,11019],[3035,4035,7331,8282,10782,11024],[3036,4036,7332,8283,10783,11020],[3037,4037,7333,8284,10784,11021],[3038,4038,7334,8280,10780,11022],[3039,4039,7330,8281,10781,11023],[3040,4040,7338,8287,10787,11003],[3041,4041,7339,8288,10788,11004],[3042,4042,7335,8289,10789,11000],[3043,4043,7336,8285,10785,11001],[3044,4044,7337,8286,10786,11002],[3045,4045,7340,8292,10792,11007],[3046,4046,7341,8293,10793,11008],[3047,4047,7342,8294,10794,11009],[3048,4048,7343,8290,10790,11005],[3049,4049,7344,8291,10791,11006],[3050,4050,7372,8322,10822,11036],[3051,4051,7373,8323,10823,11037],[3052,4052,7374,8324,10824,11038],[3053,4053,7370,8320,10820,11039],[3054,4054,7371,8321,10821,11035],[3055,4055,7354,8302,10802,11040],[3056,4056,7350,8303,10803,11041],[3057,4057,7351,8304,10804,11042],[3058,4058,7352,8300,10800,11043],[3059,4059,7353,8301,10801,11044],[3060,4060,7356,8307,10807,11049],[3061,4061,7357,8308,10808,11045],[3062,4062,7358,8309,10809,11046],[3063,4063,7359,8305,10805,11047],[3064,4064,7355,8306,10806,11048],[3065,4065,7363,8312,10812,11028],[3066,4066,7364,8313,10813,11029],[3067,4067,7360,8314,10814,11025],[3068,4068,7361,8310,10810,11026],[3069,4069,7362,8311,10811,11027],[3070,4070,7365,8317,10817,11032],[3071,4071,7366,8318,10818,11033],[3072,4072,7367,8319,10819,11034],[3073,4073,7368,8315,10815,11030],[3074,4074,7369,8316,10816,11031],[3075,4075,7272,8347,10847,11061],[3076,4076,7273,8348,10848,11062],[3077,4077,7274,8349,10849,11063],[3078,4078,7270,8345,10845,11064],[3079,4079,7271,8346,10846,11060],[3080,4080,7254,8327,10827,11065],[3081,4081,7250,8328,10828,11066],[3082,4082,7251,8329,10829,11067],[3083,4083,7252,8325,10825,11068],[3084,4084,7253,8326,10826,11069],[3085,4085,7256,8332,10832,11074],[3086,4086,7257,8333,10833,11070],[3087,4087,7258,8334,10834,11071],[3088,4088,7259,8330,10830,11072],[3089,4089,7255,8331,10831,11073],[3090,4090,7263,8337,10837,11053],[3091,4091,7264,8338,10838,11054],[3092,4092,7260,8339,10839,11050],[3093,4093,7261,8335,10835,11051],[3094,4094,7262,8336,10836,11052],[3095,4095,7265,8342,10842,11057],[3096,4096,7266,8343,10843,11058],[3097,4097,7267,8344,10844,11059],[3098,4098,7268,8340,10840,11055],[3099,4099,7269,8341,10841,11056],[3100,4100,7297,8372,10872,11086],[3101,4101,7298,8373,10873,11087],[3102,4102,7299,8374,10874,11088],[3103,4103,7295,8370,10870,11089],[3104,4104,7296,8371,10871,11085],[3105,4105,7279,8352,10852,11090],[3106,4106,7275,8353,10853,11091],[3107,4107,7276,8354,10854,11092],[3108,4108,7277,8350,10850,11093],[3109,4109,7278,8351,10851,11094],[3110,4110,7281,8357,10857,11099],[3111,4111,7282,8358,10858,11095],[3112,4112,7283,8359,10859,11096],[3113,4113,7284,8355,10855,11097],[3114,4114,7280,8356,10856,11098],[3115,4115,7288,8362,10862,11078],[3116,4116,7289,8363,10863,11079],[3117,4117,7285,8364,10864,11075],[3118,4118,7286,8360,10860,11076],[3119,4119,7287,8361,10861,11077],[3120,4120,7290,8367,10867,11082],[3121,4121,7291,8368,10868,11083],[3122,4122,7292,8369,10869,11084],[3123,4123,7293,8365,10865,11080],[3124,4124,7294,8366,10866,11081],[3125,4125,7489,8378,10878,11237],[3126,4126,7485,8379,10879,11238],[3127,4127,7486,8375,10875,11239],[3128,4128,7487,8376,10876,11235],[3129,4129,7488,8377,10877,11236],[3130,4130,7493,8383,10883,11241],[3131,4131,7494,8384,10884,11242],[3132,4132,7490,8380,10880,11243],[3133,4133,7491,8381,10881,11244],[3134,4134,7492,8382,10882,11240],[3135,4135,7497,8388,10888,11245],[3136,4136,7498,8389,10889,11246],[3137,4137,7499,8385,10885,11247],[3138,4138,7495,8386,10886,11248],[3139,4139,7496,8387,10887,11249],[3140,4140,7476,8393,10893,11229],[3141,4141,7477,8394,10894,11225],[3142,4142,7478,8390,10890,11226],[3143,4143,7479,8391,10891,11227],[3144,4144,7475,8392,10892,11228],[3145,4145,7480,8398,10898,11233],[3146,4146,7481,8399,10899,11234],[3147,4147,7482,8395,10895,11230],[3148,4148,7483,8396,10896,11231],[3149,4149,7484,8397,10897,11232],[3150,4150,7389,8403,10903,11137],[3151,4151,7385,8404,10904,11138],[3152,4152,7386,8400,10900,11139],[3153,4153,7387,8401,10901,11135],[3154,4154,7388,8402,10902,11136],[3155,4155,7393,8408,10908,11141],[3156,4156,7394,8409,10909,11142],[3157,4157,7390,8405,10905,11143],[3158,4158,7391,8406,10906,11144],[3159,4159,7392,8407,10907,11140],[3160,4160,7397,8413,10913,11145],[3161,4161,7398,8414,10914,11146],[3162,4162,7399,8410,10910,11147],[3163,4163,7395,8411,10911,11148],[3164,4164,7396,8412,10912,11149],[3165,4165,7376,8418,10918,11129],[3166,4166,7377,8419,10919,11125],[3167,4167,7378,8415,10915,11126],[3168,4168,7379,8416,10916,11127],[3169,4169,7375,8417,10917,11128],[3170,4170,7380,8423,10923,11133],[3171,4171,7381,8424,10924,11134],[3172,4172,7382,8420,10920,11130],[3173,4173,7383,8421,10921,11131],[3174,4174,7384,8422,10922,11132],[3175,4175,7414,8428,10928,11162],[3176,4176,7410,8429,10929,11163],[3177,4177,7411,8425,10925,11164],[3178,4178,7412,8426,10926,11160],[3179,4179,7413,8427,10927,11161],[3180,4180,7418,8433,10933,11166],[3181,4181,7419,8434,10934,11167],[3182,4182,7415,8430,10930,11168],[3183,4183,7416,8431,10931,11169],[3184,4184,7417,8432,10932,11165],[3185,4185,7422,8438,10938,11170],[3186,4186,7423,8439,10939,11171],[3187,4187,7424,8435,10935,11172],[3188,4188,7420,8436,10936,11173],[3189,4189,7421,8437,10937,11174],[3190,4190,7401,8443,10943,11154],[3191,4191,7402,8444,10944,11150],[3192,4192,7403,8440,10940,11151],[3193,4193,7404,8441,10941,11152],[3194,4194,7400,8442,10942,11153],[3195,4195,7405,8448,10948,11158],[3196,4196,7406,8449,10949,11159],[3197,4197,7407,8445,10945,11155],[3198,4198,7408,8446,10946,11156],[3199,4199,7409,8447,10947,11157],[3200,4200,7439,8453,10953,11187],[3201,4201,7435,8454,10954,11188],[3202,4202,7436,8450,10950,11189],[3203,4203,7437,8451,10951,11185],[3204,4204,7438,8452,10952,11186],[3205,4205,7443,8458,10958,11191],[3206,4206,7444,8459,10959,11192],[3207,4207,7440,8455,10955,11193],[3208,4208,7441,8456,10956,11194],[3209,4209,7442,8457,10957,11190],[3210,4210,7447,8463,10963,11195],[3211,4211,7448,8464,10964,11196],[3212,4212,7449,8460,10960,11197],[3213,4213,7445,8461,10961,11198],[3214,4214,7446,8462,10962,11199],[3215,4215,7426,8468,10968,11179],[3216,4216,7427,8469,10969,11175],[3217,4217,7428,8465,10965,11176],[3218,4218,7429,8466,10966,11177],[3219,4219,7425,8467,10967,11178],[3220,4220,7430,8473,10973,11183],[3221,4221,7431,8474,10974,11184],[3222,4222,7432,8470,10970,11180],[3223,4223,7433,8471,10971,11181],[3224,4224,7434,8472,10972,11182],[3225,4225,7464,8478,10978,11212],[3226,4226,7460,8479,10979,11213],[3227,4227,7461,8475,10975,11214],[3228,4228,7462,8476,10976,11210],[3229,4229,7463,8477,10977,11211],[3230,4230,7468,8483,10983,11216],[3231,4231,7469,8484,10984,11217],[3232,4232,7465,8480,10980,11218],[3233,4233,7466,8481,10981,11219],[3234,4234,7467,8482,10982,11215],[3235,4235,7472,8488,10988,11220],[3236,4236,7473,8489,10989,11221],[3237,4237,7474,8485,10985,11222],[3238,4238,7470,8486,10986,11223],[3239,4239,7471,8487,10987,11224],[3240,4240,7451,8493,10993,11204],[3241,4241,7452,8494,10994,11200],[3242,4242,7453,8490,10990,11201],[3243,4243,7454,8491,10991,11202],[3244,4244,7450,8492,10992,11203],[3245,4245,7455,8498,10998,11208],[3246,4246,7456,8499,10999,11209],[3247,4247,7457,8495,10995,11205],[3248,4248,7458,8496,10996,11206],[3249,4249,7459,8497,10997,11207],[3250,4250,7053,8191,10691,11316],[3251,4251,7054,8192,10692,11317],[3252,4252,7050,8193,10693,11318],[3253,4253,7051,8194,10694,11319],[3254,4254,7052,8190,10690,11315],[3255,4255,7055,8198,10698,11323],[3256,4256,7056,8199,10699,11324],[3257,4257,7057,8195,10695,11320],[3258,4258,7058,8196,10696,11321],[3259,4259,7059,8197,10697,11322],[3260,4260,7062,8175,10675,11300],[3261,4261,7063,8176,10676,11301],[3262,4262,7064,8177,10677,11302],[3263,4263,7060,8178,10678,11303],[3264,4264,7061,8179,10679,11304],[3265,4265,7069,8182,10682,11307],[3266,4266,7065,8183,10683,11308],[3267,4267,7066,8184,10684,11309],[3268,4268,7067,8180,10680,11305],[3269,4269,7068,8181,10681,11306],[3270,4270,7071,8189,10689,11314],[3271,4271,7072,8185,10685,11310],[3272,4272,7073,8186,10686,11311],[3273,4273,7074,8187,10687,11312],[3274,4274,7070,8188,10688,11313],[3275,4275,7078,8216,10716,11341],[3276,4276,7079,8217,10717,11342],[3277,4277,7075,8218,10718,11343],[3278,4278,7076,8219,10719,11344],[3279,4279,7077,8215,10715,11340],[3280,4280,7080,8223,10723,11348],[3281,4281,7081,8224,10724,11349],[3282,4282,7082,8220,10720,11345],[3283,4283,7083,8221,10721,11346],[3284,4284,7084,8222,10722,11347],[3285,4285,7087,8200,10700,11325],[3286,4286,7088,8201,10701,11326],[3287,4287,7089,8202,10702,11327],[3288,4288,7085,8203,10703,11328],[3289,4289,7086,8204,10704,11329],[3290,4290,7094,8207,10707,11332],[3291,4291,7090,8208,10708,11333],[3292,4292,7091,8209,10709,11334],[3293,4293,7092,8205,10705,11330],[3294,4294,7093,8206,10706,11331],[3295,4295,7096,8214,10714,11339],[3296,4296,7097,8210,10710,11335],[3297,4297,7098,8211,10711,11336],[3298,4298,7099,8212,10712,11337],[3299,4299,7095,8213,10713,11338],[3300,4300,7103,8241,10741,11366],[3301,4301,7104,8242,10742,11367],[3302,4302,7100,8243,10743,11368],[3303,4303,7101,8244,10744,11369],[3304,4304,7102,8240,10740,11365],[3305,4305,7105,8248,10748,11373],[3306,4306,7106,8249,10749,11374],[3307,4307,7107,8245,10745,11370],[3308,4308,7108,8246,10746,11371],[3309,4309,7109,8247,10747,11372],[3310,4310,7112,8225,10725,11350],[3311,4311,7113,8226,10726,11351],[3312,4312,7114,8227,10727,11352],[3313,4313,7110,8228,10728,11353],[3314,4314,7111,8229,10729,11354],[3315,4315,7119,8232,10732,11357],[3316,4316,7115,8233,10733,11358],[3317,4317,7116,8234,10734,11359],[3318,4318,7117,8230,10730,11355],[3319,4319,7118,8231,10731,11356],[3320,4320,7121,8239,10739,11364],[3321,4321,7122,8235,10735,11360],[3322,4322,7123,8236,10736,11361],[3323,4323,7124,8237,10737,11362],[3324,4324,7120,8238,10738,11363],[3325,4325,7003,8141,10641,11266],[3326,4326,7004,8142,10642,11267],[3327,4327,7000,8143,10643,11268],[3328,4328,7001,8144,10644,11269],[3329,4329,7002,8140,10640,11265],[3330,4330,7005,8148,10648,11273],[3331,4331,7006,8149,10649,11274],[3332,4332,7007,8145,10645,11270],[3333,4333,7008,8146,10646,11271],[3334,4334,7009,8147,10647,11272],[3335,4335,7012,8125,10625,11250],[3336,4336,7013,8126,10626,11251],[3337,4337,7014,8127,10627,11252],[3338,4338,7010,8128,10628,11253],[3339,4339,7011,8129,10629,11254],[3340,4340,7019,8132,10632,11257],[3341,4341,7015,8133,10633,11258],[3342,4342,7016,8134,10634,11259],[3343,4343,7017,8130,10630,11255],[3344,4344,7018,8131,10631,11256],[3345,4345,7021,8139,10639,11264],[3346,4346,7022,8135,10635,11260],[3347,4347,7023,8136,10636,11261],[3348,4348,7024,8137,10637,11262],[3349,4349,7020,8138,10638,11263],[3350,4350,7028,8166,10666,11291],[3351,4351,7029,8167,10667,11292],[3352,4352,7025,8168,10668,11293],[3353,4353,7026,8169,10669,11294],[3354,4354,7027,8165,10665,11290],[3355,4355,7030,8173,10673,11298],[3356,4356,7031,8174,10674,11299],[3357,4357,7032,8170,10670,11295],[3358,4358,7033,8171,10671,11296],[3359,4359,7034,8172,10672,11297],[3360,4360,7037,8150,10650,11275],[3361,4361,7038,8151,10651,11276],[3362,4362,7039,8152,10652,11277],[3363,4363,7035,8153,10653,11278],[3364,4364,7036,8154,10654,11279],[3365,4365,7044,8157,10657,11282],[3366,4366,7040,8158,10658,11283],[3367,4367,7041,8159,10659,11284],[3368,4368,7042,8155,10655,11280],[3369,4369,7043,8156,10656,11281],[3370,4370,7046,8164,10664,11289],[3371,4371,7047,8160,10660,11285],[3372,4372,7048,8161,10661,11286],[3373,4373,7049,8162,10662,11287],[3374,4374,7045,8163,10663,11288],[3375,4375,7138,8011,10511,11442],[3376,4376,7139,8012,10512,11443],[3377,4377,7135,8013,10513,11444],[3378,4378,7136,8014,10514,11440],[3379,4379,7137,8010,10510,11441],[3380,4380,7143,8016,10516,11449],[3381,4381,7144,8017,10517,11445],[3382,4382,7140,8018,10518,11446],[3383,4383,7141,8019,10519,11447],[3384,4384,7142,8015,10515,11448],[3385,4385,7148,8021,10521,11426],[3386,4386,7149,8022,10522,11427],[3387,4387,7145,8023,10523,11428],[3388,4388,7146,8024,10524,11429],[3389,4389,7147,8020,10520,11425],[3390,4390,7128,8001,10501,11433],[3391,4391,7129,8002,10502,11434],[3392,4392,7125,8003,10503,11430],[3393,4393,7126,8004,10504,11431],[3394,4394,7127,8000,10500,11432],[3395,4395,7133,8006,10506,11435],[3396,4396,7134,8007,10507,11436],[3397,4397,7130,8008,10508,11437],[3398,4398,7131,8009,10509,11438],[3399,4399,7132,8005,10505,11439],[3400,4400,7163,8036,10536,11467],[3401,4401,7164,8037,10537,11468],[3402,4402,7160,8038,10538,11469],[3403,4403,7161,8039,10539,11465],[3404,4404,7162,8035,10535,11466],[3405,4405,7168,8041,10541,11474],[3406,4406,7169,8042,10542,11470],[3407,4407,7165,8043,10543,11471],[3408,4408,7166,8044,10544,11472],[3409,4409,7167,8040,10540,11473],[3410,4410,7173,8046,10546,11451],[3411,4411,7174,8047,10547,11452],[3412,4412,7170,8048,10548,11453],[3413,4413,7171,8049,10549,11454],[3414,4414,7172,8045,10545,11450],[3415,4415,7153,8026,10526,11458],[3416,4416,7154,8027,10527,11459],[3417,4417,7150,8028,10528,11455],[3418,4418,7151,8029,10529,11456],[3419,4419,7152,8025,10525,11457],[3420,4420,7158,8031,10531,11460],[3421,4421,7159,8032,10532,11461],[3422,4422,7155,8033,10533,11462],[3423,4423,7156,8034,10534,11463],[3424,4424,7157,8030,10530,11464],[3425,4425,7188,8061,10561,11492],[3426,4426,7189,8062,10562,11493],[3427,4427,7185,8063,10563,11494],[3428,4428,7186,8064,10564,11490],[3429,4429,7187,8060,10560,11491],[3430,4430,7193,8066,10566,11499],[3431,4431,7194,8067,10567,11495],[3432,4432,7190,8068,10568,11496],[3433,4433,7191,8069,10569,11497],[3434,4434,7192,8065,10565,11498],[3435,4435,7198,8071,10571,11476],[3436,4436,7199,8072,10572,11477],[3437,4437,7195,8073,10573,11478],[3438,4438,7196,8074,10574,11479],[3439,4439,7197,8070,10570,11475],[3440,4440,7178,8051,10551,11483],[3441,4441,7179,8052,10552,11484],[3442,4442,7175,8053,10553,11480],[3443,4443,7176,8054,10554,11481],[3444,4444,7177,8050,10550,11482],[3445,4445,7183,8056,10556,11485],[3446,4446,7184,8057,10557,11486],[3447,4447,7180,8058,10558,11487],[3448,4448,7181,8059,10559,11488],[3449,4449,7182,8055,10555,11489],[3450,4450,7213,8086,10586,11392],[3451,4451,7214,8087,10587,11393],[3452,4452,7210,8088,10588,11394],[3453,4453,7211,8089,10589,11390],[3454,4454,7212,8085,10585,11391],[3455,4455,7218,8091,10591,11399],[3456,4456,7219,8092,10592,11395],[3457,4457,7215,8093,10593,11396],[3458,4458,7216,8094,10594,11397],[3459,4459,7217,8090,10590,11398],[3460,4460,7223,8096,10596,11376],[3461,4461,7224,8097,10597,11377],[3462,4462,7220,8098,10598,11378],[3463,4463,7221,8099,10599,11379],[3464,4464,7222,8095,10595,11375],[3465,4465,7203,8076,10576,11383],[3466,4466,7204,8077,10577,11384],[3467,4467,7200,8078,10578,11380],[3468,4468,7201,8079,10579,11381],[3469,4469,7202,8075,10575,11382],[3470,4470,7208,8081,10581,11385],[3471,4471,7209,8082,10582,11386],[3472,4472,7205,8083,10583,11387],[3473,4473,7206,8084,10584,11388],[3474,4474,7207,8080,10580,11389],[3475,4475,7238,8111,10611,11417],[3476,4476,7239,8112,10612,11418],[3477,4477,7235,8113,10613,11419],[3478,4478,7236,8114,10614,11415],[3479,4479,7237,8110,10610,11416],[3480,4480,7243,8116,10616,11424],[3481,4481,7244,8117,10617,11420],[3482,4482,7240,8118,10618,11421],[3483,4483,7241,8119,10619,11422],[3484,4484,7242,8115,10615,11423],[3485,4485,7248,8121,10621,11401],[3486,4486,7249,8122,10622,11402],[3487,4487,7245,8123,10623,11403],[3488,4488,7246,8124,10624,11404],[3489,4489,7247,8120,10620,11400],[3490,4490,7228,8101,10601,11408],[3491,4491,7229,8102,10602,11409],[3492,4492,7225,8103,10603,11405],[3493,4493,7226,8104,10604,11406],[3494,4494,7227,8100,10600,11407],[3495,4495,7233,8106,10606,11410],[3496,4496,7234,8107,10607,11411],[3497,4497,7230,8108,10608,11412],[3498,4498,7231,8109,10609,11413],[3499,4499,7232,8105,10605,11414],[3500,4500,7797,8822,10358,11978],[3501,4501,7798,8823,10359,11979],[3502,4502,7799,8824,10355,11975],[3503,4503,7795,8820,10356,11976],[3504,4504,7796,8821,10357,11977],[3505,4505,7778,8804,10362,11982],[3506,4506,7779,8800,10363,11983],[3507,4507,7775,8801,10364,11984],[3508,4508,7776,8802,10360,11980],[3509,4509,7777,8803,10361,11981],[3510,4510,7784,8806,10366,11986],[3511,4511,7780,8807,10367,11987],[3512,4512,7781,8808,10368,11988],[3513,4513,7782,8809,10369,11989],[3514,4514,7783,8805,10365,11985],[3515,4515,7785,8813,10370,11990],[3516,4516,7786,8814,10371,11991],[3517,4517,7787,8810,10372,11992],[3518,4518,7788,8811,10373,11993],[3519,4519,7789,8812,10374,11994],[3520,4520,7791,8815,10354,11999],[3521,4521,7792,8816,10350,11995],[3522,4522,7793,8817,10351,11996],[3523,4523,7794,8818,10352,11997],[3524,4524,7790,8819,10353,11998],[3525,4525,7822,8847,10258,11878],[3526,4526,7823,8848,10259,11879],[3527,4527,7824,8849,10255,11875],[3528,4528,7820,8845,10256,11876],[3529,4529,7821,8846,10257,11877],[3530,4530,7803,8829,10262,11882],[3531,4531,7804,8825,10263,11883],[3532,4532,7800,8826,10264,11884],[3533,4533,7801,8827,10260,11880],[3534,4534,7802,8828,10261,11881],[3535,4535,7809,8831,10266,11886],[3536,4536,7805,8832,10267,11887],[3537,4537,7806,8833,10268,11888],[3538,4538,7807,8834,10269,11889],[3539,4539,7808,8830,10265,11885],[3540,4540,7810,8838,10270,11890],[3541,4541,7811,8839,10271,11891],[3542,4542,7812,8835,10272,11892],[3543,4543,7813,8836,10273,11893],[3544,4544,7814,8837,10274,11894],[3545,4545,7816,8840,10254,11899],[3546,4546,7817,8841,10250,11895],[3547,4547,7818,8842,10251,11896],[3548,4548,7819,8843,10252,11897],[3549,4549,7815,8844,10253,11898],[3550,4550,7847,8872,10283,11903],[3551,4551,7848,8873,10284,11904],[3552,4552,7849,8874,10280,11900],[3553,4553,7845,8870,10281,11901],[3554,4554,7846,8871,10282,11902],[3555,4555,7828,8854,10287,11907],[3556,4556,7829,8850,10288,11908],[3557,4557,7825,8851,10289,11909],[3558,4558,7826,8852,10285,11905],[3559,4559,7827,8853,10286,11906],[3560,4560,7834,8856,10291,11911],[3561,4561,7830,8857,10292,11912],[3562,4562,7831,8858,10293,11913],[3563,4563,7832,8859,10294,11914],[3564,4564,7833,8855,10290,11910],[3565,4565,7835,8863,10295,11915],[3566,4566,7836,8864,10296,11916],[3567,4567,7837,8860,10297,11917],[3568,4568,7838,8861,10298,11918],[3569,4569,7839,8862,10299,11919],[3570,4570,7841,8865,10279,11924],[3571,4571,7842,8866,10275,11920],[3572,4572,7843,8867,10276,11921],[3573,4573,7844,8868,10277,11922],[3574,4574,7840,8869,10278,11923],[3575,4575,7872,8772,10308,11928],[3576,4576,7873,8773,10309,11929],[3577,4577,7874,8774,10305,11925],[3578,4578,7870,8770,10306,11926],[3579,4579,7871,8771,10307,11927],[3580,4580,7853,8754,10312,11932],[3581,4581,7854,8750,10313,11933],[3582,4582,7850,8751,10314,11934],[3583,4583,7851,8752,10310,11930],[3584,4584,7852,8753,10311,11931],[3585,4585,7859,8756,10316,11936],[3586,4586,7855,8757,10317,11937],[3587,4587,7856,8758,10318,11938],[3588,4588,7857,8759,10319,11939],[3589,4589,7858,8755,10315,11935],[3590,4590,7860,8763,10320,11940],[3591,4591,7861,8764,10321,11941],[3592,4592,7862,8760,10322,11942],[3593,4593,7863,8761,10323,11943],[3594,4594,7864,8762,10324,11944],[3595,4595,7866,8765,10304,11949],[3596,4596,7867,8766,10300,11945],[3597,4597,7868,8767,10301,11946],[3598,4598,7869,8768,10302,11947],[3599,4599,7865,8769,10303,11948],[3600,4600,7772,8797,10333,11953],[3601,4601,7773,8798,10334,11954],[3602,4602,7774,8799,10330,11950],[3603,4603,7770,8795,10331,11951],[3604,4604,7771,8796,10332,11952],[3605,4605,7753,8779,10337,11957],[3606,4606,7754,8775,10338,11958],[3607,4607,7750,8776,10339,11959],[3608,4608,7751,8777,10335,11955],[3609,4609,7752,8778,10336,11956],[3610,4610,7759,8781,10341,11961],[3611,4611,7755,8782,10342,11962],[3612,4612,7756,8783,10343,11963],[3613,4613,7757,8784,10344,11964],[3614,4614,7758,8780,10340,11960],[3615,4615,7760,8788,10345,11965],[3616,4616,7761,8789,10346,11966],[3617,4617,7762,8785,10347,11967],[3618,4618,7763,8786,10348,11968],[3619,4619,7764,8787,10349,11969],[3620,4620,7766,8790,10329,11974],[3621,4621,7767,8791,10325,11970],[3622,4622,7768,8792,10326,11971],[3623,4623,7769,8793,10327,11972],[3624,4624,7765,8794,10328,11973],[3625,4625,7962,8927,10485,11855],[3626,4626,7963,8928,10486,11856],[3627,4627,7964,8929,10487,11857],[3628,4628,7960,8925,10488,11858],[3629,4629,7961,8926,10489,11859],[3630,4630,7965,8934,10494,11864],[3631,4631,7966,8930,10490,11860],[3632,4632,7967,8931,10491,11861],[3633,4633,7968,8932,10492,11862],[3634,4634,7969,8933,10493,11863],[3635,4635,7973,8936,10498,11868],[3636,4636,7974,8937,10499,11869],[3637,4637,7970,8938,10495,11865],[3638,4638,7971,8939,10496,11866],[3639,4639,7972,8935,10497,11867],[3640,4640,7951,8943,10477,11872],[3641,4641,7952,8944,10478,11873],[3642,4642,7953,8940,10479,11874],[3643,4643,7954,8941,10475,11870],[3644,4644,7950,8942,10476,11871],[3645,4645,7959,8945,10481,11851],[3646,4646,7955,8946,10482,11852],[3647,4647,7956,8947,10483,11853],[3648,4648,7957,8948,10484,11854],[3649,4649,7958,8949,10480,11850],[3650,4650,7987,8952,10385,11755],[3651,4651,7988,8953,10386,11756],[3652,4652,7989,8954,10387,11757],[3653,4653,7985,8950,10388,11758],[3654,4654,7986,8951,10389,11759],[3655,4655,7990,8959,10394,11764],[3656,4656,7991,8955,10390,11760],[3657,4657,7992,8956,10391,11761],[3658,4658,7993,8957,10392,11762],[3659,4659,7994,8958,10393,11763],[3660,4660,7998,8961,10398,11768],[3661,4661,7999,8962,10399,11769],[3662,4662,7995,8963,10395,11765],[3663,4663,7996,8964,10396,11766],[3664,4664,7997,8960,10397,11767],[3665,4665,7976,8968,10377,11772],[3666,4666,7977,8969,10378,11773],[3667,4667,7978,8965,10379,11774],[3668,4668,7979,8966,10375,11770],[3669,4669,7975,8967,10376,11771],[3670,4670,7984,8970,10381,11751],[3671,4671,7980,8971,10382,11752],[3672,4672,7981,8972,10383,11753],[3673,4673,7982,8973,10384,11754],[3674,4674,7983,8974,10380,11750],[3675,4675,7887,8977,10410,11780],[3676,4676,7888,8978,10411,11781],[3677,4677,7889,8979,10412,11782],[3678,4678,7885,8975,10413,11783],[3679,4679,7886,8976,10414,11784],[3680,4680,7890,8984,10419,11789],[3681,4681,7891,8980,10415,11785],[3682,4682,7892,8981,10416,11786],[3683,4683,7893,8982,10417,11787],[3684,4684,7894,8983,10418,11788],[3685,4685,7898,8986,10423,11793],[3686,4686,7899,8987,10424,11794],[3687,4687,7895,8988,10420,11790],[3688,4688,7896,8989,10421,11791],[3689,4689,7897,8985,10422,11792],[3690,4690,7876,8993,10402,11797],[3691,4691,7877,8994,10403,11798],[3692,4692,7878,8990,10404,11799],[3693,4693,7879,8991,10400,11795],[3694,4694,7875,8992,10401,11796],[3695,4695,7884,8995,10406,11776],[3696,4696,7880,8996,10407,11777],[3697,4697,7881,8997,10408,11778],[3698,4698,7882,8998,10409,11779],[3699,4699,7883,8999,10405,11775],[3700,4700,7912,8877,10435,11805],[3701,4701,7913,8878,10436,11806],[3702,4702,7914,8879,10437,11807],[3703,4703,7910,8875,10438,11808],[3704,4704,7911,8876,10439,11809],[3705,4705,7915,8884,10444,11814],[3706,4706,7916,8880,10440,11810],[3707,4707,7917,8881,10441,11811],[3708,4708,7918,8882,10442,11812],[3709,4709,7919,8883,10443,11813],[3710,4710,7923,8886,10448,11818],[3711,4711,7924,8887,10449,11819],[3712,4712,7920,8888,10445,11815],[3713,4713,7921,8889,10446,11816],[3714,4714,7922,8885,10447,11817],[3715,4715,7901,8893,10427,11822],[3716,4716,7902,8894,10428,11823],[3717,4717,7903,8890,10429,11824],[3718,4718,7904,8891,10425,11820],[3719,4719,7900,8892,10426,11821],[3720,4720,7909,8895,10431,11801],[3721,4721,7905,8896,10432,11802],[3722,4722,7906,8897,10433,11803],[3723,4723,7907,8898,10434,11804],[3724,4724,7908,8899,10430,11800],[3725,4725,7937,8902,10460,11830],[3726,4726,7938,8903,10461,11831],[3727,4727,7939,8904,10462,11832],[3728,4728,7935,8900,10463,11833],[3729,4729,7936,8901,10464,11834],[3730,4730,7940,8909,10469,11839],[3731,4731,7941,8905,10465,11835],[3732,4732,7942,8906,10466,11836],[3733,4733,7943,8907,10467,11837],[3734,4734,7944,8908,10468,11838],[3735,4735,7948,8911,10473,11843],[3736,4736,7949,8912,10474,11844],[3737,4737,7945,8913,10470,11840],[3738,4738,7946,8914,10471,11841],[3739,4739,7947,8910,10472,11842],[3740,4740,7926,8918,10452,11847],[3741,4741,7927,8919,10453,11848],[3742,4742,7928,8915,10454,11849],[3743,4743,7929,8916,10450,11845],[3744,4744,7925,8917,10451,11846],[3745,4745,7934,8920,10456,11826],[3746,4746,7930,8921,10457,11827],[3747,4747,7931,8922,10458,11828],[3748,4748,7932,8923,10459,11829],[3749,4749,7933,8924,10455,11825],[3750,4750,7576,8644,10175,11696],[3751,4751,7577,8640,10176,11697],[3752,4752,7578,8641,10177,11698],[3753,4753,7579,8642,10178,11699],[3754,4754,7575,8643,10179,11695],[3755,4755,7584,8649,10182,11678],[3756,4756,7580,8645,10183,11679],[3757,4757,7581,8646,10184,11675],[3758,4758,7582,8647,10180,11676],[3759,4759,7583,8648,10181,11677],[3760,4760,7587,8629,10189,11680],[3761,4761,7588,8625,10185,11681],[3762,4762,7589,8626,10186,11682],[3763,4763,7585,8627,10187,11683],[3764,4764,7586,8628,10188,11684],[3765,4765,7590,8634,10191,11687],[3766,4766,7591,8630,10192,11688],[3767,4767,7592,8631,10193,11689],[3768,4768,7593,8632,10194,11685],[3769,4769,7594,8633,10190,11686],[3770,4770,7598,8639,10198,11694],[3771,4771,7599,8635,10199,11690],[3772,4772,7595,8636,10195,11691],[3773,4773,7596,8637,10196,11692],[3774,4774,7597,8638,10197,11693],[3775,4775,7601,8669,10200,11721],[3776,4776,7602,8665,10201,11722],[3777,4777,7603,8666,10202,11723],[3778,4778,7604,8667,10203,11724],[3779,4779,7600,8668,10204,11720],[3780,4780,7609,8674,10207,11703],[3781,4781,7605,8670,10208,11704],[3782,4782,7606,8671,10209,11700],[3783,4783,7607,8672,10205,11701],[3784,4784,7608,8673,10206,11702],[3785,4785,7612,8654,10214,11705],[3786,4786,7613,8650,10210,11706],[3787,4787,7614,8651,10211,11707],[3788,4788,7610,8652,10212,11708],[3789,4789,7611,8653,10213,11709],[3790,4790,7615,8659,10216,11712],[3791,4791,7616,8655,10217,11713],[3792,4792,7617,8656,10218,11714],[3793,4793,7618,8657,10219,11710],[3794,4794,7619,8658,10215,11711],[3795,4795,7623,8664,10223,11719],[3796,4796,7624,8660,10224,11715],[3797,4797,7620,8661,10220,11716],[3798,4798,7621,8662,10221,11717],[3799,4799,7622,8663,10222,11718],[3800,4800,7501,8694,10225,11746],[3801,4801,7502,8690,10226,11747],[3802,4802,7503,8691,10227,11748],[3803,4803,7504,8692,10228,11749],[3804,4804,7500,8693,10229,11745],[3805,4805,7509,8699,10232,11728],[3806,4806,7505,8695,10233,11729],[3807,4807,7506,8696,10234,11725],[3808,4808,7507,8697,10230,11726],[3809,4809,7508,8698,10231,11727],[3810,4810,7512,8679,10239,11730],[3811,4811,7513,8675,10235,11731],[3812,4812,7514,8676,10236,11732],[3813,4813,7510,8677,10237,11733],[3814,4814,7511,8678,10238,11734],[3815,4815,7515,8684,10241,11737],[3816,4816,7516,8680,10242,11738],[3817,4817,7517,8681,10243,11739],[3818,4818,7518,8682,10244,11735],[3819,4819,7519,8683,10240,11736],[3820,4820,7523,8689,10248,11744],[3821,4821,7524,8685,10249,11740],[3822,4822,7520,8686,10245,11741],[3823,4823,7521,8687,10246,11742],[3824,4824,7522,8688,10247,11743],[3825,4825,7526,8719,10125,11646],[3826,4826,7527,8715,10126,11647],[3827,4827,7528,8716,10127,11648],[3828,4828,7529,8717,10128,11649],[3829,4829,7525,8718,10129,11645],[3830,4830,7534,8724,10132,11628],[3831,4831,7530,8720,10133,11629],[3832,4832,7531,8721,10134,11625],[3833,4833,7532,8722,10130,11626],[3834,4834,7533,8723,10131,11627],[3835,4835,7537,8704,10139,11630],[3836,4836,7538,8700,10135,11631],[3837,4837,7539,8701,10136,11632],[3838,4838,7535,8702,10137,11633],[3839,4839,7536,8703,10138,11634],[3840,4840,7540,8709,10141,11637],[3841,4841,7541,8705,10142,11638],[3842,4842,7542,8706,10143,11639],[3843,4843,7543,8707,10144,11635],[3844,4844,7544,8708,10140,11636],[3845,4845,7548,8714,10148,11644],[3846,4846,7549,8710,10149,11640],[3847,4847,7545,8711,10145,11641],[3848,4848,7546,8712,10146,11642],[3849,4849,7547,8713,10147,11643],[3850,4850,7551,8744,10150,11671],[3851,4851,7552,8740,10151,11672],[3852,4852,7553,8741,10152,11673],[3853,4853,7554,8742,10153,11674],[3854,4854,7550,8743,10154,11670],[3855,4855,7559,8749,10157,11653],[3856,4856,7555,8745,10158,11654],[3857,4857,7556,8746,10159,11650],[3858,4858,7557,8747,10155,11651],[3859,4859,7558,8748,10156,11652],[3860,4860,7562,8729,10164,11655],[3861,4861,7563,8725,10160,11656],[3862,4862,7564,8726,10161,11657],[3863,4863,7560,8727,10162,11658],[3864,4864,7561,8728,10163,11659],[3865,4865,7565,8734,10166,11662],[3866,4866,7566,8730,10167,11663],[3867,4867,7567,8731,10168,11664],[3868,4868,7568,8732,10169,11660],[3869,4869,7569,8733,10165,11661],[3870,4870,7573,8739,10173,11669],[3871,4871,7574,8735,10174,11665],[3872,4872,7570,8736,10170,11666],[3873,4873,7571,8737,10171,11667],[3874,4874,7572,8738,10172,11668],[3875,4875,7660,8586,10023,11553],[3876,4876,7661,8587,10024,11554],[3877,4877,7662,8588,10020,11550],[3878,4878,7663,8589,10021,11551],[3879,4879,7664,8585,10022,11552],[3880,4880,7666,8594,10003,11555],[3881,4881,7667,8590,10004,11556],[3882,4882,7668,8591,10000,11557],[3883,4883,7669,8592,10001,11558],[3884,4884,7665,8593,10002,11559],[3885,4885,7672,8597,10008,11562],[3886,4886,7673,8598,10009,11563],[3887,4887,7674,8599,10005,11564],[3888,4888,7670,8595,10006,11560],[3889,4889,7671,8596,10007,11561],[3890,4890,7653,8575,10013,11569],[3891,4891,7654,8576,10014,11565],[3892,4892,7650,8577,10010,11566],[3893,4893,7651,8578,10011,11567],[3894,4894,7652,8579,10012,11568],[3895,4895,7659,8583,10018,11571],[3896,4896,7655,8584,10019,11572],[3897,4897,7656,8580,10015,11573],[3898,4898,7657,8581,10016,11574],[3899,4899,7658,8582,10017,11570],[3900,4900,7685,8611,10048,11578],[3901,4901,7686,8612,10049,11579],[3902,4902,7687,8613,10045,11575],[3903,4903,7688,8614,10046,11576],[3904,4904,7689,8610,10047,11577],[3905,4905,7691,8619,10028,11580],[3906,4906,7692,8615,10029,11581],[3907,4907,7693,8616,10025,11582],[3908,4908,7694,8617,10026,11583],[3909,4909,7690,8618,10027,11584],[3910,4910,7697,8622,10033,11587],[3911,4911,7698,8623,10034,11588],[3912,4912,7699,8624,10030,11589],[3913,4913,7695,8620,10031,11585],[3914,4914,7696,8621,10032,11586],[3915,4915,7678,8600,10038,11594],[3916,4916,7679,8601,10039,11590],[3917,4917,7675,8602,10035,11591],[3918,4918,7676,8603,10036,11592],[3919,4919,7677,8604,10037,11593],[3920,4920,7684,8608,10043,11596],[3921,4921,7680,8609,10044,11597],[3922,4922,7681,8605,10040,11598],[3923,4923,7682,8606,10041,11599],[3924,4924,7683,8607,10042,11595],[3925,4925,7710,8511,10073,11603],[3926,4926,7711,8512,10074,11604],[3927,4927,7712,8513,10070,11600],[3928,4928,7713,8514,10071,11601],[3929,4929,7714,8510,10072,11602],[3930,4930,7716,8519,10053,11605],[3931,4931,7717,8515,10054,11606],[3932,4932,7718,8516,10050,11607],[3933,4933,7719,8517,10051,11608],[3934,4934,7715,8518,10052,11609],[3935,4935,7722,8522,10058,11612],[3936,4936,7723,8523,10059,11613],[3937,4937,7724,8524,10055,11614],[3938,4938,7720,8520,10056,11610],[3939,4939,7721,8521,10057,11611],[3940,4940,7703,8500,10063,11619],[3941,4941,7704,8501,10064,11615],[3942,4942,7700,8502,10060,11616],[3943,4943,7701,8503,10061,11617],[3944,4944,7702,8504,10062,11618],[3945,4945,7709,8508,10068,11621],[3946,4946,7705,8509,10069,11622],[3947,4947,7706,8505,10065,11623],[3948,4948,7707,8506,10066,11624],[3949,4949,7708,8507,10067,11620],[3950,4950,7735,8536,10098,11503],[3951,4951,7736,8537,10099,11504],[3952,4952,7737,8538,10095,11500],[3953,4953,7738,8539,10096,11501],[3954,4954,7739,8535,10097,11502],[3955,4955,7741,8544,10078,11505],[3956,4956,7742,8540,10079,11506],[3957,4957,7743,8541,10075,11507],[3958,4958,7744,8542,10076,11508],[3959,4959,7740,8543,10077,11509],[3960,4960,7747,8547,10083,11512],[3961,4961,7748,8548,10084,11513],[3962,4962,7749,8549,10080,11514],[3963,4963,7745,8545,10081,11510],[3964,4964,7746,8546,10082,11511],[3965,4965,7728,8525,10088,11519],[3966,4966,7729,8526,10089,11515],[3967,4967,7725,8527,10085,11516],[3968,4968,7726,8528,10086,11517],[3969,4969,7727,8529,10087,11518],[3970,4970,7734,8533,10093,11521],[3971,4971,7730,8534,10094,11522],[3972,4972,7731,8530,10090,11523],[3973,4973,7732,8531,10091,11524],[3974,4974,7733,8532,10092,11520],[3975,4975,7635,8561,10123,11528],[3976,4976,7636,8562,10124,11529],[3977,4977,7637,8563,10120,11525],[3978,4978,7638,8564,10121,11526],[3979,4979,7639,8560,10122,11527],[3980,4980,7641,8569,10103,11530],[3981,4981,7642,8565,10104,11531],[3982,4982,7643,8566,10100,11532],[3983,4983,7644,8567,10101,11533],[3984,4984,7640,8568,10102,11534],[3985,4985,7647,8572,10108,11537],[3986,4986,7648,8573,10109,11538],[3987,4987,7649,8574,10105,11539],[3988,4988,7645,8570,10106,11535],[3989,4989,7646,8571,10107,11536],[3990,4990,7628,8550,10113,11544],[3991,4991,7629,8551,10114,11540],[3992,4992,7625,8552,10110,11541],[3993,4993,7626,8553,10111,11542],[3994,4994,7627,8554,10112,11543],[3995,4995,7634,8558,10118,11546],[3996,4996,7630,8559,10119,11547],[3997,4997,7631,8555,10115,11548],[3998,4998,7632,8556,10116,11549],[3999,4999,7633,8557,10117,11545],[4000,5750,7575,9844,10684,11898],[4001,5751,7576,9840,10680,11899],[4002,5752,7577,9841,10681,11895],[4003,5753,7578,9842,10682,11896],[4004,5754,7579,9843,10683,11897],[4005,5755,7583,9847,10686,11878],[4006,5756,7584,9848,10687,11879],[4007,5757,7580,9849,10688,11875],[4008,5758,7581,9845,10689,11876],[4009,5759,7582,9846,10685,11877],[4010,5760,7586,9825,10693,11883],[4011,5761,7587,9826,10694,11884],[4012,5762,7588,9827,10690,11880],[4013,5763,7589,9828,10691,11881],[4014,5764,7585,9829,10692,11882],[4015,5765,7594,9833,10695,11888],[4016,5766,7590,9834,10696,11889],[4017,5767,7591,9830,10697,11885],[4018,5768,7592,9831,10698,11886],[4019,5769,7593,9832,10699,11887],[4020,5770,7597,9836,10677,11893],[4021,5771,7598,9837,10678,11894],[4022,5772,7599,9838,10679,11890],[4023,5773,7595,9839,10675,11891],[4024,5774,7596,9835,10676,11892],[4025,5775,7600,9869,10709,11923],[4026,5776,7601,9865,10705,11924],[4027,5777,7602,9866,10706,11920],[4028,5778,7603,9867,10707,11921],[4029,5779,7604,9868,10708,11922],[4030,5780,7608,9872,10711,11903],[4031,5781,7609,9873,10712,11904],[4032,5782,7605,9874,10713,11900],[4033,5783,7606,9870,10714,11901],[4034,5784,7607,9871,10710,11902],[4035,5785,7611,9850,10718,11908],[4036,5786,7612,9851,10719,11909],[4037,5787,7613,9852,10715,11905],[4038,5788,7614,9853,10716,11906],[4039,5789,7610,9854,10717,11907],[4040,5790,7619,9858,10720,11913],[4041,5791,7615,9859,10721,11914],[4042,5792,7616,9855,10722,11910],[4043,5793,7617,9856,10723,11911],[4044,5794,7618,9857,10724,11912],[4045,5795,7622,9861,10702,11918],[4046,5796,7623,9862,10703,11919],[4047,5797,7624,9863,10704,11915],[4048,5798,7620,9864,10700,11916],[4049,5799,7621,9860,10701,11917],[4050,5800,7500,9769,10734,11948],[4051,5801,7501,9765,10730,11949],[4052,5802,7502,9766,10731,11945],[4053,5803,7503,9767,10732,11946],[4054,5804,7504,9768,10733,11947],[4055,5805,7508,9772,10736,11928],[4056,5806,7509,9773,10737,11929],[4057,5807,7505,9774,10738,11925],[4058,5808,7506,9770,10739,11926],[4059,5809,7507,9771,10735,11927],[4060,5810,7511,9750,10743,11933],[4061,5811,7512,9751,10744,11934],[4062,5812,7513,9752,10740,11930],[4063,5813,7514,9753,10741,11931],[4064,5814,7510,9754,10742,11932],[4065,5815,7519,9758,10745,11938],[4066,5816,7515,9759,10746,11939],[4067,5817,7516,9755,10747,11935],[4068,5818,7517,9756,10748,11936],[4069,5819,7518,9757,10749,11937],[4070,5820,7522,9761,10727,11943],[4071,5821,7523,9762,10728,11944],[4072,5822,7524,9763,10729,11940],[4073,5823,7520,9764,10725,11941],[4074,5824,7521,9760,10726,11942],[4075,5825,7525,9794,10634,11973],[4076,5826,7526,9790,10630,11974],[4077,5827,7527,9791,10631,11970],[4078,5828,7528,9792,10632,11971],[4079,5829,7529,9793,10633,11972],[4080,5830,7533,9797,10636,11953],[4081,5831,7534,9798,10637,11954],[4082,5832,7530,9799,10638,11950],[4083,5833,7531,9795,10639,11951],[4084,5834,7532,9796,10635,11952],[4085,5835,7536,9775,10643,11958],[4086,5836,7537,9776,10644,11959],[4087,5837,7538,9777,10640,11955],[4088,5838,7539,9778,10641,11956],[4089,5839,7535,9779,10642,11957],[4090,5840,7544,9783,10645,11963],[4091,5841,7540,9784,10646,11964],[4092,5842,7541,9780,10647,11960],[4093,5843,7542,9781,10648,11961],[4094,5844,7543,9782,10649,11962],[4095,5845,7547,9786,10627,11968],[4096,5846,7548,9787,10628,11969],[4097,5847,7549,9788,10629,11965],[4098,5848,7545,9789,10625,11966],[4099,5849,7546,9785,10626,11967],[4100,5850,7550,9819,10659,11998],[4101,5851,7551,9815,10655,11999],[4102,5852,7552,9816,10656,11995],[4103,5853,7553,9817,10657,11996],[4104,5854,7554,9818,10658,11997],[4105,5855,7558,9822,10661,11978],[4106,5856,7559,9823,10662,11979],[4107,5857,7555,9824,10663,11975],[4108,5858,7556,9820,10664,11976],[4109,5859,7557,9821,10660,11977],[4110,5860,7561,9800,10668,11983],[4111,5861,7562,9801,10669,11984],[4112,5862,7563,9802,10665,11980],[4113,5863,7564,9803,10666,11981],[4114,5864,7560,9804,10667,11982],[4115,5865,7569,9808,10670,11988],[4116,5866,7565,9809,10671,11989],[4117,5867,7566,9805,10672,11985],[4118,5868,7567,9806,10673,11986],[4119,5869,7568,9807,10674,11987],[4120,5870,7572,9811,10652,11993],[4121,5871,7573,9812,10653,11994],[4122,5872,7574,9813,10654,11990],[4123,5873,7570,9814,10650,11991],[4124,5874,7571,9810,10651,11992],[4125,5944,7701,9970,10568,11751],[4126,5940,7702,9971,10569,11752],[4127,5941,7703,9972,10565,11753],[4128,5942,7704,9973,10566,11754],[4129,5943,7700,9974,10567,11750],[4130,5946,7709,9953,10570,11756],[4131,5947,7705,9954,10571,11757],[4132,5948,7706,9950,10572,11758],[4133,5949,7707,9951,10573,11759],[4134,5945,7708,9952,10574,11755],[4135,5928,7712,9956,10552,11761],[4136,5929,7713,9957,10553,11762],[4137,5925,7714,9958,10554,11763],[4138,5926,7710,9959,10550,11764],[4139,5927,7711,9955,10551,11760],[4140,5930,7715,9964,10559,11766],[4141,5931,7716,9960,10555,11767],[4142,5932,7717,9961,10556,11768],[4143,5933,7718,9962,10557,11769],[4144,5934,7719,9963,10558,11765],[4145,5937,7723,9967,10561,11771],[4146,5938,7724,9968,10562,11772],[4147,5939,7720,9969,10563,11773],[4148,5935,7721,9965,10564,11774],[4149,5936,7722,9966,10560,11770],[4150,5969,7726,9995,10593,11776],[4151,5965,7727,9996,10594,11777],[4152,5966,7728,9997,10590,11778],[4153,5967,7729,9998,10591,11779],[4154,5968,7725,9999,10592,11775],[4155,5971,7734,9978,10595,11781],[4156,5972,7730,9979,10596,11782],[4157,5973,7731,9975,10597,11783],[4158,5974,7732,9976,10598,11784],[4159,5970,7733,9977,10599,11780],[4160,5953,7737,9981,10577,11786],[4161,5954,7738,9982,10578,11787],[4162,5950,7739,9983,10579,11788],[4163,5951,7735,9984,10575,11789],[4164,5952,7736,9980,10576,11785],[4165,5955,7740,9989,10584,11791],[4166,5956,7741,9985,10580,11792],[4167,5957,7742,9986,10581,11793],[4168,5958,7743,9987,10582,11794],[4169,5959,7744,9988,10583,11790],[4170,5962,7748,9992,10586,11796],[4171,5963,7749,9993,10587,11797],[4172,5964,7745,9994,10588,11798],[4173,5960,7746,9990,10589,11799],[4174,5961,7747,9991,10585,11795],[4175,5994,7626,9895,10618,11801],[4176,5990,7627,9896,10619,11802],[4177,5991,7628,9897,10615,11803],[4178,5992,7629,9898,10616,11804],[4179,5993,7625,9899,10617,11800],[4180,5996,7634,9878,10620,11806],[4181,5997,7630,9879,10621,11807],[4182,5998,7631,9875,10622,11808],[4183,5999,7632,9876,10623,11809],[4184,5995,7633,9877,10624,11805],[4185,5978,7637,9881,10602,11811],[4186,5979,7638,9882,10603,11812],[4187,5975,7639,9883,10604,11813],[4188,5976,7635,9884,10600,11814],[4189,5977,7636,9880,10601,11810],[4190,5980,7640,9889,10609,11816],[4191,5981,7641,9885,10605,11817],[4192,5982,7642,9886,10606,11818],[4193,5983,7643,9887,10607,11819],[4194,5984,7644,9888,10608,11815],[4195,5987,7648,9892,10611,11821],[4196,5988,7649,9893,10612,11822],[4197,5989,7645,9894,10613,11823],[4198,5985,7646,9890,10614,11824],[4199,5986,7647,9891,10610,11820],[4200,5894,7651,9920,10518,11826],[4201,5890,7652,9921,10519,11827],[4202,5891,7653,9922,10515,11828],[4203,5892,7654,9923,10516,11829],[4204,5893,7650,9924,10517,11825],[4205,5896,7659,9903,10520,11831],[4206,5897,7655,9904,10521,11832],[4207,5898,7656,9900,10522,11833],[4208,5899,7657,9901,10523,11834],[4209,5895,7658,9902,10524,11830],[4210,5878,7662,9906,10502,11836],[4211,5879,7663,9907,10503,11837],[4212,5875,7664,9908,10504,11838],[4213,5876,7660,9909,10500,11839],[4214,5877,7661,9905,10501,11835],[4215,5880,7665,9914,10509,11841],[4216,5881,7666,9910,10505,11842],[4217,5882,7667,9911,10506,11843],[4218,5883,7668,9912,10507,11844],[4219,5884,7669,9913,10508,11840],[4220,5887,7673,9917,10511,11846],[4221,5888,7674,9918,10512,11847],[4222,5889,7670,9919,10513,11848],[4223,5885,7671,9915,10514,11849],[4224,5886,7672,9916,10510,11845],[4225,5919,7676,9945,10543,11851],[4226,5915,7677,9946,10544,11852],[4227,5916,7678,9947,10540,11853],[4228,5917,7679,9948,10541,11854],[4229,5918,7675,9949,10542,11850],[4230,5921,7684,9928,10545,11856],[4231,5922,7680,9929,10546,11857],[4232,5923,7681,9925,10547,11858],[4233,5924,7682,9926,10548,11859],[4234,5920,7683,9927,10549,11855],[4235,5903,7687,9931,10527,11861],[4236,5904,7688,9932,10528,11862],[4237,5900,7689,9933,10529,11863],[4238,5901,7685,9934,10525,11864],[4239,5902,7686,9930,10526,11860],[4240,5905,7690,9939,10534,11866],[4241,5906,7691,9935,10530,11867],[4242,5907,7692,9936,10531,11868],[4243,5908,7693,9937,10532,11869],[4244,5909,7694,9938,10533,11865],[4245,5912,7698,9942,10536,11871],[4246,5913,7699,9943,10537,11872],[4247,5914,7695,9944,10538,11873],[4248,5910,7696,9940,10539,11874],[4249,5911,7697,9941,10535,11870],[4250,5621,7802,9731,10860,11664],[4251,5622,7803,9732,10861,11660],[4252,5623,7804,9733,10862,11661],[4253,5624,7800,9734,10863,11662],[4254,5620,7801,9730,10864,11663],[4255,5600,7809,9735,10869,11665],[4256,5601,7805,9736,10865,11666],[4257,5602,7806,9737,10866,11667],[4258,5603,7807,9738,10867,11668],[4259,5604,7808,9739,10868,11669],[4260,5609,7811,9744,10873,11671],[4261,5605,7812,9740,10874,11672],[4262,5606,7813,9741,10870,11673],[4263,5607,7814,9742,10871,11674],[4264,5608,7810,9743,10872,11670],[4265,5613,7818,9748,10852,11652],[4266,5614,7819,9749,10853,11653],[4267,5610,7815,9745,10854,11654],[4268,5611,7816,9746,10850,11650],[4269,5612,7817,9747,10851,11651],[4270,5617,7820,9727,10856,11658],[4271,5618,7821,9728,10857,11659],[4272,5619,7822,9729,10858,11655],[4273,5615,7823,9725,10859,11656],[4274,5616,7824,9726,10855,11657],[4275,5521,7827,9631,10760,11689],[4276,5522,7828,9632,10761,11685],[4277,5523,7829,9633,10762,11686],[4278,5524,7825,9634,10763,11687],[4279,5520,7826,9630,10764,11688],[4280,5500,7834,9635,10769,11690],[4281,5501,7830,9636,10765,11691],[4282,5502,7831,9637,10766,11692],[4283,5503,7832,9638,10767,11693],[4284,5504,7833,9639,10768,11694],[4285,5509,7836,9644,10773,11696],[4286,5505,7837,9640,10774,11697],[4287,5506,7838,9641,10770,11698],[4288,5507,7839,9642,10771,11699],[4289,5508,7835,9643,10772,11695],[4290,5513,7843,9648,10752,11677],[4291,5514,7844,9649,10753,11678],[4292,5510,7840,9645,10754,11679],[4293,5511,7841,9646,10750,11675],[4294,5512,7842,9647,10751,11676],[4295,5517,7845,9627,10756,11683],[4296,5518,7846,9628,10757,11684],[4297,5519,7847,9629,10758,11680],[4298,5515,7848,9625,10759,11681],[4299,5516,7849,9626,10755,11682],[4300,5546,7852,9656,10785,11714],[4301,5547,7853,9657,10786,11710],[4302,5548,7854,9658,10787,11711],[4303,5549,7850,9659,10788,11712],[4304,5545,7851,9655,10789,11713],[4305,5525,7859,9660,10794,11715],[4306,5526,7855,9661,10790,11716],[4307,5527,7856,9662,10791,11717],[4308,5528,7857,9663,10792,11718],[4309,5529,7858,9664,10793,11719],[4310,5534,7861,9669,10798,11721],[4311,5530,7862,9665,10799,11722],[4312,5531,7863,9666,10795,11723],[4313,5532,7864,9667,10796,11724],[4314,5533,7860,9668,10797,11720],[4315,5538,7868,9673,10777,11702],[4316,5539,7869,9674,10778,11703],[4317,5535,7865,9670,10779,11704],[4318,5536,7866,9671,10775,11700],[4319,5537,7867,9672,10776,11701],[4320,5542,7870,9652,10781,11708],[4321,5543,7871,9653,10782,11709],[4322,5544,7872,9654,10783,11705],[4323,5540,7873,9650,10784,11706],[4324,5541,7874,9651,10780,11707],[4325,5571,7752,9681,10810,11739],[4326,5572,7753,9682,10811,11735],[4327,5573,7754,9683,10812,11736],[4328,5574,7750,9684,10813,11737],[4329,5570,7751,9680,10814,11738],[4330,5550,7759,9685,10819,11740],[4331,5551,7755,9686,10815,11741],[4332,5552,7756,9687,10816,11742],[4333,5553,7757,9688,10817,11743],[4334,5554,7758,9689,10818,11744],[4335,5559,7761,9694,10823,11746],[4336,5555,7762,9690,10824,11747],[4337,5556,7763,9691,10820,11748],[4338,5557,7764,9692,10821,11749],[4339,5558,7760,9693,10822,11745],[4340,5563,7768,9698,10802,11727],[4341,5564,7769,9699,10803,11728],[4342,5560,7765,9695,10804,11729],[4343,5561,7766,9696,10800,11725],[4344,5562,7767,9697,10801,11726],[4345,5567,7770,9677,10806,11733],[4346,5568,7771,9678,10807,11734],[4347,5569,7772,9679,10808,11730],[4348,5565,7773,9675,10809,11731],[4349,5566,7774,9676,10805,11732],[4350,5596,7777,9706,10835,11639],[4351,5597,7778,9707,10836,11635],[4352,5598,7779,9708,10837,11636],[4353,5599,7775,9709,10838,11637],[4354,5595,7776,9705,10839,11638],[4355,5575,7784,9710,10844,11640],[4356,5576,7780,9711,10840,11641],[4357,5577,7781,9712,10841,11642],[4358,5578,7782,9713,10842,11643],[4359,5579,7783,9714,10843,11644],[4360,5584,7786,9719,10848,11646],[4361,5580,7787,9715,10849,11647],[4362,5581,7788,9716,10845,11648],[4363,5582,7789,9717,10846,11649],[4364,5583,7785,9718,10847,11645],[4365,5588,7793,9723,10827,11627],[4366,5589,7794,9724,10828,11628],[4367,5585,7790,9720,10829,11629],[4368,5586,7791,9721,10825,11625],[4369,5587,7792,9722,10826,11626],[4370,5592,7795,9702,10831,11633],[4371,5593,7796,9703,10832,11634],[4372,5594,7797,9704,10833,11630],[4373,5590,7798,9700,10834,11631],[4374,5591,7799,9701,10830,11632],[4375,5680,7925,9554,10929,11543],[4376,5681,7926,9550,10925,11544],[4377,5682,7927,9551,10926,11540],[4378,5683,7928,9552,10927,11541],[4379,5684,7929,9553,10928,11542],[4380,5687,7932,9556,10931,11549],[4381,5688,7933,9557,10932,11545],[4382,5689,7934,9558,10933,11546],[4383,5685,7930,9559,10934,11547],[4384,5686,7931,9555,10930,11548],[4385,5694,7939,9563,10938,11525],[4386,5690,7935,9564,10939,11526],[4387,5691,7936,9560,10935,11527],[4388,5692,7937,9561,10936,11528],[4389,5693,7938,9562,10937,11529],[4390,5696,7941,9565,10940,11531],[4391,5697,7942,9566,10941,11532],[4392,5698,7943,9567,10942,11533],[4393,5699,7944,9568,10943,11534],[4394,5695,7940,9569,10944,11530],[4395,5678,7948,9572,10947,11537],[4396,5679,7949,9573,10948,11538],[4397,5675,7945,9574,10949,11539],[4398,5676,7946,9570,10945,11535],[4399,5677,7947,9571,10946,11536],[4400,5705,7950,9579,10954,11568],[4401,5706,7951,9575,10950,11569],[4402,5707,7952,9576,10951,11565],[4403,5708,7953,9577,10952,11566],[4404,5709,7954,9578,10953,11567],[4405,5712,7957,9581,10956,11574],[4406,5713,7958,9582,10957,11570],[4407,5714,7959,9583,10958,11571],[4408,5710,7955,9584,10959,11572],[4409,5711,7956,9580,10955,11573],[4410,5719,7964,9588,10963,11550],[4411,5715,7960,9589,10964,11551],[4412,5716,7961,9585,10960,11552],[4413,5717,7962,9586,10961,11553],[4414,5718,7963,9587,10962,11554],[4415,5721,7966,9590,10965,11556],[4416,5722,7967,9591,10966,11557],[4417,5723,7968,9592,10967,11558],[4418,5724,7969,9593,10968,11559],[4419,5720,7965,9594,10969,11555],[4420,5703,7973,9597,10972,11562],[4421,5704,7974,9598,10973,11563],[4422,5700,7970,9599,10974,11564],[4423,5701,7971,9595,10970,11560],[4424,5702,7972,9596,10971,11561],[4425,5730,7975,9604,10979,11593],[4426,5731,7976,9600,10975,11594],[4427,5732,7977,9601,10976,11590],[4428,5733,7978,9602,10977,11591],[4429,5734,7979,9603,10978,11592],[4430,5737,7982,9606,10981,11599],[4431,5738,7983,9607,10982,11595],[4432,5739,7984,9608,10983,11596],[4433,5735,7980,9609,10984,11597],[4434,5736,7981,9605,10980,11598],[4435,5744,7989,9613,10988,11575],[4436,5740,7985,9614,10989,11576],[4437,5741,7986,9610,10985,11577],[4438,5742,7987,9611,10986,11578],[4439,5743,7988,9612,10987,11579],[4440,5746,7991,9615,10990,11581],[4441,5747,7992,9616,10991,11582],[4442,5748,7993,9617,10992,11583],[4443,5749,7994,9618,10993,11584],[4444,5745,7990,9619,10994,11580],[4445,5728,7998,9622,10997,11587],[4446,5729,7999,9623,10998,11588],[4447,5725,7995,9624,10999,11589],[4448,5726,7996,9620,10995,11585],[4449,5727,7997,9621,10996,11586],[4450,5630,7875,9504,10879,11618],[4451,5631,7876,9500,10875,11619],[4452,5632,7877,9501,10876,11615],[4453,5633,7878,9502,10877,11616],[4454,5634,7879,9503,10878,11617],[4455,5637,7882,9506,10881,11624],[4456,5638,7883,9507,10882,11620],[4457,5639,7884,9508,10883,11621],[4458,5635,7880,9509,10884,11622],[4459,5636,7881,9505,10880,11623],[4460,5644,7889,9513,10888,11600],[4461,5640,7885,9514,10889,11601],[4462,5641,7886,9510,10885,11602],[4463,5642,7887,9511,10886,11603],[4464,5643,7888,9512,10887,11604],[4465,5646,7891,9515,10890,11606],[4466,5647,7892,9516,10891,11607],[4467,5648,7893,9517,10892,11608],[4468,5649,7894,9518,10893,11609],[4469,5645,7890,9519,10894,11605],[4470,5628,7898,9522,10897,11612],[4471,5629,7899,9523,10898,11613],[4472,5625,7895,9524,10899,11614],[4473,5626,7896,9520,10895,11610],[4474,5627,7897,9521,10896,11611],[4475,5655,7900,9529,10904,11518],[4476,5656,7901,9525,10900,11519],[4477,5657,7902,9526,10901,11515],[4478,5658,7903,9527,10902,11516],[4479,5659,7904,9528,10903,11517],[4480,5662,7907,9531,10906,11524],[4481,5663,7908,9532,10907,11520],[4482,5664,7909,9533,10908,11521],[4483,5660,7905,9534,10909,11522],[4484,5661,7906,9530,10905,11523],[4485,5669,7914,9538,10913,11500],[4486,5665,7910,9539,10914,11501],[4487,5666,7911,9535,10910,11502],[4488,5667,7912,9536,10911,11503],[4489,5668,7913,9537,10912,11504],[4490,5671,7916,9540,10915,11506],[4491,5672,7917,9541,10916,11507],[4492,5673,7918,9542,10917,11508],[4493,5674,7919,9543,10918,11509],[4494,5670,7915,9544,10919,11505],[4495,5653,7923,9547,10922,11512],[4496,5654,7924,9548,10923,11513],[4497,5650,7920,9549,10924,11514],[4498,5651,7921,9545,10920,11510],[4499,5652,7922,9546,10921,11511],[4500,5254,7111,9204,10333,11329],[4501,5250,7112,9200,10334,11325],[4502,5251,7113,9201,10330,11326],[4503,5252,7114,9202,10331,11327],[4504,5253,7110,9203,10332,11328],[4505,5259,7115,9207,10336,11332],[4506,5255,7116,9208,10337,11333],[4507,5256,7117,9209,10338,11334],[4508,5257,7118,9205,10339,11330],[4509,5258,7119,9206,10335,11331],[4510,5264,7124,9210,10344,11335],[4511,5260,7120,9211,10340,11336],[4512,5261,7121,9212,10341,11337],[4513,5262,7122,9213,10342,11338],[4514,5263,7123,9214,10343,11339],[4515,5269,7103,9218,10347,11343],[4516,5265,7104,9219,10348,11344],[4517,5266,7100,9215,10349,11340],[4518,5267,7101,9216,10345,11341],[4519,5268,7102,9217,10346,11342],[4520,5274,7107,9221,10325,11346],[4521,5270,7108,9222,10326,11347],[4522,5271,7109,9223,10327,11348],[4523,5272,7105,9224,10328,11349],[4524,5273,7106,9220,10329,11345],[4525,5279,7011,9229,10358,11354],[4526,5275,7012,9225,10359,11350],[4527,5276,7013,9226,10355,11351],[4528,5277,7014,9227,10356,11352],[4529,5278,7010,9228,10357,11353],[4530,5284,7015,9232,10361,11357],[4531,5280,7016,9233,10362,11358],[4532,5281,7017,9234,10363,11359],[4533,5282,7018,9230,10364,11355],[4534,5283,7019,9231,10360,11356],[4535,5289,7024,9235,10369,11360],[4536,5285,7020,9236,10365,11361],[4537,5286,7021,9237,10366,11362],[4538,5287,7022,9238,10367,11363],[4539,5288,7023,9239,10368,11364],[4540,5294,7003,9243,10372,11368],[4541,5290,7004,9244,10373,11369],[4542,5291,7000,9240,10374,11365],[4543,5292,7001,9241,10370,11366],[4544,5293,7002,9242,10371,11367],[4545,5299,7007,9246,10350,11371],[4546,5295,7008,9247,10351,11372],[4547,5296,7009,9248,10352,11373],[4548,5297,7005,9249,10353,11374],[4549,5298,7006,9245,10354,11370],[4550,5304,7036,9129,10258,11254],[4551,5300,7037,9125,10259,11250],[4552,5301,7038,9126,10255,11251],[4553,5302,7039,9127,10256,11252],[4554,5303,7035,9128,10257,11253],[4555,5309,7040,9132,10261,11257],[4556,5305,7041,9133,10262,11258],[4557,5306,7042,9134,10263,11259],[4558,5307,7043,9130,10264,11255],[4559,5308,7044,9131,10260,11256],[4560,5314,7049,9135,10269,11260],[4561,5310,7045,9136,10265,11261],[4562,5311,7046,9137,10266,11262],[4563,5312,7047,9138,10267,11263],[4564,5313,7048,9139,10268,11264],[4565,5319,7028,9143,10272,11268],[4566,5315,7029,9144,10273,11269],[4567,5316,7025,9140,10274,11265],[4568,5317,7026,9141,10270,11266],[4569,5318,7027,9142,10271,11267],[4570,5324,7032,9146,10250,11271],[4571,5320,7033,9147,10251,11272],[4572,5321,7034,9148,10252,11273],[4573,5322,7030,9149,10253,11274],[4574,5323,7031,9145,10254,11270],[4575,5329,7061,9154,10283,11279],[4576,5325,7062,9150,10284,11275],[4577,5326,7063,9151,10280,11276],[4578,5327,7064,9152,10281,11277],[4579,5328,7060,9153,10282,11278],[4580,5334,7065,9157,10286,11282],[4581,5330,7066,9158,10287,11283],[4582,5331,7067,9159,10288,11284],[4583,5332,7068,9155,10289,11280],[4584,5333,7069,9156,10285,11281],[4585,5339,7074,9160,10294,11285],[4586,5335,7070,9161,10290,11286],[4587,5336,7071,9162,10291,11287],[4588,5337,7072,9163,10292,11288],[4589,5338,7073,9164,10293,11289],[4590,5344,7053,9168,10297,11293],[4591,5340,7054,9169,10298,11294],[4592,5341,7050,9165,10299,11290],[4593,5342,7051,9166,10295,11291],[4594,5343,7052,9167,10296,11292],[4595,5349,7057,9171,10275,11296],[4596,5345,7058,9172,10276,11297],[4597,5346,7059,9173,10277,11298],[4598,5347,7055,9174,10278,11299],[4599,5348,7056,9170,10279,11295],[4600,5354,7086,9179,10308,11304],[4601,5350,7087,9175,10309,11300],[4602,5351,7088,9176,10305,11301],[4603,5352,7089,9177,10306,11302],[4604,5353,7085,9178,10307,11303],[4605,5359,7090,9182,10311,11307],[4606,5355,7091,9183,10312,11308],[4607,5356,7092,9184,10313,11309],[4608,5357,7093,9180,10314,11305],[4609,5358,7094,9181,10310,11306],[4610,5364,7099,9185,10319,11310],[4611,5360,7095,9186,10315,11311],[4612,5361,7096,9187,10316,11312],[4613,5362,7097,9188,10317,11313],[4614,5363,7098,9189,10318,11314],[4615,5369,7078,9193,10322,11318],[4616,5365,7079,9194,10323,11319],[4617,5366,7075,9190,10324,11315],[4618,5367,7076,9191,10320,11316],[4619,5368,7077,9192,10321,11317],[4620,5374,7082,9196,10300,11321],[4621,5370,7083,9197,10301,11322],[4622,5371,7084,9198,10302,11323],[4623,5372,7080,9199,10303,11324],[4624,5373,7081,9195,10304,11320],[4625,5443,7237,9086,10461,11392],[4626,5444,7238,9087,10462,11393],[4627,5440,7239,9088,10463,11394],[4628,5441,7235,9089,10464,11390],[4629,5442,7236,9085,10460,11391],[4630,5445,7241,9094,10469,11397],[4631,5446,7242,9090,10465,11398],[4632,5447,7243,9091,10466,11399],[4633,5448,7244,9092,10467,11395],[4634,5449,7240,9093,10468,11396],[4635,5427,7245,9097,10472,11377],[4636,5428,7246,9098,10473,11378],[4637,5429,7247,9099,10474,11379],[4638,5425,7248,9095,10470,11375],[4639,5426,7249,9096,10471,11376],[4640,5434,7229,9075,10450,11382],[4641,5430,7225,9076,10451,11383],[4642,5431,7226,9077,10452,11384],[4643,5432,7227,9078,10453,11380],[4644,5433,7228,9079,10454,11381],[4645,5436,7233,9083,10458,11387],[4646,5437,7234,9084,10459,11388],[4647,5438,7230,9080,10455,11389],[4648,5439,7231,9081,10456,11385],[4649,5435,7232,9082,10457,11386],[4650,5468,7137,9111,10486,11417],[4651,5469,7138,9112,10487,11418],[4652,5465,7139,9113,10488,11419],[4653,5466,7135,9114,10489,11415],[4654,5467,7136,9110,10485,11416],[4655,5470,7141,9119,10494,11422],[4656,5471,7142,9115,10490,11423],[4657,5472,7143,9116,10491,11424],[4658,5473,7144,9117,10492,11420],[4659,5474,7140,9118,10493,11421],[4660,5452,7145,9122,10497,11402],[4661,5453,7146,9123,10498,11403],[4662,5454,7147,9124,10499,11404],[4663,5450,7148,9120,10495,11400],[4664,5451,7149,9121,10496,11401],[4665,5459,7129,9100,10475,11407],[4666,5455,7125,9101,10476,11408],[4667,5456,7126,9102,10477,11409],[4668,5457,7127,9103,10478,11405],[4669,5458,7128,9104,10479,11406],[4670,5461,7133,9108,10483,11412],[4671,5462,7134,9109,10484,11413],[4672,5463,7130,9105,10480,11414],[4673,5464,7131,9106,10481,11410],[4674,5460,7132,9107,10482,11411],[4675,5493,7162,9011,10386,11442],[4676,5494,7163,9012,10387,11443],[4677,5490,7164,9013,10388,11444],[4678,5491,7160,9014,10389,11440],[4679,5492,7161,9010,10385,11441],[4680,5495,7166,9019,10394,11447],[4681,5496,7167,9015,10390,11448],[4682,5497,7168,9016,10391,11449],[4683,5498,7169,9017,10392,11445],[4684,5499,7165,9018,10393,11446],[4685,5477,7170,9022,10397,11427],[4686,5478,7171,9023,10398,11428],[4687,5479,7172,9024,10399,11429],[4688,5475,7173,9020,10395,11425],[4689,5476,7174,9021,10396,11426],[4690,5484,7154,9000,10375,11432],[4691,5480,7150,9001,10376,11433],[4692,5481,7151,9002,10377,11434],[4693,5482,7152,9003,10378,11430],[4694,5483,7153,9004,10379,11431],[4695,5486,7158,9008,10383,11437],[4696,5487,7159,9009,10384,11438],[4697,5488,7155,9005,10380,11439],[4698,5489,7156,9006,10381,11435],[4699,5485,7157,9007,10382,11436],[4700,5393,7187,9036,10411,11467],[4701,5394,7188,9037,10412,11468],[4702,5390,7189,9038,10413,11469],[4703,5391,7185,9039,10414,11465],[4704,5392,7186,9035,10410,11466],[4705,5395,7191,9044,10419,11472],[4706,5396,7192,9040,10415,11473],[4707,5397,7193,9041,10416,11474],[4708,5398,7194,9042,10417,11470],[4709,5399,7190,9043,10418,11471],[4710,5377,7195,9047,10422,11452],[4711,5378,7196,9048,10423,11453],[4712,5379,7197,9049,10424,11454],[4713,5375,7198,9045,10420,11450],[4714,5376,7199,9046,10421,11451],[4715,5384,7179,9025,10400,11457],[4716,5380,7175,9026,10401,11458],[4717,5381,7176,9027,10402,11459],[4718,5382,7177,9028,10403,11455],[4719,5383,7178,9029,10404,11456],[4720,5386,7183,9033,10408,11462],[4721,5387,7184,9034,10409,11463],[4722,5388,7180,9030,10405,11464],[4723,5389,7181,9031,10406,11460],[4724,5385,7182,9032,10407,11461],[4725,5418,7212,9061,10436,11492],[4726,5419,7213,9062,10437,11493],[4727,5415,7214,9063,10438,11494],[4728,5416,7210,9064,10439,11490],[4729,5417,7211,9060,10435,11491],[4730,5420,7216,9069,10444,11497],[4731,5421,7217,9065,10440,11498],[4732,5422,7218,9066,10441,11499],[4733,5423,7219,9067,10442,11495],[4734,5424,7215,9068,10443,11496],[4735,5402,7220,9072,10447,11477],[4736,5403,7221,9073,10448,11478],[4737,5404,7222,9074,10449,11479],[4738,5400,7223,9070,10445,11475],[4739,5401,7224,9071,10446,11476],[4740,5409,7204,9050,10425,11482],[4741,5405,7200,9051,10426,11483],[4742,5406,7201,9052,10427,11484],[4743,5407,7202,9053,10428,11480],[4744,5408,7203,9054,10429,11481],[4745,5411,7208,9058,10433,11487],[4746,5412,7209,9059,10434,11488],[4747,5413,7205,9055,10430,11489],[4748,5414,7206,9056,10431,11485],[4749,5410,7207,9057,10432,11486],[4750,5093,7260,9340,10180,11055],[4751,5094,7261,9341,10181,11056],[4752,5090,7262,9342,10182,11057],[4753,5091,7263,9343,10183,11058],[4754,5092,7264,9344,10184,11059],[4755,5096,7265,9348,10187,11062],[4756,5097,7266,9349,10188,11063],[4757,5098,7267,9345,10189,11064],[4758,5099,7268,9346,10185,11060],[4759,5095,7269,9347,10186,11061],[4760,5079,7270,9326,10194,11069],[4761,5075,7271,9327,10190,11065],[4762,5076,7272,9328,10191,11066],[4763,5077,7273,9329,10192,11067],[4764,5078,7274,9325,10193,11068],[4765,5082,7250,9334,10196,11071],[4766,5083,7251,9330,10197,11072],[4767,5084,7252,9331,10198,11073],[4768,5080,7253,9332,10199,11074],[4769,5081,7254,9333,10195,11070],[4770,5085,7255,9337,10178,11053],[4771,5086,7256,9338,10179,11054],[4772,5087,7257,9339,10175,11050],[4773,5088,7258,9335,10176,11051],[4774,5089,7259,9336,10177,11052],[4775,5118,7285,9365,10205,11080],[4776,5119,7286,9366,10206,11081],[4777,5115,7287,9367,10207,11082],[4778,5116,7288,9368,10208,11083],[4779,5117,7289,9369,10209,11084],[4780,5121,7290,9373,10212,11087],[4781,5122,7291,9374,10213,11088],[4782,5123,7292,9370,10214,11089],[4783,5124,7293,9371,10210,11085],[4784,5120,7294,9372,10211,11086],[4785,5104,7295,9351,10219,11094],[4786,5100,7296,9352,10215,11090],[4787,5101,7297,9353,10216,11091],[4788,5102,7298,9354,10217,11092],[4789,5103,7299,9350,10218,11093],[4790,5107,7275,9359,10221,11096],[4791,5108,7276,9355,10222,11097],[4792,5109,7277,9356,10223,11098],[4793,5105,7278,9357,10224,11099],[4794,5106,7279,9358,10220,11095],[4795,5110,7280,9362,10203,11078],[4796,5111,7281,9363,10204,11079],[4797,5112,7282,9364,10200,11075],[4798,5113,7283,9360,10201,11076],[4799,5114,7284,9361,10202,11077],[4800,5018,7310,9265,10230,11105],[4801,5019,7311,9266,10231,11106],[4802,5015,7312,9267,10232,11107],[4803,5016,7313,9268,10233,11108],[4804,5017,7314,9269,10234,11109],[4805,5021,7315,9273,10237,11112],[4806,5022,7316,9274,10238,11113],[4807,5023,7317,9270,10239,11114],[4808,5024,7318,9271,10235,11110],[4809,5020,7319,9272,10236,11111],[4810,5004,7320,9251,10244,11119],[4811,5000,7321,9252,10240,11115],[4812,5001,7322,9253,10241,11116],[4813,5002,7323,9254,10242,11117],[4814,5003,7324,9250,10243,11118],[4815,5007,7300,9259,10246,11121],[4816,5008,7301,9255,10247,11122],[4817,5009,7302,9256,10248,11123],[4818,5005,7303,9257,10249,11124],[4819,5006,7304,9258,10245,11120],[4820,5010,7305,9262,10228,11103],[4821,5011,7306,9263,10229,11104],[4822,5012,7307,9264,10225,11100],[4823,5013,7308,9260,10226,11101],[4824,5014,7309,9261,10227,11102],[4825,5043,7335,9290,10130,11005],[4826,5044,7336,9291,10131,11006],[4827,5040,7337,9292,10132,11007],[4828,5041,7338,9293,10133,11008],[4829,5042,7339,9294,10134,11009],[4830,5046,7340,9298,10137,11012],[4831,5047,7341,9299,10138,11013],[4832,5048,7342,9295,10139,11014],[4833,5049,7343,9296,10135,11010],[4834,5045,7344,9297,10136,11011],[4835,5029,7345,9276,10144,11019],[4836,5025,7346,9277,10140,11015],[4837,5026,7347,9278,10141,11016],[4838,5027,7348,9279,10142,11017],[4839,5028,7349,9275,10143,11018],[4840,5032,7325,9284,10146,11021],[4841,5033,7326,9280,10147,11022],[4842,5034,7327,9281,10148,11023],[4843,5030,7328,9282,10149,11024],[4844,5031,7329,9283,10145,11020],[4845,5035,7330,9287,10128,11003],[4846,5036,7331,9288,10129,11004],[4847,5037,7332,9289,10125,11000],[4848,5038,7333,9285,10126,11001],[4849,5039,7334,9286,10127,11002],[4850,5068,7360,9315,10155,11030],[4851,5069,7361,9316,10156,11031],[4852,5065,7362,9317,10157,11032],[4853,5066,7363,9318,10158,11033],[4854,5067,7364,9319,10159,11034],[4855,5071,7365,9323,10162,11037],[4856,5072,7366,9324,10163,11038],[4857,5073,7367,9320,10164,11039],[4858,5074,7368,9321,10160,11035],[4859,5070,7369,9322,10161,11036],[4860,5054,7370,9301,10169,11044],[4861,5050,7371,9302,10165,11040],[4862,5051,7372,9303,10166,11041],[4863,5052,7373,9304,10167,11042],[4864,5053,7374,9300,10168,11043],[4865,5057,7350,9309,10171,11046],[4866,5058,7351,9305,10172,11047],[4867,5059,7352,9306,10173,11048],[4868,5055,7353,9307,10174,11049],[4869,5056,7354,9308,10170,11045],[4870,5060,7355,9312,10153,11028],[4871,5061,7356,9313,10154,11029],[4872,5062,7357,9314,10150,11025],[4873,5063,7358,9310,10151,11026],[4874,5064,7359,9311,10152,11027],[4875,5154,7387,9409,10000,11142],[4876,5150,7388,9405,10001,11143],[4877,5151,7389,9406,10002,11144],[4878,5152,7385,9407,10003,11140],[4879,5153,7386,9408,10004,11141],[4880,5155,7392,9410,10005,11147],[4881,5156,7393,9411,10006,11148],[4882,5157,7394,9412,10007,11149],[4883,5158,7390,9413,10008,11145],[4884,5159,7391,9414,10009,11146],[4885,5161,7397,9416,10010,11127],[4886,5162,7398,9417,10011,11128],[4887,5163,7399,9418,10012,11129],[4888,5164,7395,9419,10013,11125],[4889,5160,7396,9415,10014,11126],[4890,5167,7377,9422,10015,11132],[4891,5168,7378,9423,10016,11133],[4892,5169,7379,9424,10017,11134],[4893,5165,7375,9420,10018,11130],[4894,5166,7376,9421,10019,11131],[4895,5173,7382,9403,10020,11137],[4896,5174,7383,9404,10021,11138],[4897,5170,7384,9400,10022,11139],[4898,5171,7380,9401,10023,11135],[4899,5172,7381,9402,10024,11136],[4900,5179,7412,9434,10025,11167],[4901,5175,7413,9430,10026,11168],[4902,5176,7414,9431,10027,11169],[4903,5177,7410,9432,10028,11165],[4904,5178,7411,9433,10029,11166],[4905,5180,7417,9435,10030,11172],[4906,5181,7418,9436,10031,11173],[4907,5182,7419,9437,10032,11174],[4908,5183,7415,9438,10033,11170],[4909,5184,7416,9439,10034,11171],[4910,5186,7422,9441,10035,11152],[4911,5187,7423,9442,10036,11153],[4912,5188,7424,9443,10037,11154],[4913,5189,7420,9444,10038,11150],[4914,5185,7421,9440,10039,11151],[4915,5192,7402,9447,10040,11157],[4916,5193,7403,9448,10041,11158],[4917,5194,7404,9449,10042,11159],[4918,5190,7400,9445,10043,11155],[4919,5191,7401,9446,10044,11156],[4920,5198,7407,9428,10045,11162],[4921,5199,7408,9429,10046,11163],[4922,5195,7409,9425,10047,11164],[4923,5196,7405,9426,10048,11160],[4924,5197,7406,9427,10049,11161],[4925,5204,7437,9459,10050,11192],[4926,5200,7438,9455,10051,11193],[4927,5201,7439,9456,10052,11194],[4928,5202,7435,9457,10053,11190],[4929,5203,7436,9458,10054,11191],[4930,5205,7442,9460,10055,11197],[4931,5206,7443,9461,10056,11198],[4932,5207,7444,9462,10057,11199],[4933,5208,7440,9463,10058,11195],[4934,5209,7441,9464,10059,11196],[4935,5211,7447,9466,10060,11177],[4936,5212,7448,9467,10061,11178],[4937,5213,7449,9468,10062,11179],[4938,5214,7445,9469,10063,11175],[4939,5210,7446,9465,10064,11176],[4940,5217,7427,9472,10065,11182],[4941,5218,7428,9473,10066,11183],[4942,5219,7429,9474,10067,11184],[4943,5215,7425,9470,10068,11180],[4944,5216,7426,9471,10069,11181],[4945,5223,7432,9453,10070,11187],[4946,5224,7433,9454,10071,11188],[4947,5220,7434,9450,10072,11189],[4948,5221,7430,9451,10073,11185],[4949,5222,7431,9452,10074,11186],[4950,5229,7462,9484,10075,11217],[4951,5225,7463,9480,10076,11218],[4952,5226,7464,9481,10077,11219],[4953,5227,7460,9482,10078,11215],[4954,5228,7461,9483,10079,11216],[4955,5230,7467,9485,10080,11222],[4956,5231,7468,9486,10081,11223],[4957,5232,7469,9487,10082,11224],[4958,5233,7465,9488,10083,11220],[4959,5234,7466,9489,10084,11221],[4960,5236,7472,9491,10085,11202],[4961,5237,7473,9492,10086,11203],[4962,5238,7474,9493,10087,11204],[4963,5239,7470,9494,10088,11200],[4964,5235,7471,9490,10089,11201],[4965,5242,7452,9497,10090,11207],[4966,5243,7453,9498,10091,11208],[4967,5244,7454,9499,10092,11209],[4968,5240,7450,9495,10093,11205],[4969,5241,7451,9496,10094,11206],[4970,5248,7457,9478,10095,11212],[4971,5249,7458,9479,10096,11213],[4972,5245,7459,9475,10097,11214],[4973,5246,7455,9476,10098,11210],[4974,5247,7456,9477,10099,11211],[4975,5129,7487,9384,10100,11242],[4976,5125,7488,9380,10101,11243],[4977,5126,7489,9381,10102,11244],[4978,5127,7485,9382,10103,11240],[4979,5128,7486,9383,10104,11241],[4980,5130,7492,9385,10105,11247],[4981,5131,7493,9386,10106,11248],[4982,5132,7494,9387,10107,11249],[4983,5133,7490,9388,10108,11245],[4984,5134,7491,9389,10109,11246],[4985,5136,7497,9391,10110,11227],[4986,5137,7498,9392,10111,11228],[4987,5138,7499,9393,10112,11229],[4988,5139,7495,9394,10113,11225],[4989,5135,7496,9390,10114,11226],[4990,5142,7477,9397,10115,11232],[4991,5143,7478,9398,10116,11233],[4992,5144,7479,9399,10117,11234],[4993,5140,7475,9395,10118,11230],[4994,5141,7476,9396,10119,11231],[4995,5148,7482,9378,10120,11237],[4996,5149,7483,9379,10121,11238],[4997,5145,7484,9375,10122,11239],[4998,5146,7480,9376,10123,11235],[4999,5147,7481,9377,10124,11236]],"Z":[[0,1000,2750,3000,4000,5750],[1,1001,2751,3001,4001,5751],[2,1002,2752,3002,4002,5752],[3,1003,2753,3003,4003,5753],[4,1004,2754,3004,4004,5754],[5,1005,2755,3005,4005,5755],[6,1006,2756,3006,4006,5756],[7,1007,2757,3007,4007,5757],[8,1008,2758,3008,4008,5758],[9,1009,2759,3009,4009,5759],[10,1010,2760,3010,4010,5760],[11,1011,2761,3011,4011,5761],[12,1012,2762,3012,4012,5762],[13,1013,2763,3013,4013,5763],[14,1014,2764,3014,4014,5764],[15,1015,2765,3015,4015,5765],[16,1016,2766,3016,4016,5766],[17,1017,2767,3017,4017,5767],[18,1018,2768,3018,4018,5768],[19,1019,2769,3019,4019,5769],[20,1020,2770,3020,4020,5770],[21,1021,2771,3021,4021,5771],[22,1022,2772,3022,4022,5772],[23,1023,2773,3023,4023,5773],[24,1024,2774,3024,4024,5774],[25,1025,2775,3025,4025,5775],[26,1026,2776,3026,4026,5776],[27,1027,2777,3027,4027,5777],[28,1028,2778,3028,4028,5778],[29,1029,2779,3029,4029,5779],[30,1030,2780,3030,4030,5780],[31,1031,2781,3031,4031,5781],[32,1032,2782,3032,4032,5782],[33,1033,2783,3033,4033,5783],[34,1034,2784,3034,4034,5784],[35,1035,2785,3035,4035,5785],[36,1036,2786,3036,4036,5786],[37,1037,2787,3037,4037,5787],[38,1038,2788,3038,4038,5788],[39,1039,2789,3039,4039,5789],[40,1040,2790,3040,4040,5790],[41,1041,2791,3041,4041,5791],[42,1042,2792,3042,4042,5792],[43,1043,2793,3043,4043,5793],[44,1044,2794,3044,4044,5794],[45,1045,2795,3045,4045,5795],[46,1046,2796,3046,4046,5796],[47,1047,2797,3047,4047,5797],[48,1048,2798,3048,4048,5798],[49,1049,2799,3049,4049,5799],[50,1050,2800,3050,4050,5800],[51,1051,2801,3051,4051,5801],[52,1052,2802,3052,4052,5802],[53,1053,2803,3053,4053,5803],[54,1054,2804,3054,4054,5804],[55,1055,2805,3055,4055,5805],[56,1056,2806,3056,4056,5806],[57,1057,2807,3057,4057,5807],[58,1058,2808,3058,4058,5808],[59,1059,2809,3059,4059,5809],[60,1060,2810,3060,4060,5810],[61,1061,2811,3061,4061,5811],[62,1062,2812,3062,4062,5812],[63,1063,2813,3063,4063,5813],[64,1064,2814,3064,4064,5814],[65,1065,2815,3065,4065,5815],[66,1066,2816,3066,4066,5816],[67,1067,2817,3067,4067,5817],[68,1068,2818,3068,4068,5818],[69,1069,2819,3069,4069,5819],[70,1070,2820,3070,4070,5820],[71,1071,2821,3071,4071,5821],[72,1072,2822,3072,4072,5822],[73,1073,2823,3073,4073,5823],[74,1074,2824,3074,4074,5824],[75,1075,2825,3075,4075,5825],[76,1076,2826,3076,4076,5826],[77,1077,2827,3077,4077,5827],[78,1078,2828,3078,4078,5828],[79,1079,2829,3079,4079,5829],[80,1080,2830,3080,4080,5830],[81,1081,2831,3081,4081,5831],[82,1082,2832,3082,4082,5832],[83,1083,2833,3083,4083,5833],[84,1084,2834,3084,4084,5834],[85,1085,2835,3085,4085,5835],[86,1086,2836,3086,4086,5836],[87,1087,2837,3087,4087,5837],[88,1088,2838,3088,4088,5838],[89,1089,2839,3089,4089,5839],[90,1090,2840,3090,4090,5840],[91,1091,2841,3091,4091,5841],[92,1092,2842,3092,4092,5842],[93,1093,2843,3093,4093,5843],[94,1094,2844,3094,4094,5844],[95,1095,2845,3095,4095,5845],[96,1096,2846,3096,4096,5846],[97,1097,2847,3097,4097,5847],[98,1098,2848,3098,4098,5848],[99,1099,2849,3099,4099,5849],[100,1100,2850,3100,4100,5850],[101,1101,2851,3101,4101,5851],[102,1102,2852,3102,4102,5852],[103,1103,2853,3103,4103,5853],[104,1104,2854,3104,4104,5854],[105,1105,2855,3105,4105,5855],[106,1106,2856,3106,4106,5856],[107,1107,2857,3107,4107,5857],[108,1108,2858,3108,4108,5858],[109,1109,2859,3109,4109,5859],[110,1110,2860,3110,4110,5860],[111,1111,2861,3111,4111,5861],[112,1112,2862,3112,4112,5862],[113,1113,2863,3113,4113,5863],[114,1114,2864,3114,4114,5864],[115,1115,2865,3115,4115,5865],[116,1116,2866,3116,4116,5866],[117,1117,2867,3117,4117,5867],[118,1118,2868,3118,4118,5868],[119,1119,2869,3119,4119,5869],[120,1120,2870,3120,4120,5870],[121,1121,2871,3121,4121,5871],[122,1122,2872,3122,4122,5872],[123,1123,2873,3123,4123,5873],[124,1124,2874,3124,4124,5874],[125,1125,2944,3125,4125,5944],[126,1126,2940,3126,4126,5940],[127,1127,2941,3127,4127,5941],[128,1128,2942,3128,4128,5942],[129,1129,2943,3129,4129,5943],[130,1130,2946,3130,4130,5946],[131,1131,2947,3131,4131,5947],[132,1132,2948,3132,4132,5948],[133,1133,2949,3133,4133,5949],[134,1134,2945,3134,4134,5945],[135,1135,2928,3135,4135,5928],[136,1136,2929,3136,4136,5929],[137,1137,2925,3137,4137,5925],[138,1138,2926,3138,4138,5926],[139,1139,2927,3139,4139,5927],[140,1140,2930,3140,4140,5930],[141,1141,2931,3141,4141,5931],[142,1142,2932,3142,4142,5932],[143,1143,2933,3143,4143,5933],[144,1144,2934,3144,4144,5934],[145,1145,2937,3145,4145,5937],[146,1146,2938,3146,4146,5938],[147,1147,2939,3147,4147,5939],[148,1148,2935,3148,4148,5935],[149,1149,2936,3149,4149,5936],[150,1150,2969,3150,4150,5969],[151,1151,2965,3151,4151,5965],[152,1152,2966,3152,4152,5966],[153,1153,2967,3153,4153,5967],[154,1154,2968,3154,4154,5968],[155,1155,2971,3155,4155,5971],[156,1156,2972,3156,4156,5972],[157,1157,2973,3157,4157,5973],[158,1158,2974,3158,4158,5974],[159,1159,2970,3159,4159,5970],[160,1160,2953,3160,4160,5953],[161,1161,2954,3161,4161,5954],[162,1162,2950,3162,4162,5950],[163,1163,2951,3163,4163,5951],[164,1164,2952,3164,4164,5952],[165,1165,2955,3165,4165,5955],[166,1166,2956,3166,4166,5956],[167,1167,2957,3167,4167,5957],[168,1168,2958,3168,4168,5958],[169,1169,2959,3169,4169,5959],[170,1170,2962,3170,4170,5962],[171,1171,2963,3171,4171,5963],[172,1172,2964,3172,4172,5964],[173,1173,2960,3173,4173,5960],[174,1174,2961,3174,4174,5961],[175,1175,2994,3175,4175,5994],[176,1176,2990,3176,4176,5990],[177,1177,2991,3177,4177,5991],[178,1178,2992,3178,4178,5992],[179,1179,2993,3179,4179,5993],[180,1180,2996,3180,4180,5996],[181,1181,2997,3181,4181,5997],[182,1182,2998,3182,4182,5998],[183,1183,2999,3183,4183,5999],[184,1184,2995,3184,4184,5995],[185,1185,2978,3185,4185,5978],[186,1186,2979,3186,4186,5979],[187,1187,2975,3187,4187,5975],[188,1188,2976,3188,4188,5976],[189,1189,2977,3189,4189,5977],[190,1190,2980,3190,4190,5980],[191,1191,2981,3191,4191,5981],[192,1192,2982,3192,4192,5982],[193,1193,2983,3193,4193,5983],[194,1194,2984,3194,4194,5984],[195,1195,2987,3195,4195,5987],[196,1196,2988,3196,4196,5988],[197,1197,2989,3197,4197,5989],[198,1198,2985,3198,4198,5985],[199,1199,2986,3199,4199,5986],[200,1200,2894,3200,4200,5894],[201,1201,2890,3201,4201,5890],[202,1202,2891,3202,4202,5891],[203,1203,2892,3203,4203,5892],[204,1204,2893,3204,4204,5893],[205,1205,2896,3205,4205,5896],[206,1206,2897,3206,4206,5897],[207,1207,2898,3207,4207,5898],[208,1208,2899,3208,4208,5899],[209,1209,2895,3209,4209,5895],[210,1210,2878,3210,4210,5878],[211,1211,2879,3211,4211,5879],[212,1212,2875,3212,4212,5875],[213,1213,2876,3213,4213,5876],[214,1214,2877,3214,4214,5877],[215,1215,2880,3215,4215,5880],[216,1216,2881,3216,4216,5881],[217,1217,2882,3217,4217,5882],[218,1218,2883,3218,4218,5883],[219,1219,2884,3219,4219,5884],[220,1220,2887,3220,4220,5887],[221,1221,2888,3221,4221,5888],[222,1222,2889,3222,4222,5889],[223,1223,2885,3223,4223,5885],[224,1224,2886,3224,4224,5886],[225,1225,2919,3225,4225,5919],[226,1226,2915,3226,4226,5915],[227,1227,2916,3227,4227,5916],[228,1228,2917,3228,4228,5917],[229,1229,2918,3229,4229,5918],[230,1230,2921,3230,4230,5921],[231,1231,2922,3231,4231,5922],[232,1232,2923,3232,4232,5923],[233,1233,2924,3233,4233,5924],[234,1234,2920,3234,4234,5920],[235,1235,2903,3235,4235,5903],[236,1236,2904,3236,4236,5904],[237,1237,2900,3237,4237,5900],[238,1238,2901,3238,4238,5901],[239,1239,2902,3239,4239,5902],[240,1240,2905,3240,4240,5905],[241,1241,2906,3241,4241,5906],[242,1242,2907,3242,4242,5907],[243,1243,2908,3243,4243,5908],[244,1244,2909,3244,4244,5909],[245,1245,2912,3245,4245,5912],[246,1246,2913,3246,4246,5913],[247,1247,2914,3247,4247,5914],[248,1248,2910,3248,4248,5910],[249,1249,2911,3249,4249,5911],[250,1250,2621,3250,4250,5621],[251,1251,2622,3251,4251,5622],[252,1252,2623,3252,4252,5623],[253,1253,2624,3253,4253,5624],[254,1254,2620,3254,4254,5620],[255,1255,2600,3255,4255,5600],[256,1256,2601,3256,4256,5601],[257,1257,2602,3257,4257,5602],[258,1258,2603,3258,4258,5603],[259,1259,2604,3259,4259,5604],[260,1260,2609,3260,4260,5609],[261,1261,2605,3261,4261,5605],[262,1262,2606,3262,4262,5606],[263,1263,2607,3263,4263,5607],[264,1264,2608,3264,4264,5608],[265,1265,2613,3265,4265,5613],[266,1266,2614,3266,4266,5614],[267,1267,2610,3267,4267,5610],[268,1268,2611,3268,4268,5611],[269,1269,2612,3269,4269,5612],[270,1270,2617,3270,4270,5617],[271,1271,2618,3271,4271,5618],[272,1272,2619,3272,4272,5619],[273,1273,2615,3273,4273,5615],[274,1274,2616,3274,4274,5616],[275,1275,2521,3275,4275,5521],[276,1276,2522,3276,4276,5522],[277,1277,2523,3277,4277,5523],[278,1278,2524,3278,4278,5524],[279,1279,2520,3279,4279,5520],[280,1280,2500,3280,4280,5500],[281,1281,2501,3281,4281,5501],[282,1282,2502,3282,4282,5502],[283,1283,2503,3283,4283,5503],[284,1284,2504,3284,4284,5504],[285,1285,2509,3285,4285,5509],[286,1286,2505,3286,4286,5505],[287,1287,2506,3287,4287,5506],[288,1288,2507,3288,4288,5507],[289,1289,2508,3289,4289,5508],[290,1290,2513,3290,4290,5513],[291,1291,2514,3291,4291,5514],[292,1292,2510,3292,4292,5510],[293,1293,2511,3293,4293,5511],[294,1294,2512,3294,4294,5512],[295,1295,2517,3295,4295,5517],[296,1296,2518,3296,4296,5518],[297,1297,2519,3297,4297,5519],[298,1298,2515,3298,4298,5515],[299,1299,2516,3299,4299,5516],[300,1300,2546,3300,4300,5546],[301,1301,2547,3301,4301,5547],[302,1302,2548,3302,4302,5548],[303,1303,2549,3303,4303,5549],[304,1304,2545,3304,4304,5545],[305,1305,2525,3305,4305,5525],[306,1306,2526,3306,4306,5526],[307,1307,2527,3307,4307,5527],[308,1308,2528,3308,4308,5528],[309,1309,2529,3309,4309,5529],[310,1310,2534,3310,4310,5534],[311,1311,2530,3311,4311,5530],[312,1312,2531,3312,4312,5531],[313,1313,2532,3313,4313,5532],[314,1314,2533,3314,4314,5533],[315,1315,2538,3315,4315,5538],[316,1316,2539,3316,4316,5539],[317,1317,2535,3317,4317,5535],[318,1318,2536,3318,4318,5536],[319,1319,2537,3319,4319,5537],[320,1320,2542,3320,4320,5542],[321,1321,2543,3321,4321,5543],[322,1322,2544,3322,4322,5544],[323,1323,2540,3323,4323,5540],[324,1324,2541,3324,4324,5541],[325,1325,2571,3325,4325,5571],[326,1326,2572,3326,4326,5572],[327,1327,2573,3327,4327,5573],[328,1328,2574,3328,4328,5574],[329,1329,2570,3329,4329,5570],[330,1330,2550,3330,4330,5550],[331,1331,2551,3331,4331,5551],[332,1332,2552,3332,4332,5552],[333,1333,2553,3333,4333,5553],[334,1334,2554,3334,4334,5554],[335,1335,2559,3335,4335,5559],[336,1336,2555,3336,4336,5555],[337,1337,2556,3337,4337,5556],[338,1338,2557,3338,4338,5557],[339,1339,2558,3339,4339,5558],[340,1340,2563,3340,4340,5563],[341,1341,2564,3341,4341,5564],[342,1342,2560,3342,4342,5560],[343,1343,2561,3343,4343,5561],[344,1344,2562,3344,4344,5562],[345,1345,2567,3345,4345,5567],[346,1346,2568,3346,4346,5568],[347,1347,2569,3347,4347,5569],[348,1348,2565,3348,4348,5565],[349,1349,2566,3349,4349,5566],[350,1350,2596,3350,4350,5596],[351,1351,2597,3351,4351,5597],[352,1352,2598,3352,4352,5598],[353,1353,2599,3353,4353,5599],[354,1354,2595,3354,4354,5595],[355,1355,2575,3355,4355,5575],[356,1356,2576,3356,4356,5576],[357,1357,2577,3357,4357,5577],[358,1358,2578,3358,4358,5578],[359,1359,2579,3359,4359,5579],[360,1360,2584,3360,4360,5584],[361,1361,2580,3361,4361,5580],[362,1362,2581,3362,4362,5581],[363,1363,2582,3363,4363,5582],[364,1364,2583,3364,4364,5583],[365,1365,2588,3365,4365,5588],[366,1366,2589,3366,4366,5589],[367,1367,2585,3367,4367,5585],[368,1368,2586,3368,4368,5586],[369,1369,2587,3369,4369,5587],[370,1370,2592,3370,4370,5592],[371,1371,2593,3371,4371,5593],[372,1372,2594,3372,4372,5594],[373,1373,2590,3373,4373,5590],[374,1374,2591,3374,4374,5591],[375,1375,2680,3375,4375,5680],[376,1376,2681,3376,4376,5681],[377,1377,2682,3377,4377,5682],[378,1378,2683,3378,4378,5683],[379,1379,2684,3379,4379,5684],[380,1380,2687,3380,4380,5687],[381,1381,2688,3381,4381,5688],[382,1382,2689,3382,4382,5689],[383,1383,2685,3383,4383,5685],[384,1384,2686,3384,4384,5686],[385,1385,2694,3385,4385,5694],[386,1386,2690,3386,4386,5690],[387,1387,2691,3387,4387,5691],[388,1388,2692,3388,4388,5692],[389,1389,2693,3389,4389,5693],[390,1390,2696,3390,4390,5696],[391,1391,2697,3391,4391,5697],[392,1392,2698,3392,4392,5698],[393,1393,2699,3393,4393,5699],[394,1394,2695,3394,4394,5695],[395,1395,2678,3395,4395,5678],[396,1396,2679,3396,4396,5679],[397,1397,2675,3397,4397,5675],[398,1398,2676,3398,4398,5676],[399,1399,2677,3399,4399,5677],[400,1400,2705,3400,4400,5705],[401,1401,2706,3401,4401,5706],[402,1402,2707,3402,4402,5707],[403,1403,2708,3403,4403,5708],[404,1404,2709,3404,4404,5709],[405,1405,2712,3405,4405,5712],[406,1406,2713,3406,4406,5713],[407,1407,2714,3407,4407,5714],[408,1408,2710,3408,4408,5710],[409,1409,2711,3409,4409,5711],[410,1410,2719,3410,4410,5719],[411,1411,2715,3411,4411,5715],[412,1412,2716,3412,4412,5716],[413,1413,2717,3413,4413,5717],[414,1414,2718,3414,4414,5718],[415,1415,2721,3415,4415,5721],[416,1416,2722,3416,4416,5722],[417,1417,2723,3417,4417,5723],[418,1418,2724,3418,4418,5724],[419,1419,2720,3419,4419,5720],[420,1420,2703,3420,4420,5703],[421,1421,2704,3421,4421,5704],[422,1422,2700,3422,4422,5700],[423,1423,2701,3423,4423,5701],[424,1424,2702,3424,4424,5702],[425,1425,2730,3425,4425,5730],[426,1426,2731,3426,4426,5731],[427,1427,2732,3427,4427,5732],[428,1428,2733,3428,4428,5733],[429,1429,2734,3429,4429,5734],[430,1430,2737,3430,4430,5737],[431,1431,2738,3431,4431,5738],[432,1432,2739,3432,4432,5739],[433,1433,2735,3433,4433,5735],[434,1434,2736,3434,4434,5736],[435,1435,2744,3435,4435,5744],[436,1436,2740,3436,4436,5740],[437,1437,2741,3437,4437,5741],[438,1438,2742,3438,4438,5742],[439,1439,2743,3439,4439,5743],[440,1440,2746,3440,4440,5746],[441,1441,2747,3441,4441,5747],[442,1442,2748,3442,4442,5748],[443,1443,2749,3443,4443,5749],[444,1444,2745,3444,4444,5745],[445,1445,2728,3445,4445,5728],[446,1446,2729,3446,4446,5729],[447,1447,2725,3447,4447,5725],[448,1448,2726,3448,4448,5726],[449,1449,2727,3449,4449,5727],[450,1450,2630,3450,4450,5630],[451,1451,2631,3451,4451,5631],[452,1452,2632,3452,4452,5632],[453,1453,2633,3453,4453,5633],[454,1454,2634,3454,4454,5634],[455,1455,2637,3455,4455,5637],[456,1456,2638,3456,4456,5638],[457,1457,2639,3457,4457,5639],[458,1458,2635,3458,4458,5635],[459,1459,2636,3459,4459,5636],[460,1460,2644,3460,4460,5644],[461,1461,2640,3461,4461,5640],[462,1462,2641,3462,4462,5641],[463,1463,2642,3463,4463,5642],[464,1464,2643,3464,4464,5643],[465,1465,2646,3465,4465,5646],[466,1466,2647,3466,4466,5647],[467,1467,2648,3467,4467,5648],[468,1468,2649,3468,4468,5649],[469,1469,2645,3469,4469,5645],[470,1470,2628,3470,4470,5628],[471,1471,2629,3471,4471,5629],[472,1472,2625,3472,4472,5625],[473,1473,2626,3473,4473,5626],[474,1474,2627,3474,4474,5627],[475,1475,2655,3475,4475,5655],[476,1476,2656,3476,4476,5656],[477,1477,2657,3477,4477,5657],[478,1478,2658,3478,4478,5658],[479,1479,2659,3479,4479,5659],[480,1480,2662,3480,4480,5662],[481,1481,2663,3481,4481,5663],[482,1482,2664,3482,4482,5664],[483,1483,2660,3483,4483,5660],[484,1484,2661,3484,4484,5661],[485,1485,2669,3485,4485,5669],[486,1486,2665,3486,4486,5665],[487,1487,2666,3487,4487,5666],[488,1488,2667,3488,4488,5667],[489,1489,2668,3489,4489,5668],[490,1490,2671,3490,4490,5671],[491,1491,2672,3491,4491,5672],[492,1492,2673,3492,4492,5673],[493,1493,2674,3493,4493,5674],[494,1494,2670,3494,4494,5670],[495,1495,2653,3495,4495,5653],[496,1496,2654,3496,4496,5654],[497,1497,2650,3497,4497,5650],[498,1498,2651,3498,4498,5651],[499,1499,2652,3499,4499,5652],[500,1500,2254,3500,4500,5254],[501,1501,2250,3501,4501,5250],[502,1502,2251,3502,4502,5251],[503,1503,2252,3503,4503,5252],[504,1504,2253,3504,4504,5253],[505,1505,2259,3505,4505,5259],[506,1506,2255,3506,4506,5255],[507,1507,2256,3507,4507,5256],[508,1508,2257,3508,4508,5257],[509,1509,2258,3509,4509,5258],[510,1510,2264,3510,4510,5264],[511,1511,2260,3511,4511,5260],[512,1512,2261,3512,4512,5261],[513,1513,2262,3513,4513,5262],[514,1514,2263,3514,4514,5263],[515,1515,2269,3515,4515,5269],[516,1516,2265,3516,4516,5265],[517,1517,2266,3517,4517,5266],[518,1518,2267,3518,4518,5267],[519,1519,2268,3519,4519,5268],[520,1520,2274,3520,4520,5274],[521,1521,2270,3521,4521,5270],[522,1522,2271,3522,4522,5271],[523,1523,2272,3523,4523,5272],[524,1524,2273,3524,4524,5273],[525,1525,2279,3525,4525,5279],[526,1526,2275,3526,4526,5275],[527,1527,2276,3527,4527,5276],[528,1528,2277,3528,4528,5277],[529,1529,2278,3529,4529,5278],[530,1530,2284,3530,4530,5284],[531,1531,2280,3531,4531,5280],[532,1532,2281,3532,4532,5281],[533,1533,2282,3533,4533,5282],[534,1534,2283,3534,4534,5283],[535,1535,2289,3535,4535,5289],[536,1536,2285,3536,4536,5285],[537,1537,2286,3537,4537,5286],[538,1538,2287,3538,4538,5287],[539,1539,2288,3539,4539,5288],[540,1540,2294,3540,4540,5294],[541,1541,2290,3541,4541,5290],[542,1542,2291,3542,4542,5291],[543,1543,2292,3543,4543,5292],[544,1544,2293,3544,4544,5293],[545,1545,2299,3545,4545,5299],[546,1546,2295,3546,4546,5295],[547,1547,2296,3547,4547,5296],[548,1548,2297,3548,4548,5297],[549,1549,2298,3549,4549,5298],[550,1550,2304,3550,4550,5304],[551,1551,2300,3551,4551,5300],[552,1552,2301,3552,4552,5301],[553,1553,2302,3553,4553,5302],[554,1554,2303,3554,4554,5303],[555,1555,2309,3555,4555,5309],[556,1556,2305,3556,4556,5305],[557,1557,2306,3557,4557,5306],[558,1558,2307,3558,4558,5307],[559,1559,2308,3559,4559,5308],[560,1560,2314,3560,4560,5314],[561,1561,2310,3561,4561,5310],[562,1562,2311,3562,4562,5311],[563,1563,2312,3563,4563,5312],[564,1564,2313,3564,4564,5313],[565,1565,2319,3565,4565,5319],[566,1566,2315,3566,4566,5315],[567,1567,2316,3567,4567,5316],[568,1568,2317,3568,4568,5317],[569,1569,2318,3569,4569,5318],[570,1570,2324,3570,4570,5324],[571,1571,2320,3571,4571,5320],[572,1572,2321,3572,4572,5321],[573,1573,2322,3573,4573,5322],[574,1574,2323,3574,4574,5323],[575,1575,2329,3575,4575,5329],[576,1576,2325,3576,4576,5325],[577,1577,2326,3577,4577,5326],[578,1578,2327,3578,4578,5327],[579,1579,2328,3579,4579,5328],[580,1580,2334,3580,4580,5334],[581,1581,2330,3581,4581,5330],[582,1582,2331,3582,4582,5331],[583,1583,2332,3583,4583,5332],[584,1584,2333,3584,4584,5333],[585,1585,2339,3585,4585,5339],[586,1586,2335,3586,4586,5335],[587,1587,2336,3587,4587,5336],[588,1588,2337,3588,4588,5337],[589,1589,2338,3589,4589,5338],[590,1590,2344,3590,4590,5344],[591,1591,2340,3591,4591,5340],[592,1592,2341,3592,4592,5341],[593,1593,2342,3593,4593,5342],[594,1594,2343,3594,4594,5343],[595,1595,2349,3595,4595,5349],[596,1596,2345,3596,4596,5345],[597,1597,2346,3597,4597,5346],[598,1598,2347,3598,4598,5347],[599,1599,2348,3599,4599,5348],[600,1600,2354,3600,4600,5354],[601,1601,2350,3601,4601,5350],[602,1602,2351,3602,4602,5351],[603,1603,2352,3603,4603,5352],[604,1604,2353,3604,4604,5353],[605,1605,2359,3605,4605,5359],[606,1606,2355,3606,4606,5355],[607,1607,2356,3607,4607,5356],[608,1608,2357,3608,4608,5357],[609,1609,2358,3609,4609,5358],[610,1610,2364,3610,4610,5364],[611,1611,2360,3611,4611,5360],[612,1612,2361,3612,4612,5361],[613,1613,2362,3613,4613,5362],[614,1614,2363,3614,4614,5363],[615,1615,2369,3615,4615,5369],[616,1616,2365,3616,4616,5365],[617,1617,2366,3617,4617,5366],[618,1618,2367,3618,4618,5367],[619,1619,2368,3619,4619,5368],[620,1620,2374,3620,4620,5374],[621,1621,2370,3621,4621,5370],[622,1622,2371,3622,4622,5371],[623,1623,2372,3623,4623,5372],[624,1624,2373,3624,4624,5373],[625,1625,2443,3625,4625,5443],[626,1626,2444,3626,4626,5444],[627,1627,2440,3627,4627,5440],[628,1628,2441,3628,4628,5441],[629,1629,2442,3629,4629,5442],[630,1630,2445,3630,4630,5445],[631,1631,2446,3631,4631,5446],[632,1632,2447,3632,4632,5447],[633,1633,2448,3633,4633,5448],[634,1634,2449,3634,4634,5449],[635,1635,2427,3635,4635,5427],[636,1636,2428,3636,4636,5428],[637,1637,2429,3637,4637,5429],[638,1638,2425,3638,4638,5425],[639,1639,2426,3639,4639,5426],[640,1640,2434,3640,4640,5434],[641,1641,2430,3641,4641,5430],[642,1642,2431,3642,4642,5431],[643,1643,2432,3643,4643,5432],[644,1644,2433,3644,4644,5433],[645,1645,2436,3645,4645,5436],[646,1646,2437,3646,4646,5437],[647,1647,2438,3647,4647,5438],[648,1648,2439,3648,4648,5439],[649,1649,2435,3649,4649,5435],[650,1650,2468,3650,4650,5468],[651,1651,2469,3651,4651,5469],[652,1652,2465,3652,4652,5465],[653,1653,2466,3653,4653,5466],[654,1654,2467,3654,4654,5467],[655,1655,2470,3655,4655,5470],[656,1656,2471,3656,4656,5471],[657,1657,2472,3657,4657,5472],[658,1658,2473,3658,4658,5473],[659,1659,2474,3659,4659,5474],[660,1660,2452,3660,4660,5452],[661,1661,2453,3661,4661,5453],[662,1662,2454,3662,4662,5454],[663,1663,2450,3663,4663,5450],[664,1664,2451,3664,4664,5451],[665,1665,2459,3665,4665,5459],[666,1666,2455,3666,4666,5455],[667,1667,2456,3667,4667,5456],[668,1668,2457,3668,4668,5457],[669,1669,2458,3669,4669,5458],[670,1670,2461,3670,4670,5461],[671,1671,2462,3671,4671,5462],[672,1672,2463,3672,4672,5463],[673,1673,2464,3673,4673,5464],[674,1674,2460,3674,4674,5460],[675,1675,2493,3675,4675,5493],[676,1676,2494,3676,4676,5494],[677,1677,2490,3677,4677,5490],[678,1678,2491,3678,4678,5491],[679,1679,2492,3679,4679,5492],[680,1680,2495,3680,4680,5495],[681,1681,2496,3681,4681,5496],[682,1682,2497,3682,4682,5497],[683,1683,2498,3683,4683,5498],[684,1684,2499,3684,4684,5499],[685,1685,2477,3685,4685,5477],[686,1686,2478,3686,4686,5478],[687,1687,2479,3687,4687,5479],[688,1688,2475,3688,4688,5475],[689,1689,2476,3689,4689,5476],[690,1690,2484,3690,4690,5484],[691,1691,2480,3691,4691,5480],[692,1692,2481,3692,4692,5481],[693,1693,2482,3693,4693,5482],[694,1694,2483,3694,4694,5483],[695,1695,2486,3695,4695,5486],[696,1696,2487,3696,4696,5487],[697,1697,2488,3697,4697,5488],[698,1698,2489,3698,4698,5489],[699,1699,2485,3699,4699,5485],[700,1700,2393,3700,4700,5393],[701,1701,2394,3701,4701,5394],[702,1702,2390,3702,4702,5390],[703,1703,2391,3703,4703,5391],[704,1704,2392,3704,4704,5392],[705,1705,2395,3705,4705,5395],[706,1706,2396,3706,4706,5396],[707,1707,2397,3707,4707,5397],[708,1708,2398,3708,4708,5398],[709,1709,2399,3709,4709,5399],[710,1710,2377,3710,4710,5377],[711,1711,2378,3711,4711,5378],[712,1712,2379,3712,4712,5379],[713,1713,2375,3713,4713,5375],[714,1714,2376,3714,4714,5376],[715,1715,2384,3715,4715,5384],[716,1716,2380,3716,4716,5380],[717,1717,2381,3717,4717,5381],[718,1718,2382,3718,4718,5382],[719,1719,2383,3719,4719,5383],[720,1720,2386,3720,4720,5386],[721,1721,2387,3721,4721,5387],[722,1722,2388,3722,4722,5388],[723,1723,2389,3723,4723,5389],[724,1724,2385,3724,4724,5385],[725,1725,2418,3725,4725,5418],[726,1726,2419,3726,4726,5419],[727,1727,2415,3727,4727,5415],[728,1728,2416,3728,4728,5416],[729,1729,2417,3729,4729,5417],[730,1730,2420,3730,4730,5420],[731,1731,2421,3731,4731,5421],[732,1732,2422,3732,4732,5422],[733,1733,2423,3733,4733,5423],[734,1734,2424,3734,4734,5424],[735,1735,2402,3735,4735,5402],[736,1736,2403,3736,4736,5403],[737,1737,2404,3737,4737,5404],[738,1738,2400,3738,4738,5400],[739,1739,2401,3739,4739,5401],[740,1740,2409,3740,4740,5409],[741,1741,2405,3741,4741,5405],[742,1742,2406,3742,4742,5406],[743,1743,2407,3743,4743,5407],[744,1744,2408,3744,4744,5408],[745,1745,2411,3745,4745,5411],[746,1746,2412,3746,4746,5412],[747,1747,2413,3747,4747,5413],[748,1748,2414,3748,4748,5414],[749,1749,2410,3749,4749,5410],[750,1750,2093,3750,4750,5093],[751,1751,2094,3751,4751,5094],[752,1752,2090,3752,4752,5090],[753,1753,2091,3753,4753,5091],[754,1754,2092,3754,4754,5092],[755,1755,2096,3755,4755,5096],[756,1756,2097,3756,4756,5097],[757,1757,2098,3757,4757,5098],[758,1758,2099,3758,4758,5099],[759,1759,2095,3759,4759,5095],[760,1760,2079,3760,4760,5079],[761,1761,2075,3761,4761,5075],[762,1762,2076,3762,4762,5076],[763,1763,2077,3763,4763,5077],[764,1764,2078,3764,4764,5078],[765,1765,2082,3765,4765,5082],[766,1766,2083,3766,4766,5083],[767,1767,2084,3767,4767,5084],[768,1768,2080,3768,4768,5080],[769,1769,2081,3769,4769,5081],[770,1770,2085,3770,4770,5085],[771,1771,2086,3771,4771,5086],[772,1772,2087,3772,4772,5087],[773,1773,2088,3773,4773,5088],[774,1774,2089,3774,4774,5089],[775,1775,2118,3775,4775,5118],[776,1776,2119,3776,4776,5119],[777,1777,2115,3777,4777,5115],[778,1778,2116,3778,4778,5116],[779,1779,2117,3779,4779,5117],[780,1780,2121,3780,4780,5121],[781,1781,2122,3781,4781,5122],[782,1782,2123,3782,4782,5123],[783,1783,2124,3783,4783,5124],[784,1784,2120,3784,4784,5120],[785,1785,2104,3785,4785,5104],[786,1786,2100,3786,4786,5100],[787,1787,2101,3787,4787,5101],[788,1788,2102,3788,4788,5102],[789,1789,2103,3789,4789,5103],[790,1790,2107,3790,4790,5107],[791,1791,2108,3791,4791,5108],[792,1792,2109,3792,4792,5109],[793,1793,2105,3793,4793,5105],[794,1794,2106,3794,4794,5106],[795,1795,2110,3795,4795,5110],[796,1796,2111,3796,4796,5111],[797,1797,2112,3797,4797,5112],[798,1798,2113,3798,4798,5113],[799,1799,2114,3799,4799,5114],[800,1800,2018,3800,4800,5018],[801,1801,2019,3801,4801,5019],[802,1802,2015,3802,4802,5015],[803,1803,2016,3803,4803,5016],[804,1804,2017,3804,4804,5017],[805,1805,2021,3805,4805,5021],[806,1806,2022,3806,4806,5022],[807,1807,2023,3807,4807,5023],[808,1808,2024,3808,4808,5024],[809,1809,2020,3809,4809,5020],[810,1810,2004,3810,4810,5004],[811,1811,2000,3811,4811,5000],[812,1812,2001,3812,4812,5001],[813,1813,2002,3813,4813,5002],[814,1814,2003,3814,4814,5003],[815,1815,2007,3815,4815,5007],[816,1816,2008,3816,4816,5008],[817,1817,2009,3817,4817,5009],[818,1818,2005,3818,4818,5005],[819,1819,2006,3819,4819,5006],[820,1820,2010,3820,4820,5010],[821,1821,2011,3821,4821,5011],[822,1822,2012,3822,4822,5012],[823,1823,2013,3823,4823,5013],[824,1824,2014,3824,4824,5014],[825,1825,2043,3825,4825,5043],[826,1826,2044,3826,4826,5044],[827,1827,2040,3827,4827,5040],[828,1828,2041,3828,4828,5041],[829,1829,2042,3829,4829,5042],[830,1830,2046,3830,4830,5046],[831,1831,2047,3831,4831,5047],[832,1832,2048,3832,4832,5048],[833,1833,2049,3833,4833,5049],[834,1834,2045,3834,4834,5045],[835,1835,2029,3835,4835,5029],[836,1836,2025,3836,4836,5025],[837,1837,2026,3837,4837,5026],[838,1838,2027,3838,4838,5027],[839,1839,2028,3839,4839,5028],[840,1840,2032,3840,4840,5032],[841,1841,2033,3841,4841,5033],[842,1842,2034,3842,4842,5034],[843,1843,2030,3843,4843,5030],[844,1844,2031,3844,4844,5031],[845,1845,2035,3845,4845,5035],[846,1846,2036,3846,4846,5036],[847,1847,2037,3847,4847,5037],[848,1848,2038,3848,4848,5038],[849,1849,2039,3849,4849,5039],[850,1850,2068,3850,4850,5068],[851,1851,2069,3851,4851,5069],[852,1852,2065,3852,4852,5065],[853,1853,2066,3853,4853,5066],[854,1854,2067,3854,4854,5067],[855,1855,2071,3855,4855,5071],[856,1856,2072,3856,4856,5072],[857,1857,2073,3857,4857,5073],[858,1858,2074,3858,4858,5074],[859,1859,2070,3859,4859,5070],[860,1860,2054,3860,4860,5054],[861,1861,2050,3861,4861,5050],[862,1862,2051,3862,4862,5051],[863,1863,2052,3863,4863,5052],[864,1864,2053,3864,4864,5053],[865,1865,2057,3865,4865,5057],[866,1866,2058,3866,4866,5058],[867,1867,2059,3867,4867,5059],[868,1868,2055,3868,4868,5055],[869,1869,2056,3869,4869,5056],[870,1870,2060,3870,4870,5060],[871,1871,2061,3871,4871,5061],[872,1872,2062,3872,4872,5062],[873,1873,2063,3873,4873,5063],[874,1874,2064,3874,4874,5064],[875,1875,2154,3875,4875,5154],[876,1876,2150,3876,4876,5150],[877,1877,2151,3877,4877,5151],[878,1878,2152,3878,4878,5152],[879,1879,2153,3879,4879,5153],[880,1880,2155,3880,4880,5155],[881,1881,2156,3881,4881,5156],[882,1882,2157,3882,4882,5157],[883,1883,2158,3883,4883,5158],[884,1884,2159,3884,4884,5159],[885,1885,2161,3885,4885,5161],[886,1886,2162,3886,4886,5162],[887,1887,2163,3887,4887,5163],[888,1888,2164,3888,4888,5164],[889,1889,2160,3889,4889,5160],[890,1890,2167,3890,4890,5167],[891,1891,2168,3891,4891,5168],[892,1892,2169,3892,4892,5169],[893,1893,2165,3893,4893,5165],[894,1894,2166,3894,4894,5166],[895,1895,2173,3895,4895,5173],[896,1896,2174,3896,4896,5174],[897,1897,2170,3897,4897,5170],[898,1898,2171,3898,4898,5171],[899,1899,2172,3899,4899,5172],[900,1900,2179,3900,4900,5179],[901,1901,2175,3901,4901,5175],[902,1902,2176,3902,4902,5176],[903,1903,2177,3903,4903,5177],[904,1904,2178,3904,4904,5178],[905,1905,2180,3905,4905,5180],[906,1906,2181,3906,4906,5181],[907,1907,2182,3907,4907,5182],[908,1908,2183,3908,4908,5183],[909,1909,2184,3909,4909,5184],[910,1910,2186,3910,4910,5186],[911,1911,2187,3911,4911,5187],[912,1912,2188,3912,4912,5188],[913,1913,2189,3913,4913,5189],[914,1914,2185,3914,4914,5185],[915,1915,2192,3915,4915,5192],[916,1916,2193,3916,4916,5193],[917,1917,2194,3917,4917,5194],[918,1918,2190,3918,4918,5190],[919,1919,2191,3919,4919,5191],[920,1920,2198,3920,4920,5198],[921,1921,2199,3921,4921,5199],[922,1922,2195,3922,4922,5195],[923,1923,2196,3923,4923,5196],[924,1924,2197,3924,4924,5197],[925,1925,2204,3925,4925,5204],[926,1926,2200,3926,4926,5200],[927,1927,2201,3927,4927,5201],[928,1928,2202,3928,4928,5202],[929,1929,2203,3929,4929,5203],[930,1930,2205,3930,4930,5205],[931,1931,2206,3931,4931,5206],[932,1932,2207,3932,4932,5207],[933,1933,2208,3933,4933,5208],[934,1934,2209,3934,4934,5209],[935,1935,2211,3935,4935,5211],[936,1936,2212,3936,4936,5212],[937,1937,2213,3937,4937,5213],[938,1938,2214,3938,4938,5214],[939,1939,2210,3939,4939,5210],[940,1940,2217,3940,4940,5217],[941,1941,2218,3941,4941,5218],[942,1942,2219,3942,4942,5219],[943,1943,2215,3943,4943,5215],[944,1944,2216,3944,4944,5216],[945,1945,2223,3945,4945,5223],[946,1946,2224,3946,4946,5224],[947,1947,2220,3947,4947,5220],[948,1948,2221,3948,4948,5221],[949,1949,2222,3949,4949,5222],[950,1950,2229,3950,4950,5229],[951,1951,2225,3951,4951,5225],[952,1952,2226,3952,4952,5226],[953,1953,2227,3953,4953,5227],[954,1954,2228,3954,4954,5228],[955,1955,2230,3955,4955,5230],[956,1956,2231,3956,4956,5231],[957,1957,2232,3957,4957,5232],[958,1958,2233,3958,4958,5233],[959,1959,2234,3959,4959,5234],[960,1960,2236,3960,4960,5236],[961,1961,2237,3961,4961,5237],[962,1962,2238,3962,4962,5238],[963,1963,2239,3963,4963,5239],[964,1964,2235,3964,4964,5235],[965,1965,2242,3965,4965,5242],[966,1966,2243,3966,4966,5243],[967,1967,2244,3967,4967,5244],[968,1968,2240,3968,4968,5240],[969,1969,2241,3969,4969,5241],[970,1970,2248,3970,4970,5248],[971,1971,2249,3971,4971,5249],[972,1972,2245,3972,4972,5245],[973,1973,2246,3973,4973,5246],[974,1974,2247,3974,4974,5247],[975,1975,2129,3975,4975,5129],[976,1976,2125,3976,4976,5125],[977,1977,2126,3977,4977,5126],[978,1978,2127,3978,4978,5127],[979,1979,2128,3979,4979,5128],[980,1980,2130,3980,4980,5130],[981,1981,2131,3981,4981,5131],[982,1982,2132,3982,4982,5132],[983,1983,2133,3983,4983,5133],[984,1984,2134,3984,4984,5134],[985,1985,2136,3985,4985,5136],[986,1986,2137,3986,4986,5137],[987,1987,2138,3987,4987,5138],[988,1988,2139,3988,4988,5139],[989,1989,2135,3989,4989,5135],[990,1990,2142,3990,4990,5142],[991,1991,2143,3991,4991,5143],[992,1992,2144,3992,4992,5144],[993,1993,2140,3993,4993,5140],[994,1994,2141,3994,4994,5141],[995,1995,2148,3995,4995,5148],[996,1996,2149,3996,4996,5149],[997,1997,2145,3997,4997,5145],[998,1998,2146,3998,4998,5146],[999,1999,2147,3999,4999,5147],[0,1409,6000,8591,9409,10000],[1,1405,6001,8592,9405,10001],[2,1406,6002,8593,9406,10002],[3,1407,6003,8594,9407,10003],[4,1408,6004,8590,9408,10004],[5,1410,6005,8599,9410,10005],[6,1411,6006,8595,9411,10006],[7,1412,6007,8596,9412,10007],[8,1413,6008,8597,9413,10008],[9,1414,6009,8598,9414,10009],[10,1416,6010,8577,9416,10010],[11,1417,6011,8578,9417,10011],[12,1418,6012,8579,9418,10012],[13,1419,6013,8575,9419,10013],[14,1415,6014,8576,9415,10014],[15,1422,6015,8580,9422,10015],[16,1423,6016,8581,9423,10016],[17,1424,6017,8582,9424,10017],[18,1420,6018,8583,9420,10018],[19,1421,6019,8584,9421,10019],[20,1403,6020,8588,9403,10020],[21,1404,6021,8589,9404,10021],[22,1400,6022,8585,9400,10022],[23,1401,6023,8586,9401,10023],[24,1402,6024,8587,9402,10024],[25,1434,6025,8616,9434,10025],[26,1430,6026,8617,9430,10026],[27,1431,6027,8618,9431,10027],[28,1432,6028,8619,9432,10028],[29,1433,6029,8615,9433,10029],[30,1435,6030,8624,9435,10030],[31,1436,6031,8620,9436,10031],[32,1437,6032,8621,9437,10032],[33,1438,6033,8622,9438,10033],[34,1439,6034,8623,9439,10034],[35,1441,6035,8602,9441,10035],[36,1442,6036,8603,9442,10036],[37,1443,6037,8604,9443,10037],[38,1444,6038,8600,9444,10038],[39,1440,6039,8601,9440,10039],[40,1447,6040,8605,9447,10040],[41,1448,6041,8606,9448,10041],[42,1449,6042,8607,9449,10042],[43,1445,6043,8608,9445,10043],[44,1446,6044,8609,9446,10044],[45,1428,6045,8613,9428,10045],[46,1429,6046,8614,9429,10046],[47,1425,6047,8610,9425,10047],[48,1426,6048,8611,9426,10048],[49,1427,6049,8612,9427,10049],[50,1459,6050,8516,9459,10050],[51,1455,6051,8517,9455,10051],[52,1456,6052,8518,9456,10052],[53,1457,6053,8519,9457,10053],[54,1458,6054,8515,9458,10054],[55,1460,6055,8524,9460,10055],[56,1461,6056,8520,9461,10056],[57,1462,6057,8521,9462,10057],[58,1463,6058,8522,9463,10058],[59,1464,6059,8523,9464,10059],[60,1466,6060,8502,9466,10060],[61,1467,6061,8503,9467,10061],[62,1468,6062,8504,9468,10062],[63,1469,6063,8500,9469,10063],[64,1465,6064,8501,9465,10064],[65,1472,6065,8505,9472,10065],[66,1473,6066,8506,9473,10066],[67,1474,6067,8507,9474,10067],[68,1470,6068,8508,9470,10068],[69,1471,6069,8509,9471,10069],[70,1453,6070,8513,9453,10070],[71,1454,6071,8514,9454,10071],[72,1450,6072,8510,9450,10072],[73,1451,6073,8511,9451,10073],[74,1452,6074,8512,9452,10074],[75,1484,6075,8541,9484,10075],[76,1480,6076,8542,9480,10076],[77,1481,6077,8543,9481,10077],[78,1482,6078,8544,9482,10078],[79,1483,6079,8540,9483,10079],[80,1485,6080,8549,9485,10080],[81,1486,6081,8545,9486,10081],[82,1487,6082,8546,9487,10082],[83,1488,6083,8547,9488,10083],[84,1489,6084,8548,9489,10084],[85,1491,6085,8527,9491,10085],[86,1492,6086,8528,9492,10086],[87,1493,6087,8529,9493,10087],[88,1494,6088,8525,9494,10088],[89,1490,6089,8526,9490,10089],[90,1497,6090,8530,9497,10090],[91,1498,6091,8531,9498,10091],[92,1499,6092,8532,9499,10092],[93,1495,6093,8533,9495,10093],[94,1496,6094,8534,9496,10094],[95,1478,6095,8538,9478,10095],[96,1479,6096,8539,9479,10096],[97,1475,6097,8535,9475,10097],[98,1476,6098,8536,9476,10098],[99,1477,6099,8537,9477,10099],[100,1384,6100,8566,9384,10100],[101,1380,6101,8567,9380,10101],[102,1381,6102,8568,9381,10102],[103,1382,6103,8569,9382,10103],[104,1383,6104,8565,9383,10104],[105,1385,6105,8574,9385,10105],[106,1386,6106,8570,9386,10106],[107,1387,6107,8571,9387,10107],[108,1388,6108,8572,9388,10108],[109,1389,6109,8573,9389,10109],[110,1391,6110,8552,9391,10110],[111,1392,6111,8553,9392,10111],[112,1393,6112,8554,9393,10112],[113,1394,6113,8550,9394,10113],[114,1390,6114,8551,9390,10114],[115,1397,6115,8555,9397,10115],[116,1398,6116,8556,9398,10116],[117,1399,6117,8557,9399,10117],[118,1395,6118,8558,9395,10118],[119,1396,6119,8559,9396,10119],[120,1378,6120,8563,9378,10120],[121,1379,6121,8564,9379,10121],[122,1375,6122,8560,9375,10122],[123,1376,6123,8561,9376,10123],[124,1377,6124,8562,9377,10124],[125,1289,6125,8719,9289,10125],[126,1285,6126,8715,9285,10126],[127,1286,6127,8716,9286,10127],[128,1287,6128,8717,9287,10128],[129,1288,6129,8718,9288,10129],[130,1290,6130,8722,9290,10130],[131,1291,6131,8723,9291,10131],[132,1292,6132,8724,9292,10132],[133,1293,6133,8720,9293,10133],[134,1294,6134,8721,9294,10134],[135,1296,6135,8700,9296,10135],[136,1297,6136,8701,9297,10136],[137,1298,6137,8702,9298,10137],[138,1299,6138,8703,9299,10138],[139,1295,6139,8704,9295,10139],[140,1277,6140,8708,9277,10140],[141,1278,6141,8709,9278,10141],[142,1279,6142,8705,9279,10142],[143,1275,6143,8706,9275,10143],[144,1276,6144,8707,9276,10144],[145,1283,6145,8711,9283,10145],[146,1284,6146,8712,9284,10146],[147,1280,6147,8713,9280,10147],[148,1281,6148,8714,9281,10148],[149,1282,6149,8710,9282,10149],[150,1314,6150,8744,9314,10150],[151,1310,6151,8740,9310,10151],[152,1311,6152,8741,9311,10152],[153,1312,6153,8742,9312,10153],[154,1313,6154,8743,9313,10154],[155,1315,6155,8747,9315,10155],[156,1316,6156,8748,9316,10156],[157,1317,6157,8749,9317,10157],[158,1318,6158,8745,9318,10158],[159,1319,6159,8746,9319,10159],[160,1321,6160,8725,9321,10160],[161,1322,6161,8726,9322,10161],[162,1323,6162,8727,9323,10162],[163,1324,6163,8728,9324,10163],[164,1320,6164,8729,9320,10164],[165,1302,6165,8733,9302,10165],[166,1303,6166,8734,9303,10166],[167,1304,6167,8730,9304,10167],[168,1300,6168,8731,9300,10168],[169,1301,6169,8732,9301,10169],[170,1308,6170,8736,9308,10170],[171,1309,6171,8737,9309,10171],[172,1305,6172,8738,9305,10172],[173,1306,6173,8739,9306,10173],[174,1307,6174,8735,9307,10174],[175,1339,6175,8644,9339,10175],[176,1335,6176,8640,9335,10176],[177,1336,6177,8641,9336,10177],[178,1337,6178,8642,9337,10178],[179,1338,6179,8643,9338,10179],[180,1340,6180,8647,9340,10180],[181,1341,6181,8648,9341,10181],[182,1342,6182,8649,9342,10182],[183,1343,6183,8645,9343,10183],[184,1344,6184,8646,9344,10184],[185,1346,6185,8625,9346,10185],[186,1347,6186,8626,9347,10186],[187,1348,6187,8627,9348,10187],[188,1349,6188,8628,9349,10188],[189,1345,6189,8629,9345,10189],[190,1327,6190,8633,9327,10190],[191,1328,6191,8634,9328,10191],[192,1329,6192,8630,9329,10192],[193,1325,6193,8631,9325,10193],[194,1326,6194,8632,9326,10194],[195,1333,6195,8636,9333,10195],[196,1334,6196,8637,9334,10196],[197,1330,6197,8638,9330,10197],[198,1331,6198,8639,9331,10198],[199,1332,6199,8635,9332,10199],[200,1364,6200,8669,9364,10200],[201,1360,6201,8665,9360,10201],[202,1361,6202,8666,9361,10202],[203,1362,6203,8667,9362,10203],[204,1363,6204,8668,9363,10204],[205,1365,6205,8672,9365,10205],[206,1366,6206,8673,9366,10206],[207,1367,6207,8674,9367,10207],[208,1368,6208,8670,9368,10208],[209,1369,6209,8671,9369,10209],[210,1371,6210,8650,9371,10210],[211,1372,6211,8651,9372,10211],[212,1373,6212,8652,9373,10212],[213,1374,6213,8653,9374,10213],[214,1370,6214,8654,9370,10214],[215,1352,6215,8658,9352,10215],[216,1353,6216,8659,9353,10216],[217,1354,6217,8655,9354,10217],[218,1350,6218,8656,9350,10218],[219,1351,6219,8657,9351,10219],[220,1358,6220,8661,9358,10220],[221,1359,6221,8662,9359,10221],[222,1355,6222,8663,9355,10222],[223,1356,6223,8664,9356,10223],[224,1357,6224,8660,9357,10224],[225,1264,6225,8694,9264,10225],[226,1260,6226,8690,9260,10226],[227,1261,6227,8691,9261,10227],[228,1262,6228,8692,9262,10228],[229,1263,6229,8693,9263,10229],[230,1265,6230,8697,9265,10230],[231,1266,6231,8698,9266,10231],[232,1267,6232,8699,9267,10232],[233,1268,6233,8695,9268,10233],[234,1269,6234,8696,9269,10234],[235,1271,6235,8675,9271,10235],[236,1272,6236,8676,9272,10236],[237,1273,6237,8677,9273,10237],[238,1274,6238,8678,9274,10238],[239,1270,6239,8679,9270,10239],[240,1252,6240,8683,9252,10240],[241,1253,6241,8684,9253,10241],[242,1254,6242,8680,9254,10242],[243,1250,6243,8681,9250,10243],[244,1251,6244,8682,9251,10244],[245,1258,6245,8686,9258,10245],[246,1259,6246,8687,9259,10246],[247,1255,6247,8688,9255,10247],[248,1256,6248,8689,9256,10248],[249,1257,6249,8685,9257,10249],[250,1146,6250,8841,9146,10250],[251,1147,6251,8842,9147,10251],[252,1148,6252,8843,9148,10252],[253,1149,6253,8844,9149,10253],[254,1145,6254,8840,9145,10254],[255,1126,6255,8849,9126,10255],[256,1127,6256,8845,9127,10256],[257,1128,6257,8846,9128,10257],[258,1129,6258,8847,9129,10258],[259,1125,6259,8848,9125,10259],[260,1131,6260,8827,9131,10260],[261,1132,6261,8828,9132,10261],[262,1133,6262,8829,9133,10262],[263,1134,6263,8825,9134,10263],[264,1130,6264,8826,9130,10264],[265,1136,6265,8830,9136,10265],[266,1137,6266,8831,9137,10266],[267,1138,6267,8832,9138,10267],[268,1139,6268,8833,9139,10268],[269,1135,6269,8834,9135,10269],[270,1141,6270,8838,9141,10270],[271,1142,6271,8839,9142,10271],[272,1143,6272,8835,9143,10272],[273,1144,6273,8836,9144,10273],[274,1140,6274,8837,9140,10274],[275,1171,6275,8866,9171,10275],[276,1172,6276,8867,9172,10276],[277,1173,6277,8868,9173,10277],[278,1174,6278,8869,9174,10278],[279,1170,6279,8865,9170,10279],[280,1151,6280,8874,9151,10280],[281,1152,6281,8870,9152,10281],[282,1153,6282,8871,9153,10282],[283,1154,6283,8872,9154,10283],[284,1150,6284,8873,9150,10284],[285,1156,6285,8852,9156,10285],[286,1157,6286,8853,9157,10286],[287,1158,6287,8854,9158,10287],[288,1159,6288,8850,9159,10288],[289,1155,6289,8851,9155,10289],[290,1161,6290,8855,9161,10290],[291,1162,6291,8856,9162,10291],[292,1163,6292,8857,9163,10292],[293,1164,6293,8858,9164,10293],[294,1160,6294,8859,9160,10294],[295,1166,6295,8863,9166,10295],[296,1167,6296,8864,9167,10296],[297,1168,6297,8860,9168,10297],[298,1169,6298,8861,9169,10298],[299,1165,6299,8862,9165,10299],[300,1196,6300,8766,9196,10300],[301,1197,6301,8767,9197,10301],[302,1198,6302,8768,9198,10302],[303,1199,6303,8769,9199,10303],[304,1195,6304,8765,9195,10304],[305,1176,6305,8774,9176,10305],[306,1177,6306,8770,9177,10306],[307,1178,6307,8771,9178,10307],[308,1179,6308,8772,9179,10308],[309,1175,6309,8773,9175,10309],[310,1181,6310,8752,9181,10310],[311,1182,6311,8753,9182,10311],[312,1183,6312,8754,9183,10312],[313,1184,6313,8750,9184,10313],[314,1180,6314,8751,9180,10314],[315,1186,6315,8755,9186,10315],[316,1187,6316,8756,9187,10316],[317,1188,6317,8757,9188,10317],[318,1189,6318,8758,9189,10318],[319,1185,6319,8759,9185,10319],[320,1191,6320,8763,9191,10320],[321,1192,6321,8764,9192,10321],[322,1193,6322,8760,9193,10322],[323,1194,6323,8761,9194,10323],[324,1190,6324,8762,9190,10324],[325,1221,6325,8791,9221,10325],[326,1222,6326,8792,9222,10326],[327,1223,6327,8793,9223,10327],[328,1224,6328,8794,9224,10328],[329,1220,6329,8790,9220,10329],[330,1201,6330,8799,9201,10330],[331,1202,6331,8795,9202,10331],[332,1203,6332,8796,9203,10332],[333,1204,6333,8797,9204,10333],[334,1200,6334,8798,9200,10334],[335,1206,6335,8777,9206,10335],[336,1207,6336,8778,9207,10336],[337,1208,6337,8779,9208,10337],[338,1209,6338,8775,9209,10338],[339,1205,6339,8776,9205,10339],[340,1211,6340,8780,9211,10340],[341,1212,6341,8781,9212,10341],[342,1213,6342,8782,9213,10342],[343,1214,6343,8783,9214,10343],[344,1210,6344,8784,9210,10344],[345,1216,6345,8788,9216,10345],[346,1217,6346,8789,9217,10346],[347,1218,6347,8785,9218,10347],[348,1219,6348,8786,9219,10348],[349,1215,6349,8787,9215,10349],[350,1246,6350,8816,9246,10350],[351,1247,6351,8817,9247,10351],[352,1248,6352,8818,9248,10352],[353,1249,6353,8819,9249,10353],[354,1245,6354,8815,9245,10354],[355,1226,6355,8824,9226,10355],[356,1227,6356,8820,9227,10356],[357,1228,6357,8821,9228,10357],[358,1229,6358,8822,9229,10358],[359,1225,6359,8823,9225,10359],[360,1231,6360,8802,9231,10360],[361,1232,6361,8803,9232,10361],[362,1233,6362,8804,9233,10362],[363,1234,6363,8800,9234,10363],[364,1230,6364,8801,9230,10364],[365,1236,6365,8805,9236,10365],[366,1237,6366,8806,9237,10366],[367,1238,6367,8807,9238,10367],[368,1239,6368,8808,9239,10368],[369,1235,6369,8809,9235,10369],[370,1241,6370,8813,9241,10370],[371,1242,6371,8814,9242,10371],[372,1243,6372,8810,9243,10372],[373,1244,6373,8811,9244,10373],[374,1240,6374,8812,9240,10374],[375,1000,6375,8966,9000,10375],[376,1001,6376,8967,9001,10376],[377,1002,6377,8968,9002,10377],[378,1003,6378,8969,9003,10378],[379,1004,6379,8965,9004,10379],[380,1005,6380,8974,9005,10380],[381,1006,6381,8970,9006,10381],[382,1007,6382,8971,9007,10382],[383,1008,6383,8972,9008,10383],[384,1009,6384,8973,9009,10384],[385,1010,6385,8952,9010,10385],[386,1011,6386,8953,9011,10386],[387,1012,6387,8954,9012,10387],[388,1013,6388,8950,9013,10388],[389,1014,6389,8951,9014,10389],[390,1015,6390,8955,9015,10390],[391,1016,6391,8956,9016,10391],[392,1017,6392,8957,9017,10392],[393,1018,6393,8958,9018,10393],[394,1019,6394,8959,9019,10394],[395,1020,6395,8963,9020,10395],[396,1021,6396,8964,9021,10396],[397,1022,6397,8960,9022,10397],[398,1023,6398,8961,9023,10398],[399,1024,6399,8962,9024,10399],[400,1025,6400,8991,9025,10400],[401,1026,6401,8992,9026,10401],[402,1027,6402,8993,9027,10402],[403,1028,6403,8994,9028,10403],[404,1029,6404,8990,9029,10404],[405,1030,6405,8999,9030,10405],[406,1031,6406,8995,9031,10406],[407,1032,6407,8996,9032,10407],[408,1033,6408,8997,9033,10408],[409,1034,6409,8998,9034,10409],[410,1035,6410,8977,9035,10410],[411,1036,6411,8978,9036,10411],[412,1037,6412,8979,9037,10412],[413,1038,6413,8975,9038,10413],[414,1039,6414,8976,9039,10414],[415,1040,6415,8980,9040,10415],[416,1041,6416,8981,9041,10416],[417,1042,6417,8982,9042,10417],[418,1043,6418,8983,9043,10418],[419,1044,6419,8984,9044,10419],[420,1045,6420,8988,9045,10420],[421,1046,6421,8989,9046,10421],[422,1047,6422,8985,9047,10422],[423,1048,6423,8986,9048,10423],[424,1049,6424,8987,9049,10424],[425,1050,6425,8891,9050,10425],[426,1051,6426,8892,9051,10426],[427,1052,6427,8893,9052,10427],[428,1053,6428,8894,9053,10428],[429,1054,6429,8890,9054,10429],[430,1055,6430,8899,9055,10430],[431,1056,6431,8895,9056,10431],[432,1057,6432,8896,9057,10432],[433,1058,6433,8897,9058,10433],[434,1059,6434,8898,9059,10434],[435,1060,6435,8877,9060,10435],[436,1061,6436,8878,9061,10436],[437,1062,6437,8879,9062,10437],[438,1063,6438,8875,9063,10438],[439,1064,6439,8876,9064,10439],[440,1065,6440,8880,9065,10440],[441,1066,6441,8881,9066,10441],[442,1067,6442,8882,9067,10442],[443,1068,6443,8883,9068,10443],[444,1069,6444,8884,9069,10444],[445,1070,6445,8888,9070,10445],[446,1071,6446,8889,9071,10446],[447,1072,6447,8885,9072,10447],[448,1073,6448,8886,9073,10448],[449,1074,6449,8887,9074,10449],[450,1075,6450,8916,9075,10450],[451,1076,6451,8917,9076,10451],[452,1077,6452,8918,9077,10452],[453,1078,6453,8919,9078,10453],[454,1079,6454,8915,9079,10454],[455,1080,6455,8924,9080,10455],[456,1081,6456,8920,9081,10456],[457,1082,6457,8921,9082,10457],[458,1083,6458,8922,9083,10458],[459,1084,6459,8923,9084,10459],[460,1085,6460,8902,9085,10460],[461,1086,6461,8903,9086,10461],[462,1087,6462,8904,9087,10462],[463,1088,6463,8900,9088,10463],[464,1089,6464,8901,9089,10464],[465,1090,6465,8905,9090,10465],[466,1091,6466,8906,9091,10466],[467,1092,6467,8907,9092,10467],[468,1093,6468,8908,9093,10468],[469,1094,6469,8909,9094,10469],[470,1095,6470,8913,9095,10470],[471,1096,6471,8914,9096,10471],[472,1097,6472,8910,9097,10472],[473,1098,6473,8911,9098,10473],[474,1099,6474,8912,9099,10474],[475,1100,6475,8941,9100,10475],[476,1101,6476,8942,9101,10476],[477,1102,6477,8943,9102,10477],[478,1103,6478,8944,9103,10478],[479,1104,6479,8940,9104,10479],[480,1105,6480,8949,9105,10480],[481,1106,6481,8945,9106,10481],[482,1107,6482,8946,9107,10482],[483,1108,6483,8947,9108,10483],[484,1109,6484,8948,9109,10484],[485,1110,6485,8927,9110,10485],[486,1111,6486,8928,9111,10486],[487,1112,6487,8929,9112,10487],[488,1113,6488,8925,9113,10488],[489,1114,6489,8926,9114,10489],[490,1115,6490,8930,9115,10490],[491,1116,6491,8931,9116,10491],[492,1117,6492,8932,9117,10492],[493,1118,6493,8933,9118,10493],[494,1119,6494,8934,9119,10494],[495,1120,6495,8938,9120,10495],[496,1121,6496,8939,9121,10496],[497,1122,6497,8935,9122,10497],[498,1123,6498,8936,9123,10498],[499,1124,6499,8937,9124,10499],[500,1909,6500,8000,9909,10500],[501,1905,6501,8001,9905,10501],[502,1906,6502,8002,9906,10502],[503,1907,6503,8003,9907,10503],[504,1908,6504,8004,9908,10504],[505,1910,6505,8005,9910,10505],[506,1911,6506,8006,9911,10506],[507,1912,6507,8007,9912,10507],[508,1913,6508,8008,9913,10508],[509,1914,6509,8009,9914,10509],[510,1916,6510,8010,9916,10510],[511,1917,6511,8011,9917,10511],[512,1918,6512,8012,9918,10512],[513,1919,6513,8013,9919,10513],[514,1915,6514,8014,9915,10514],[515,1922,6515,8015,9922,10515],[516,1923,6516,8016,9923,10516],[517,1924,6517,8017,9924,10517],[518,1920,6518,8018,9920,10518],[519,1921,6519,8019,9921,10519],[520,1903,6520,8020,9903,10520],[521,1904,6521,8021,9904,10521],[522,1900,6522,8022,9900,10522],[523,1901,6523,8023,9901,10523],[524,1902,6524,8024,9902,10524],[525,1934,6525,8025,9934,10525],[526,1930,6526,8026,9930,10526],[527,1931,6527,8027,9931,10527],[528,1932,6528,8028,9932,10528],[529,1933,6529,8029,9933,10529],[530,1935,6530,8030,9935,10530],[531,1936,6531,8031,9936,10531],[532,1937,6532,8032,9937,10532],[533,1938,6533,8033,9938,10533],[534,1939,6534,8034,9939,10534],[535,1941,6535,8035,9941,10535],[536,1942,6536,8036,9942,10536],[537,1943,6537,8037,9943,10537],[538,1944,6538,8038,9944,10538],[539,1940,6539,8039,9940,10539],[540,1947,6540,8040,9947,10540],[541,1948,6541,8041,9948,10541],[542,1949,6542,8042,9949,10542],[543,1945,6543,8043,9945,10543],[544,1946,6544,8044,9946,10544],[545,1928,6545,8045,9928,10545],[546,1929,6546,8046,9929,10546],[547,1925,6547,8047,9925,10547],[548,1926,6548,8048,9926,10548],[549,1927,6549,8049,9927,10549],[550,1959,6550,8050,9959,10550],[551,1955,6551,8051,9955,10551],[552,1956,6552,8052,9956,10552],[553,1957,6553,8053,9957,10553],[554,1958,6554,8054,9958,10554],[555,1960,6555,8055,9960,10555],[556,1961,6556,8056,9961,10556],[557,1962,6557,8057,9962,10557],[558,1963,6558,8058,9963,10558],[559,1964,6559,8059,9964,10559],[560,1966,6560,8060,9966,10560],[561,1967,6561,8061,9967,10561],[562,1968,6562,8062,9968,10562],[563,1969,6563,8063,9969,10563],[564,1965,6564,8064,9965,10564],[565,1972,6565,8065,9972,10565],[566,1973,6566,8066,9973,10566],[567,1974,6567,8067,9974,10567],[568,1970,6568,8068,9970,10568],[569,1971,6569,8069,9971,10569],[570,1953,6570,8070,9953,10570],[571,1954,6571,8071,9954,10571],[572,1950,6572,8072,9950,10572],[573,1951,6573,8073,9951,10573],[574,1952,6574,8074,9952,10574],[575,1984,6575,8075,9984,10575],[576,1980,6576,8076,9980,10576],[577,1981,6577,8077,9981,10577],[578,1982,6578,8078,9982,10578],[579,1983,6579,8079,9983,10579],[580,1985,6580,8080,9985,10580],[581,1986,6581,8081,9986,10581],[582,1987,6582,8082,9987,10582],[583,1988,6583,8083,9988,10583],[584,1989,6584,8084,9989,10584],[585,1991,6585,8085,9991,10585],[586,1992,6586,8086,9992,10586],[587,1993,6587,8087,9993,10587],[588,1994,6588,8088,9994,10588],[589,1990,6589,8089,9990,10589],[590,1997,6590,8090,9997,10590],[591,1998,6591,8091,9998,10591],[592,1999,6592,8092,9999,10592],[593,1995,6593,8093,9995,10593],[594,1996,6594,8094,9996,10594],[595,1978,6595,8095,9978,10595],[596,1979,6596,8096,9979,10596],[597,1975,6597,8097,9975,10597],[598,1976,6598,8098,9976,10598],[599,1977,6599,8099,9977,10599],[600,1884,6600,8100,9884,10600],[601,1880,6601,8101,9880,10601],[602,1881,6602,8102,9881,10602],[603,1882,6603,8103,9882,10603],[604,1883,6604,8104,9883,10604],[605,1885,6605,8105,9885,10605],[606,1886,6606,8106,9886,10606],[607,1887,6607,8107,9887,10607],[608,1888,6608,8108,9888,10608],[609,1889,6609,8109,9889,10609],[610,1891,6610,8110,9891,10610],[611,1892,6611,8111,9892,10611],[612,1893,6612,8112,9893,10612],[613,1894,6613,8113,9894,10613],[614,1890,6614,8114,9890,10614],[615,1897,6615,8115,9897,10615],[616,1898,6616,8116,9898,10616],[617,1899,6617,8117,9899,10617],[618,1895,6618,8118,9895,10618],[619,1896,6619,8119,9896,10619],[620,1878,6620,8120,9878,10620],[621,1879,6621,8121,9879,10621],[622,1875,6622,8122,9875,10622],[623,1876,6623,8123,9876,10623],[624,1877,6624,8124,9877,10624],[625,1789,6625,8125,9789,10625],[626,1785,6626,8126,9785,10626],[627,1786,6627,8127,9786,10627],[628,1787,6628,8128,9787,10628],[629,1788,6629,8129,9788,10629],[630,1790,6630,8130,9790,10630],[631,1791,6631,8131,9791,10631],[632,1792,6632,8132,9792,10632],[633,1793,6633,8133,9793,10633],[634,1794,6634,8134,9794,10634],[635,1796,6635,8135,9796,10635],[636,1797,6636,8136,9797,10636],[637,1798,6637,8137,9798,10637],[638,1799,6638,8138,9799,10638],[639,1795,6639,8139,9795,10639],[640,1777,6640,8140,9777,10640],[641,1778,6641,8141,9778,10641],[642,1779,6642,8142,9779,10642],[643,1775,6643,8143,9775,10643],[644,1776,6644,8144,9776,10644],[645,1783,6645,8145,9783,10645],[646,1784,6646,8146,9784,10646],[647,1780,6647,8147,9780,10647],[648,1781,6648,8148,9781,10648],[649,1782,6649,8149,9782,10649],[650,1814,6650,8150,9814,10650],[651,1810,6651,8151,9810,10651],[652,1811,6652,8152,9811,10652],[653,1812,6653,8153,9812,10653],[654,1813,6654,8154,9813,10654],[655,1815,6655,8155,9815,10655],[656,1816,6656,8156,9816,10656],[657,1817,6657,8157,9817,10657],[658,1818,6658,8158,9818,10658],[659,1819,6659,8159,9819,10659],[660,1821,6660,8160,9821,10660],[661,1822,6661,8161,9822,10661],[662,1823,6662,8162,9823,10662],[663,1824,6663,8163,9824,10663],[664,1820,6664,8164,9820,10664],[665,1802,6665,8165,9802,10665],[666,1803,6666,8166,9803,10666],[667,1804,6667,8167,9804,10667],[668,1800,6668,8168,9800,10668],[669,1801,6669,8169,9801,10669],[670,1808,6670,8170,9808,10670],[671,1809,6671,8171,9809,10671],[672,1805,6672,8172,9805,10672],[673,1806,6673,8173,9806,10673],[674,1807,6674,8174,9807,10674],[675,1839,6675,8175,9839,10675],[676,1835,6676,8176,9835,10676],[677,1836,6677,8177,9836,10677],[678,1837,6678,8178,9837,10678],[679,1838,6679,8179,9838,10679],[680,1840,6680,8180,9840,10680],[681,1841,6681,8181,9841,10681],[682,1842,6682,8182,9842,10682],[683,1843,6683,8183,9843,10683],[684,1844,6684,8184,9844,10684],[685,1846,6685,8185,9846,10685],[686,1847,6686,8186,9847,10686],[687,1848,6687,8187,9848,10687],[688,1849,6688,8188,9849,10688],[689,1845,6689,8189,9845,10689],[690,1827,6690,8190,9827,10690],[691,1828,6691,8191,9828,10691],[692,1829,6692,8192,9829,10692],[693,1825,6693,8193,9825,10693],[694,1826,6694,8194,9826,10694],[695,1833,6695,8195,9833,10695],[696,1834,6696,8196,9834,10696],[697,1830,6697,8197,9830,10697],[698,1831,6698,8198,9831,10698],[699,1832,6699,8199,9832,10699],[700,1864,6700,8200,9864,10700],[701,1860,6701,8201,9860,10701],[702,1861,6702,8202,9861,10702],[703,1862,6703,8203,9862,10703],[704,1863,6704,8204,9863,10704],[705,1865,6705,8205,9865,10705],[706,1866,6706,8206,9866,10706],[707,1867,6707,8207,9867,10707],[708,1868,6708,8208,9868,10708],[709,1869,6709,8209,9869,10709],[710,1871,6710,8210,9871,10710],[711,1872,6711,8211,9872,10711],[712,1873,6712,8212,9873,10712],[713,1874,6713,8213,9874,10713],[714,1870,6714,8214,9870,10714],[715,1852,6715,8215,9852,10715],[716,1853,6716,8216,9853,10716],[717,1854,6717,8217,9854,10717],[718,1850,6718,8218,9850,10718],[719,1851,6719,8219,9851,10719],[720,1858,6720,8220,9858,10720],[721,1859,6721,8221,9859,10721],[722,1855,6722,8222,9855,10722],[723,1856,6723,8223,9856,10723],[724,1857,6724,8224,9857,10724],[725,1764,6725,8225,9764,10725],[726,1760,6726,8226,9760,10726],[727,1761,6727,8227,9761,10727],[728,1762,6728,8228,9762,10728],[729,1763,6729,8229,9763,10729],[730,1765,6730,8230,9765,10730],[731,1766,6731,8231,9766,10731],[732,1767,6732,8232,9767,10732],[733,1768,6733,8233,9768,10733],[734,1769,6734,8234,9769,10734],[735,1771,6735,8235,9771,10735],[736,1772,6736,8236,9772,10736],[737,1773,6737,8237,9773,10737],[738,1774,6738,8238,9774,10738],[739,1770,6739,8239,9770,10739],[740,1752,6740,8240,9752,10740],[741,1753,6741,8241,9753,10741],[742,1754,6742,8242,9754,10742],[743,1750,6743,8243,9750,10743],[744,1751,6744,8244,9751,10744],[745,1758,6745,8245,9758,10745],[746,1759,6746,8246,9759,10746],[747,1755,6747,8247,9755,10747],[748,1756,6748,8248,9756,10748],[749,1757,6749,8249,9757,10749],[750,1646,6750,8250,9646,10750],[751,1647,6751,8251,9647,10751],[752,1648,6752,8252,9648,10752],[753,1649,6753,8253,9649,10753],[754,1645,6754,8254,9645,10754],[755,1626,6755,8255,9626,10755],[756,1627,6756,8256,9627,10756],[757,1628,6757,8257,9628,10757],[758,1629,6758,8258,9629,10758],[759,1625,6759,8259,9625,10759],[760,1631,6760,8260,9631,10760],[761,1632,6761,8261,9632,10761],[762,1633,6762,8262,9633,10762],[763,1634,6763,8263,9634,10763],[764,1630,6764,8264,9630,10764],[765,1636,6765,8265,9636,10765],[766,1637,6766,8266,9637,10766],[767,1638,6767,8267,9638,10767],[768,1639,6768,8268,9639,10768],[769,1635,6769,8269,9635,10769],[770,1641,6770,8270,9641,10770],[771,1642,6771,8271,9642,10771],[772,1643,6772,8272,9643,10772],[773,1644,6773,8273,9644,10773],[774,1640,6774,8274,9640,10774],[775,1671,6775,8275,9671,10775],[776,1672,6776,8276,9672,10776],[777,1673,6777,8277,9673,10777],[778,1674,6778,8278,9674,10778],[779,1670,6779,8279,9670,10779],[780,1651,6780,8280,9651,10780],[781,1652,6781,8281,9652,10781],[782,1653,6782,8282,9653,10782],[783,1654,6783,8283,9654,10783],[784,1650,6784,8284,9650,10784],[785,1656,6785,8285,9656,10785],[786,1657,6786,8286,9657,10786],[787,1658,6787,8287,9658,10787],[788,1659,6788,8288,9659,10788],[789,1655,6789,8289,9655,10789],[790,1661,6790,8290,9661,10790],[791,1662,6791,8291,9662,10791],[792,1663,6792,8292,9663,10792],[793,1664,6793,8293,9664,10793],[794,1660,6794,8294,9660,10794],[795,1666,6795,8295,9666,10795],[796,1667,6796,8296,9667,10796],[797,1668,6797,8297,9668,10797],[798,1669,6798,8298,9669,10798],[799,1665,6799,8299,9665,10799],[800,1696,6800,8300,9696,10800],[801,1697,6801,8301,9697,10801],[802,1698,6802,8302,9698,10802],[803,1699,6803,8303,9699,10803],[804,1695,6804,8304,9695,10804],[805,1676,6805,8305,9676,10805],[806,1677,6806,8306,9677,10806],[807,1678,6807,8307,9678,10807],[808,1679,6808,8308,9679,10808],[809,1675,6809,8309,9675,10809],[810,1681,6810,8310,9681,10810],[811,1682,6811,8311,9682,10811],[812,1683,6812,8312,9683,10812],[813,1684,6813,8313,9684,10813],[814,1680,6814,8314,9680,10814],[815,1686,6815,8315,9686,10815],[816,1687,6816,8316,9687,10816],[817,1688,6817,8317,9688,10817],[818,1689,6818,8318,9689,10818],[819,1685,6819,8319,9685,10819],[820,1691,6820,8320,9691,10820],[821,1692,6821,8321,9692,10821],[822,1693,6822,8322,9693,10822],[823,1694,6823,8323,9694,10823],[824,1690,6824,8324,9690,10824],[825,1721,6825,8325,9721,10825],[826,1722,6826,8326,9722,10826],[827,1723,6827,8327,9723,10827],[828,1724,6828,8328,9724,10828],[829,1720,6829,8329,9720,10829],[830,1701,6830,8330,9701,10830],[831,1702,6831,8331,9702,10831],[832,1703,6832,8332,9703,10832],[833,1704,6833,8333,9704,10833],[834,1700,6834,8334,9700,10834],[835,1706,6835,8335,9706,10835],[836,1707,6836,8336,9707,10836],[837,1708,6837,8337,9708,10837],[838,1709,6838,8338,9709,10838],[839,1705,6839,8339,9705,10839],[840,1711,6840,8340,9711,10840],[841,1712,6841,8341,9712,10841],[842,1713,6842,8342,9713,10842],[843,1714,6843,8343,9714,10843],[844,1710,6844,8344,9710,10844],[845,1716,6845,8345,9716,10845],[846,1717,6846,8346,9717,10846],[847,1718,6847,8347,9718,10847],[848,1719,6848,8348,9719,10848],[849,1715,6849,8349,9715,10849],[850,1746,6850,8350,9746,10850],[851,1747,6851,8351,9747,10851],[852,1748,6852,8352,9748,10852],[853,1749,6853,8353,9749,10853],[854,1745,6854,8354,9745,10854],[855,1726,6855,8355,9726,10855],[856,1727,6856,8356,9727,10856],[857,1728,6857,8357,9728,10857],[858,1729,6858,8358,9729,10858],[859,1725,6859,8359,9725,10859],[860,1731,6860,8360,9731,10860],[861,1732,6861,8361,9732,10861],[862,1733,6862,8362,9733,10862],[863,1734,6863,8363,9734,10863],[864,1730,6864,8364,9730,10864],[865,1736,6865,8365,9736,10865],[866,1737,6866,8366,9737,10866],[867,1738,6867,8367,9738,10867],[868,1739,6868,8368,9739,10868],[869,1735,6869,8369,9735,10869],[870,1741,6870,8370,9741,10870],[871,1742,6871,8371,9742,10871],[872,1743,6872,8372,9743,10872],[873,1744,6873,8373,9744,10873],[874,1740,6874,8374,9740,10874],[875,1500,6875,8375,9500,10875],[876,1501,6876,8376,9501,10876],[877,1502,6877,8377,9502,10877],[878,1503,6878,8378,9503,10878],[879,1504,6879,8379,9504,10879],[880,1505,6880,8380,9505,10880],[881,1506,6881,8381,9506,10881],[882,1507,6882,8382,9507,10882],[883,1508,6883,8383,9508,10883],[884,1509,6884,8384,9509,10884],[885,1510,6885,8385,9510,10885],[886,1511,6886,8386,9511,10886],[887,1512,6887,8387,9512,10887],[888,1513,6888,8388,9513,10888],[889,1514,6889,8389,9514,10889],[890,1515,6890,8390,9515,10890],[891,1516,6891,8391,9516,10891],[892,1517,6892,8392,9517,10892],[893,1518,6893,8393,9518,10893],[894,1519,6894,8394,9519,10894],[895,1520,6895,8395,9520,10895],[896,1521,6896,8396,9521,10896],[897,1522,6897,8397,9522,10897],[898,1523,6898,8398,9523,10898],[899,1524,6899,8399,9524,10899],[900,1525,6900,8400,9525,10900],[901,1526,6901,8401,9526,10901],[902,1527,6902,8402,9527,10902],[903,1528,6903,8403,9528,10903],[904,1529,6904,8404,9529,10904],[905,1530,6905,8405,9530,10905],[906,1531,6906,8406,9531,10906],[907,1532,6907,8407,9532,10907],[908,1533,6908,8408,9533,10908],[909,1534,6909,8409,9534,10909],[910,1535,6910,8410,9535,10910],[911,1536,6911,8411,9536,10911],[912,1537,6912,8412,9537,10912],[913,1538,6913,8413,9538,10913],[914,1539,6914,8414,9539,10914],[915,1540,6915,8415,9540,10915],[916,1541,6916,8416,9541,10916],[917,1542,6917,8417,9542,10917],[918,1543,6918,8418,9543,10918],[919,1544,6919,8419,9544,10919],[920,1545,6920,8420,9545,10920],[921,1546,6921,8421,9546,10921],[922,1547,6922,8422,9547,10922],[923,1548,6923,8423,9548,10923],[924,1549,6924,8424,9549,10924],[925,1550,6925,8425,9550,10925],[926,1551,6926,8426,9551,10926],[927,1552,6927,8427,9552,10927],[928,1553,6928,8428,9553,10928],[929,1554,6929,8429,9554,10929],[930,1555,6930,8430,9555,10930],[931,1556,6931,8431,9556,10931],[932,1557,6932,8432,9557,10932],[933,1558,6933,8433,9558,10933],[934,1559,6934,8434,9559,10934],[935,1560,6935,8435,9560,10935],[936,1561,6936,8436,9561,10936],[937,1562,6937,8437,9562,10937],[938,1563,6938,8438,9563,10938],[939,1564,6939,8439,9564,10939],[940,1565,6940,8440,9565,10940],[941,1566,6941,8441,9566,10941],[942,1567,6942,8442,9567,10942],[943,1568,6943,8443,9568,10943],[944,1569,6944,8444,9569,10944],[945,1570,6945,8445,9570,10945],[946,1571,6946,8446,9571,10946],[947,1572,6947,8447,9572,10947],[948,1573,6948,8448,9573,10948],[949,1574,6949,8449,9574,10949],[950,1575,6950,8450,9575,10950],[951,1576,6951,8451,9576,10951],[952,1577,6952,8452,9577,10952],[953,1578,6953,8453,9578,10953],[954,1579,6954,8454,9579,10954],[955,1580,6955,8455,9580,10955],[956,1581,6956,8456,9581,10956],[957,1582,6957,8457,9582,10957],[958,1583,6958,8458,9583,10958],[959,1584,6959,8459,9584,10959],[960,1585,6960,8460,9585,10960],[961,1586,6961,8461,9586,10961],[962,1587,6962,8462,9587,10962],[963,1588,6963,8463,9588,10963],[964,1589,6964,8464,9589,10964],[965,1590,6965,8465,9590,10965],[966,1591,6966,8466,9591,10966],[967,1592,6967,8467,9592,10967],[968,1593,6968,8468,9593,10968],[969,1594,6969,8469,9594,10969],[970,1595,6970,8470,9595,10970],[971,1596,6971,8471,9596,10971],[972,1597,6972,8472,9597,10972],[973,1598,6973,8473,9598,10973],[974,1599,6974,8474,9599,10974],[975,1600,6975,8475,9600,10975],[976,1601,6976,8476,9601,10976],[977,1602,6977,8477,9602,10977],[978,1603,6978,8478,9603,10978],[979,1604,6979,8479,9604,10979],[980,1605,6980,8480,9605,10980],[981,1606,6981,8481,9606,10981],[982,1607,6982,8482,9607,10982],[983,1608,6983,8483,9608,10983],[984,1609,6984,8484,9609,10984],[985,1610,6985,8485,9610,10985],[986,1611,6986,8486,9611,10986],[987,1612,6987,8487,9612,10987],[988,1613,6988,8488,9613,10988],[989,1614,6989,8489,9614,10989],[990,1615,6990,8490,9615,10990],[991,1616,6991,8491,9616,10991],[992,1617,6992,8492,9617,10992],[993,1618,6993,8493,9618,10993],[994,1619,6994,8494,9619,10994],[995,1620,6995,8495,9620,10995],[996,1621,6996,8496,9621,10996],[997,1622,6997,8497,9622,10997],[998,1623,6998,8498,9623,10998],[999,1624,6999,8499,9624,10999],[1000,2500,6500,8289,9289,11000],[1001,2501,6501,8285,9285,11001],[1002,2502,6502,8286,9286,11002],[1003,2503,6503,8287,9287,11003],[1004,2504,6504,8288,9288,11004],[1005,2505,6505,8290,9290,11005],[1006,2506,6506,8291,9291,11006],[1007,2507,6507,8292,9292,11007],[1008,2508,6508,8293,9293,11008],[1009,2509,6509,8294,9294,11009],[1010,2510,6510,8296,9296,11010],[1011,2511,6511,8297,9297,11011],[1012,2512,6512,8298,9298,11012],[1013,2513,6513,8299,9299,11013],[1014,2514,6514,8295,9295,11014],[1015,2515,6515,8277,9277,11015],[1016,2516,6516,8278,9278,11016],[1017,2517,6517,8279,9279,11017],[1018,2518,6518,8275,9275,11018],[1019,2519,6519,8276,9276,11019],[1020,2520,6520,8283,9283,11020],[1021,2521,6521,8284,9284,11021],[1022,2522,6522,8280,9280,11022],[1023,2523,6523,8281,9281,11023],[1024,2524,6524,8282,9282,11024],[1025,2525,6525,8314,9314,11025],[1026,2526,6526,8310,9310,11026],[1027,2527,6527,8311,9311,11027],[1028,2528,6528,8312,9312,11028],[1029,2529,6529,8313,9313,11029],[1030,2530,6530,8315,9315,11030],[1031,2531,6531,8316,9316,11031],[1032,2532,6532,8317,9317,11032],[1033,2533,6533,8318,9318,11033],[1034,2534,6534,8319,9319,11034],[1035,2535,6535,8321,9321,11035],[1036,2536,6536,8322,9322,11036],[1037,2537,6537,8323,9323,11037],[1038,2538,6538,8324,9324,11038],[1039,2539,6539,8320,9320,11039],[1040,2540,6540,8302,9302,11040],[1041,2541,6541,8303,9303,11041],[1042,2542,6542,8304,9304,11042],[1043,2543,6543,8300,9300,11043],[1044,2544,6544,8301,9301,11044],[1045,2545,6545,8308,9308,11045],[1046,2546,6546,8309,9309,11046],[1047,2547,6547,8305,9305,11047],[1048,2548,6548,8306,9306,11048],[1049,2549,6549,8307,9307,11049],[1050,2550,6550,8339,9339,11050],[1051,2551,6551,8335,9335,11051],[1052,2552,6552,8336,9336,11052],[1053,2553,6553,8337,9337,11053],[1054,2554,6554,8338,9338,11054],[1055,2555,6555,8340,9340,11055],[1056,2556,6556,8341,9341,11056],[1057,2557,6557,8342,9342,11057],[1058,2558,6558,8343,9343,11058],[1059,2559,6559,8344,9344,11059],[1060,2560,6560,8346,9346,11060],[1061,2561,6561,8347,9347,11061],[1062,2562,6562,8348,9348,11062],[1063,2563,6563,8349,9349,11063],[1064,2564,6564,8345,9345,11064],[1065,2565,6565,8327,9327,11065],[1066,2566,6566,8328,9328,11066],[1067,2567,6567,8329,9329,11067],[1068,2568,6568,8325,9325,11068],[1069,2569,6569,8326,9326,11069],[1070,2570,6570,8333,9333,11070],[1071,2571,6571,8334,9334,11071],[1072,2572,6572,8330,9330,11072],[1073,2573,6573,8331,9331,11073],[1074,2574,6574,8332,9332,11074],[1075,2575,6575,8364,9364,11075],[1076,2576,6576,8360,9360,11076],[1077,2577,6577,8361,9361,11077],[1078,2578,6578,8362,9362,11078],[1079,2579,6579,8363,9363,11079],[1080,2580,6580,8365,9365,11080],[1081,2581,6581,8366,9366,11081],[1082,2582,6582,8367,9367,11082],[1083,2583,6583,8368,9368,11083],[1084,2584,6584,8369,9369,11084],[1085,2585,6585,8371,9371,11085],[1086,2586,6586,8372,9372,11086],[1087,2587,6587,8373,9373,11087],[1088,2588,6588,8374,9374,11088],[1089,2589,6589,8370,9370,11089],[1090,2590,6590,8352,9352,11090],[1091,2591,6591,8353,9353,11091],[1092,2592,6592,8354,9354,11092],[1093,2593,6593,8350,9350,11093],[1094,2594,6594,8351,9351,11094],[1095,2595,6595,8358,9358,11095],[1096,2596,6596,8359,9359,11096],[1097,2597,6597,8355,9355,11097],[1098,2598,6598,8356,9356,11098],[1099,2599,6599,8357,9357,11099],[1100,2600,6600,8264,9264,11100],[1101,2601,6601,8260,9260,11101],[1102,2602,6602,8261,9261,11102],[1103,2603,6603,8262,9262,11103],[1104,2604,6604,8263,9263,11104],[1105,2605,6605,8265,9265,11105],[1106,2606,6606,8266,9266,11106],[1107,2607,6607,8267,9267,11107],[1108,2608,6608,8268,9268,11108],[1109,2609,6609,8269,9269,11109],[1110,2610,6610,8271,9271,11110],[1111,2611,6611,8272,9272,11111],[1112,2612,6612,8273,9273,11112],[1113,2613,6613,8274,9274,11113],[1114,2614,6614,8270,9270,11114],[1115,2615,6615,8252,9252,11115],[1116,2616,6616,8253,9253,11116],[1117,2617,6617,8254,9254,11117],[1118,2618,6618,8250,9250,11118],[1119,2619,6619,8251,9251,11119],[1120,2620,6620,8258,9258,11120],[1121,2621,6621,8259,9259,11121],[1122,2622,6622,8255,9255,11122],[1123,2623,6623,8256,9256,11123],[1124,2624,6624,8257,9257,11124],[1125,2625,6625,8419,9419,11125],[1126,2626,6626,8415,9415,11126],[1127,2627,6627,8416,9416,11127],[1128,2628,6628,8417,9417,11128],[1129,2629,6629,8418,9418,11129],[1130,2630,6630,8420,9420,11130],[1131,2631,6631,8421,9421,11131],[1132,2632,6632,8422,9422,11132],[1133,2633,6633,8423,9423,11133],[1134,2634,6634,8424,9424,11134],[1135,2635,6635,8401,9401,11135],[1136,2636,6636,8402,9402,11136],[1137,2637,6637,8403,9403,11137],[1138,2638,6638,8404,9404,11138],[1139,2639,6639,8400,9400,11139],[1140,2640,6640,8407,9407,11140],[1141,2641,6641,8408,9408,11141],[1142,2642,6642,8409,9409,11142],[1143,2643,6643,8405,9405,11143],[1144,2644,6644,8406,9406,11144],[1145,2645,6645,8413,9413,11145],[1146,2646,6646,8414,9414,11146],[1147,2647,6647,8410,9410,11147],[1148,2648,6648,8411,9411,11148],[1149,2649,6649,8412,9412,11149],[1150,2650,6650,8444,9444,11150],[1151,2651,6651,8440,9440,11151],[1152,2652,6652,8441,9441,11152],[1153,2653,6653,8442,9442,11153],[1154,2654,6654,8443,9443,11154],[1155,2655,6655,8445,9445,11155],[1156,2656,6656,8446,9446,11156],[1157,2657,6657,8447,9447,11157],[1158,2658,6658,8448,9448,11158],[1159,2659,6659,8449,9449,11159],[1160,2660,6660,8426,9426,11160],[1161,2661,6661,8427,9427,11161],[1162,2662,6662,8428,9428,11162],[1163,2663,6663,8429,9429,11163],[1164,2664,6664,8425,9425,11164],[1165,2665,6665,8432,9432,11165],[1166,2666,6666,8433,9433,11166],[1167,2667,6667,8434,9434,11167],[1168,2668,6668,8430,9430,11168],[1169,2669,6669,8431,9431,11169],[1170,2670,6670,8438,9438,11170],[1171,2671,6671,8439,9439,11171],[1172,2672,6672,8435,9435,11172],[1173,2673,6673,8436,9436,11173],[1174,2674,6674,8437,9437,11174],[1175,2675,6675,8469,9469,11175],[1176,2676,6676,8465,9465,11176],[1177,2677,6677,8466,9466,11177],[1178,2678,6678,8467,9467,11178],[1179,2679,6679,8468,9468,11179],[1180,2680,6680,8470,9470,11180],[1181,2681,6681,8471,9471,11181],[1182,2682,6682,8472,9472,11182],[1183,2683,6683,8473,9473,11183],[1184,2684,6684,8474,9474,11184],[1185,2685,6685,8451,9451,11185],[1186,2686,6686,8452,9452,11186],[1187,2687,6687,8453,9453,11187],[1188,2688,6688,8454,9454,11188],[1189,2689,6689,8450,9450,11189],[1190,2690,6690,8457,9457,11190],[1191,2691,6691,8458,9458,11191],[1192,2692,6692,8459,9459,11192],[1193,2693,6693,8455,9455,11193],[1194,2694,6694,8456,9456,11194],[1195,2695,6695,8463,9463,11195],[1196,2696,6696,8464,9464,11196],[1197,2697,6697,8460,9460,11197],[1198,2698,6698,8461,9461,11198],[1199,2699,6699,8462,9462,11199],[1200,2700,6700,8494,9494,11200],[1201,2701,6701,8490,9490,11201],[1202,2702,6702,8491,9491,11202],[1203,2703,6703,8492,9492,11203],[1204,2704,6704,8493,9493,11204],[1205,2705,6705,8495,9495,11205],[1206,2706,6706,8496,9496,11206],[1207,2707,6707,8497,9497,11207],[1208,2708,6708,8498,9498,11208],[1209,2709,6709,8499,9499,11209],[1210,2710,6710,8476,9476,11210],[1211,2711,6711,8477,9477,11211],[1212,2712,6712,8478,9478,11212],[1213,2713,6713,8479,9479,11213],[1214,2714,6714,8475,9475,11214],[1215,2715,6715,8482,9482,11215],[1216,2716,6716,8483,9483,11216],[1217,2717,6717,8484,9484,11217],[1218,2718,6718,8480,9480,11218],[1219,2719,6719,8481,9481,11219],[1220,2720,6720,8488,9488,11220],[1221,2721,6721,8489,9489,11221],[1222,2722,6722,8485,9485,11222],[1223,2723,6723,8486,9486,11223],[1224,2724,6724,8487,9487,11224],[1225,2725,6725,8394,9394,11225],[1226,2726,6726,8390,9390,11226],[1227,2727,6727,8391,9391,11227],[1228,2728,6728,8392,9392,11228],[1229,2729,6729,8393,9393,11229],[1230,2730,6730,8395,9395,11230],[1231,2731,6731,8396,9396,11231],[1232,2732,6732,8397,9397,11232],[1233,2733,6733,8398,9398,11233],[1234,2734,6734,8399,9399,11234],[1235,2735,6735,8376,9376,11235],[1236,2736,6736,8377,9377,11236],[1237,2737,6737,8378,9378,11237],[1238,2738,6738,8379,9379,11238],[1239,2739,6739,8375,9375,11239],[1240,2740,6740,8382,9382,11240],[1241,2741,6741,8383,9383,11241],[1242,2742,6742,8384,9384,11242],[1243,2743,6743,8380,9380,11243],[1244,2744,6744,8381,9381,11244],[1245,2745,6745,8388,9388,11245],[1246,2746,6746,8389,9389,11246],[1247,2747,6747,8385,9385,11247],[1248,2748,6748,8386,9386,11248],[1249,2749,6749,8387,9387,11249],[1250,2750,6750,8125,9125,11250],[1251,2751,6751,8126,9126,11251],[1252,2752,6752,8127,9127,11252],[1253,2753,6753,8128,9128,11253],[1254,2754,6754,8129,9129,11254],[1255,2755,6755,8130,9130,11255],[1256,2756,6756,8131,9131,11256],[1257,2757,6757,8132,9132,11257],[1258,2758,6758,8133,9133,11258],[1259,2759,6759,8134,9134,11259],[1260,2760,6760,8135,9135,11260],[1261,2761,6761,8136,9136,11261],[1262,2762,6762,8137,9137,11262],[1263,2763,6763,8138,9138,11263],[1264,2764,6764,8139,9139,11264],[1265,2765,6765,8140,9140,11265],[1266,2766,6766,8141,9141,11266],[1267,2767,6767,8142,9142,11267],[1268,2768,6768,8143,9143,11268],[1269,2769,6769,8144,9144,11269],[1270,2770,6770,8145,9145,11270],[1271,2771,6771,8146,9146,11271],[1272,2772,6772,8147,9147,11272],[1273,2773,6773,8148,9148,11273],[1274,2774,6774,8149,9149,11274],[1275,2775,6775,8150,9150,11275],[1276,2776,6776,8151,9151,11276],[1277,2777,6777,8152,9152,11277],[1278,2778,6778,8153,9153,11278],[1279,2779,6779,8154,9154,11279],[1280,2780,6780,8155,9155,11280],[1281,2781,6781,8156,9156,11281],[1282,2782,6782,8157,9157,11282],[1283,2783,6783,8158,9158,11283],[1284,2784,6784,8159,9159,11284],[1285,2785,6785,8160,9160,11285],[1286,2786,6786,8161,9161,11286],[1287,2787,6787,8162,9162,11287],[1288,2788,6788,8163,9163,11288],[1289,2789,6789,8164,9164,11289],[1290,2790,6790,8165,9165,11290],[1291,2791,6791,8166,9166,11291],[1292,2792,6792,8167,9167,11292],[1293,2793,6793,8168,9168,11293],[1294,2794,6794,8169,9169,11294],[1295,2795,6795,8170,9170,11295],[1296,2796,6796,8171,9171,11296],[1297,2797,6797,8172,9172,11297],[1298,2798,6798,8173,9173,11298],[1299,2799,6799,8174,9174,11299],[1300,2800,6800,8175,9175,11300],[1301,2801,6801,8176,9176,11301],[1302,2802,6802,8177,9177,11302],[1303,2803,6803,8178,9178,11303],[1304,2804,6804,8179,9179,11304],[1305,2805,6805,8180,9180,11305],[1306,2806,6806,8181,9181,11306],[1307,2807,6807,8182,9182,11307],[1308,2808,6808,8183,9183,11308],[1309,2809,6809,8184,9184,11309],[1310,2810,6810,8185,9185,11310],[1311,2811,6811,8186,9186,11311],[1312,2812,6812,8187,9187,11312],[1313,2813,6813,8188,9188,11313],[1314,2814,6814,8189,9189,11314],[1315,2815,6815,8190,9190,11315],[1316,2816,6816,8191,9191,11316],[1317,2817,6817,8192,9192,11317],[1318,2818,6818,8193,9193,11318],[1319,2819,6819,8194,9194,11319],[1320,2820,6820,8195,9195,11320],[1321,2821,6821,8196,9196,11321],[1322,2822,6822,8197,9197,11322],[1323,2823,6823,8198,9198,11323],[1324,2824,6824,8199,9199,11324],[1325,2825,6825,8200,9200,11325],[1326,2826,6826,8201,9201,11326],[1327,2827,6827,8202,9202,11327],[1328,2828,6828,8203,9203,11328],[1329,2829,6829,8204,9204,11329],[1330,2830,6830,8205,9205,11330],[1331,2831,6831,8206,9206,11331],[1332,2832,6832,8207,9207,11332],[1333,2833,6833,8208,9208,11333],[1334,2834,6834,8209,9209,11334],[1335,2835,6835,8210,9210,11335],[1336,2836,6836,8211,9211,11336],[1337,2837,6837,8212,9212,11337],[1338,2838,6838,8213,9213,11338],[1339,2839,6839,8214,9214,11339],[1340,2840,6840,8215,9215,11340],[1341,2841,6841,8216,9216,11341],[1342,2842,6842,8217,9217,11342],[1343,2843,6843,8218,9218,11343],[1344,2844,6844,8219,9219,11344],[1345,2845,6845,8220,9220,11345],[1346,2846,6846,8221,9221,11346],[1347,2847,6847,8222,9222,11347],[1348,2848,6848,8223,9223,11348],[1349,2849,6849,8224,9224,11349],[1350,2850,6850,8225,9225,11350],[1351,2851,6851,8226,9226,11351],[1352,2852,6852,8227,9227,11352],[1353,2853,6853,8228,9228,11353],[1354,2854,6854,8229,9229,11354],[1355,2855,6855,8230,9230,11355],[1356,2856,6856,8231,9231,11356],[1357,2857,6857,8232,9232,11357],[1358,2858,6858,8233,9233,11358],[1359,2859,6859,8234,9234,11359],[1360,2860,6860,8235,9235,11360],[1361,2861,6861,8236,9236,11361],[1362,2862,6862,8237,9237,11362],[1363,2863,6863,8238,9238,11363],[1364,2864,6864,8239,9239,11364],[1365,2865,6865,8240,9240,11365],[1366,2866,6866,8241,9241,11366],[1367,2867,6867,8242,9242,11367],[1368,2868,6868,8243,9243,11368],[1369,2869,6869,8244,9244,11369],[1370,2870,6870,8245,9245,11370],[1371,2871,6871,8246,9246,11371],[1372,2872,6872,8247,9247,11372],[1373,2873,6873,8248,9248,11373],[1374,2874,6874,8249,9249,11374],[1375,2875,6875,8095,9095,11375],[1376,2876,6876,8096,9096,11376],[1377,2877,6877,8097,9097,11377],[1378,2878,6878,8098,9098,11378],[1379,2879,6879,8099,9099,11379],[1380,2880,6880,8078,9078,11380],[1381,2881,6881,8079,9079,11381],[1382,2882,6882,8075,9075,11382],[1383,2883,6883,8076,9076,11383],[1384,2884,6884,8077,9077,11384],[1385,2885,6885,8081,9081,11385],[1386,2886,6886,8082,9082,11386],[1387,2887,6887,8083,9083,11387],[1388,2888,6888,8084,9084,11388],[1389,2889,6889,8080,9080,11389],[1390,2890,6890,8089,9089,11390],[1391,2891,6891,8085,9085,11391],[1392,2892,6892,8086,9086,11392],[1393,2893,6893,8087,9087,11393],[1394,2894,6894,8088,9088,11394],[1395,2895,6895,8092,9092,11395],[1396,2896,6896,8093,9093,11396],[1397,2897,6897,8094,9094,11397],[1398,2898,6898,8090,9090,11398],[1399,2899,6899,8091,9091,11399],[1400,2900,6900,8120,9120,11400],[1401,2901,6901,8121,9121,11401],[1402,2902,6902,8122,9122,11402],[1403,2903,6903,8123,9123,11403],[1404,2904,6904,8124,9124,11404],[1405,2905,6905,8103,9103,11405],[1406,2906,6906,8104,9104,11406],[1407,2907,6907,8100,9100,11407],[1408,2908,6908,8101,9101,11408],[1409,2909,6909,8102,9102,11409],[1410,2910,6910,8106,9106,11410],[1411,2911,6911,8107,9107,11411],[1412,2912,6912,8108,9108,11412],[1413,2913,6913,8109,9109,11413],[1414,2914,6914,8105,9105,11414],[1415,2915,6915,8114,9114,11415],[1416,2916,6916,8110,9110,11416],[1417,2917,6917,8111,9111,11417],[1418,2918,6918,8112,9112,11418],[1419,2919,6919,8113,9113,11419],[1420,2920,6920,8117,9117,11420],[1421,2921,6921,8118,9118,11421],[1422,2922,6922,8119,9119,11422],[1423,2923,6923,8115,9115,11423],[1424,2924,6924,8116,9116,11424],[1425,2925,6925,8020,9020,11425],[1426,2926,6926,8021,9021,11426],[1427,2927,6927,8022,9022,11427],[1428,2928,6928,8023,9023,11428],[1429,2929,6929,8024,9024,11429],[1430,2930,6930,8003,9003,11430],[1431,2931,6931,8004,9004,11431],[1432,2932,6932,8000,9000,11432],[1433,2933,6933,8001,9001,11433],[1434,2934,6934,8002,9002,11434],[1435,2935,6935,8006,9006,11435],[1436,2936,6936,8007,9007,11436],[1437,2937,6937,8008,9008,11437],[1438,2938,6938,8009,9009,11438],[1439,2939,6939,8005,9005,11439],[1440,2940,6940,8014,9014,11440],[1441,2941,6941,8010,9010,11441],[1442,2942,6942,8011,9011,11442],[1443,2943,6943,8012,9012,11443],[1444,2944,6944,8013,9013,11444],[1445,2945,6945,8017,9017,11445],[1446,2946,6946,8018,9018,11446],[1447,2947,6947,8019,9019,11447],[1448,2948,6948,8015,9015,11448],[1449,2949,6949,8016,9016,11449],[1450,2950,6950,8045,9045,11450],[1451,2951,6951,8046,9046,11451],[1452,2952,6952,8047,9047,11452],[1453,2953,6953,8048,9048,11453],[1454,2954,6954,8049,9049,11454],[1455,2955,6955,8028,9028,11455],[1456,2956,6956,8029,9029,11456],[1457,2957,6957,8025,9025,11457],[1458,2958,6958,8026,9026,11458],[1459,2959,6959,8027,9027,11459],[1460,2960,6960,8031,9031,11460],[1461,2961,6961,8032,9032,11461],[1462,2962,6962,8033,9033,11462],[1463,2963,6963,8034,9034,11463],[1464,2964,6964,8030,9030,11464],[1465,2965,6965,8039,9039,11465],[1466,2966,6966,8035,9035,11466],[1467,2967,6967,8036,9036,11467],[1468,2968,6968,8037,9037,11468],[1469,2969,6969,8038,9038,11469],[1470,2970,6970,8042,9042,11470],[1471,2971,6971,8043,9043,11471],[1472,2972,6972,8044,9044,11472],[1473,2973,6973,8040,9040,11473],[1474,2974,6974,8041,9041,11474],[1475,2975,6975,8070,9070,11475],[1476,2976,6976,8071,9071,11476],[1477,2977,6977,8072,9072,11477],[1478,2978,6978,8073,9073,11478],[1479,2979,6979,8074,9074,11479],[1480,2980,6980,8053,9053,11480],[1481,2981,6981,8054,9054,11481],[1482,2982,6982,8050,9050,11482],[1483,2983,6983,8051,9051,11483],[1484,2984,6984,8052,9052,11484],[1485,2985,6985,8056,9056,11485],[1486,2986,6986,8057,9057,11486],[1487,2987,6987,8058,9058,11487],[1488,2988,6988,8059,9059,11488],[1489,2989,6989,8055,9055,11489],[1490,2990,6990,8064,9064,11490],[1491,2991,6991,8060,9060,11491],[1492,2992,6992,8061,9061,11492],[1493,2993,6993,8062,9062,11493],[1494,2994,6994,8063,9063,11494],[1495,2995,6995,8067,9067,11495],[1496,2996,6996,8068,9068,11496],[1497,2997,6997,8069,9069,11497],[1498,2998,6998,8065,9065,11498],[1499,2999,6999,8066,9066,11499],[1500,2063,6063,8538,9538,11500],[1501,2064,6064,8539,9539,11501],[1502,2060,6060,8535,9535,11502],[1503,2061,6061,8536,9536,11503],[1504,2062,6062,8537,9537,11504],[1505,2065,6065,8544,9544,11505],[1506,2066,6066,8540,9540,11506],[1507,2067,6067,8541,9541,11507],[1508,2068,6068,8542,9542,11508],[1509,2069,6069,8543,9543,11509],[1510,2072,6072,8545,9545,11510],[1511,2073,6073,8546,9546,11511],[1512,2074,6074,8547,9547,11512],[1513,2070,6070,8548,9548,11513],[1514,2071,6071,8549,9549,11514],[1515,2054,6054,8526,9526,11515],[1516,2050,6050,8527,9527,11516],[1517,2051,6051,8528,9528,11517],[1518,2052,6052,8529,9529,11518],[1519,2053,6053,8525,9525,11519],[1520,2056,6056,8532,9532,11520],[1521,2057,6057,8533,9533,11521],[1522,2058,6058,8534,9534,11522],[1523,2059,6059,8530,9530,11523],[1524,2055,6055,8531,9531,11524],[1525,2088,6088,8563,9563,11525],[1526,2089,6089,8564,9564,11526],[1527,2085,6085,8560,9560,11527],[1528,2086,6086,8561,9561,11528],[1529,2087,6087,8562,9562,11529],[1530,2090,6090,8569,9569,11530],[1531,2091,6091,8565,9565,11531],[1532,2092,6092,8566,9566,11532],[1533,2093,6093,8567,9567,11533],[1534,2094,6094,8568,9568,11534],[1535,2097,6097,8570,9570,11535],[1536,2098,6098,8571,9571,11536],[1537,2099,6099,8572,9572,11537],[1538,2095,6095,8573,9573,11538],[1539,2096,6096,8574,9574,11539],[1540,2079,6079,8551,9551,11540],[1541,2075,6075,8552,9552,11541],[1542,2076,6076,8553,9553,11542],[1543,2077,6077,8554,9554,11543],[1544,2078,6078,8550,9550,11544],[1545,2081,6081,8557,9557,11545],[1546,2082,6082,8558,9558,11546],[1547,2083,6083,8559,9559,11547],[1548,2084,6084,8555,9555,11548],[1549,2080,6080,8556,9556,11549],[1550,2113,6113,8588,9588,11550],[1551,2114,6114,8589,9589,11551],[1552,2110,6110,8585,9585,11552],[1553,2111,6111,8586,9586,11553],[1554,2112,6112,8587,9587,11554],[1555,2115,6115,8594,9594,11555],[1556,2116,6116,8590,9590,11556],[1557,2117,6117,8591,9591,11557],[1558,2118,6118,8592,9592,11558],[1559,2119,6119,8593,9593,11559],[1560,2122,6122,8595,9595,11560],[1561,2123,6123,8596,9596,11561],[1562,2124,6124,8597,9597,11562],[1563,2120,6120,8598,9598,11563],[1564,2121,6121,8599,9599,11564],[1565,2104,6104,8576,9576,11565],[1566,2100,6100,8577,9577,11566],[1567,2101,6101,8578,9578,11567],[1568,2102,6102,8579,9579,11568],[1569,2103,6103,8575,9575,11569],[1570,2106,6106,8582,9582,11570],[1571,2107,6107,8583,9583,11571],[1572,2108,6108,8584,9584,11572],[1573,2109,6109,8580,9580,11573],[1574,2105,6105,8581,9581,11574],[1575,2013,6013,8613,9613,11575],[1576,2014,6014,8614,9614,11576],[1577,2010,6010,8610,9610,11577],[1578,2011,6011,8611,9611,11578],[1579,2012,6012,8612,9612,11579],[1580,2015,6015,8619,9619,11580],[1581,2016,6016,8615,9615,11581],[1582,2017,6017,8616,9616,11582],[1583,2018,6018,8617,9617,11583],[1584,2019,6019,8618,9618,11584],[1585,2022,6022,8620,9620,11585],[1586,2023,6023,8621,9621,11586],[1587,2024,6024,8622,9622,11587],[1588,2020,6020,8623,9623,11588],[1589,2021,6021,8624,9624,11589],[1590,2004,6004,8601,9601,11590],[1591,2000,6000,8602,9602,11591],[1592,2001,6001,8603,9603,11592],[1593,2002,6002,8604,9604,11593],[1594,2003,6003,8600,9600,11594],[1595,2006,6006,8607,9607,11595],[1596,2007,6007,8608,9608,11596],[1597,2008,6008,8609,9609,11597],[1598,2009,6009,8605,9605,11598],[1599,2005,6005,8606,9606,11599],[1600,2038,6038,8513,9513,11600],[1601,2039,6039,8514,9514,11601],[1602,2035,6035,8510,9510,11602],[1603,2036,6036,8511,9511,11603],[1604,2037,6037,8512,9512,11604],[1605,2040,6040,8519,9519,11605],[1606,2041,6041,8515,9515,11606],[1607,2042,6042,8516,9516,11607],[1608,2043,6043,8517,9517,11608],[1609,2044,6044,8518,9518,11609],[1610,2047,6047,8520,9520,11610],[1611,2048,6048,8521,9521,11611],[1612,2049,6049,8522,9522,11612],[1613,2045,6045,8523,9523,11613],[1614,2046,6046,8524,9524,11614],[1615,2029,6029,8501,9501,11615],[1616,2025,6025,8502,9502,11616],[1617,2026,6026,8503,9503,11617],[1618,2027,6027,8504,9504,11618],[1619,2028,6028,8500,9500,11619],[1620,2031,6031,8507,9507,11620],[1621,2032,6032,8508,9508,11621],[1622,2033,6033,8509,9509,11622],[1623,2034,6034,8505,9505,11623],[1624,2030,6030,8506,9506,11624],[1625,2185,6185,8721,9721,11625],[1626,2186,6186,8722,9722,11626],[1627,2187,6187,8723,9723,11627],[1628,2188,6188,8724,9724,11628],[1629,2189,6189,8720,9720,11629],[1630,2192,6192,8704,9704,11630],[1631,2193,6193,8700,9700,11631],[1632,2194,6194,8701,9701,11632],[1633,2190,6190,8702,9702,11633],[1634,2191,6191,8703,9703,11634],[1635,2199,6199,8707,9707,11635],[1636,2195,6195,8708,9708,11636],[1637,2196,6196,8709,9709,11637],[1638,2197,6197,8705,9705,11638],[1639,2198,6198,8706,9706,11639],[1640,2176,6176,8710,9710,11640],[1641,2177,6177,8711,9711,11641],[1642,2178,6178,8712,9712,11642],[1643,2179,6179,8713,9713,11643],[1644,2175,6175,8714,9714,11644],[1645,2183,6183,8718,9718,11645],[1646,2184,6184,8719,9719,11646],[1647,2180,6180,8715,9715,11647],[1648,2181,6181,8716,9716,11648],[1649,2182,6182,8717,9717,11649],[1650,2210,6210,8746,9746,11650],[1651,2211,6211,8747,9747,11651],[1652,2212,6212,8748,9748,11652],[1653,2213,6213,8749,9749,11653],[1654,2214,6214,8745,9745,11654],[1655,2217,6217,8729,9729,11655],[1656,2218,6218,8725,9725,11656],[1657,2219,6219,8726,9726,11657],[1658,2215,6215,8727,9727,11658],[1659,2216,6216,8728,9728,11659],[1660,2224,6224,8732,9732,11660],[1661,2220,6220,8733,9733,11661],[1662,2221,6221,8734,9734,11662],[1663,2222,6222,8730,9730,11663],[1664,2223,6223,8731,9731,11664],[1665,2201,6201,8735,9735,11665],[1666,2202,6202,8736,9736,11666],[1667,2203,6203,8737,9737,11667],[1668,2204,6204,8738,9738,11668],[1669,2200,6200,8739,9739,11669],[1670,2208,6208,8743,9743,11670],[1671,2209,6209,8744,9744,11671],[1672,2205,6205,8740,9740,11672],[1673,2206,6206,8741,9741,11673],[1674,2207,6207,8742,9742,11674],[1675,2235,6235,8646,9646,11675],[1676,2236,6236,8647,9647,11676],[1677,2237,6237,8648,9648,11677],[1678,2238,6238,8649,9649,11678],[1679,2239,6239,8645,9645,11679],[1680,2242,6242,8629,9629,11680],[1681,2243,6243,8625,9625,11681],[1682,2244,6244,8626,9626,11682],[1683,2240,6240,8627,9627,11683],[1684,2241,6241,8628,9628,11684],[1685,2249,6249,8632,9632,11685],[1686,2245,6245,8633,9633,11686],[1687,2246,6246,8634,9634,11687],[1688,2247,6247,8630,9630,11688],[1689,2248,6248,8631,9631,11689],[1690,2226,6226,8635,9635,11690],[1691,2227,6227,8636,9636,11691],[1692,2228,6228,8637,9637,11692],[1693,2229,6229,8638,9638,11693],[1694,2225,6225,8639,9639,11694],[1695,2233,6233,8643,9643,11695],[1696,2234,6234,8644,9644,11696],[1697,2230,6230,8640,9640,11697],[1698,2231,6231,8641,9641,11698],[1699,2232,6232,8642,9642,11699],[1700,2135,6135,8671,9671,11700],[1701,2136,6136,8672,9672,11701],[1702,2137,6137,8673,9673,11702],[1703,2138,6138,8674,9674,11703],[1704,2139,6139,8670,9670,11704],[1705,2142,6142,8654,9654,11705],[1706,2143,6143,8650,9650,11706],[1707,2144,6144,8651,9651,11707],[1708,2140,6140,8652,9652,11708],[1709,2141,6141,8653,9653,11709],[1710,2149,6149,8657,9657,11710],[1711,2145,6145,8658,9658,11711],[1712,2146,6146,8659,9659,11712],[1713,2147,6147,8655,9655,11713],[1714,2148,6148,8656,9656,11714],[1715,2126,6126,8660,9660,11715],[1716,2127,6127,8661,9661,11716],[1717,2128,6128,8662,9662,11717],[1718,2129,6129,8663,9663,11718],[1719,2125,6125,8664,9664,11719],[1720,2133,6133,8668,9668,11720],[1721,2134,6134,8669,9669,11721],[1722,2130,6130,8665,9665,11722],[1723,2131,6131,8666,9666,11723],[1724,2132,6132,8667,9667,11724],[1725,2160,6160,8696,9696,11725],[1726,2161,6161,8697,9697,11726],[1727,2162,6162,8698,9698,11727],[1728,2163,6163,8699,9699,11728],[1729,2164,6164,8695,9695,11729],[1730,2167,6167,8679,9679,11730],[1731,2168,6168,8675,9675,11731],[1732,2169,6169,8676,9676,11732],[1733,2165,6165,8677,9677,11733],[1734,2166,6166,8678,9678,11734],[1735,2174,6174,8682,9682,11735],[1736,2170,6170,8683,9683,11736],[1737,2171,6171,8684,9684,11737],[1738,2172,6172,8680,9680,11738],[1739,2173,6173,8681,9681,11739],[1740,2151,6151,8685,9685,11740],[1741,2152,6152,8686,9686,11741],[1742,2153,6153,8687,9687,11742],[1743,2154,6154,8688,9688,11743],[1744,2150,6150,8689,9689,11744],[1745,2158,6158,8693,9693,11745],[1746,2159,6159,8694,9694,11746],[1747,2155,6155,8690,9690,11747],[1748,2156,6156,8691,9691,11748],[1749,2157,6157,8692,9692,11749],[1750,2313,6313,8974,9974,11750],[1751,2314,6314,8970,9970,11751],[1752,2310,6310,8971,9971,11752],[1753,2311,6311,8972,9972,11753],[1754,2312,6312,8973,9973,11754],[1755,2315,6315,8952,9952,11755],[1756,2316,6316,8953,9953,11756],[1757,2317,6317,8954,9954,11757],[1758,2318,6318,8950,9950,11758],[1759,2319,6319,8951,9951,11759],[1760,2322,6322,8955,9955,11760],[1761,2323,6323,8956,9956,11761],[1762,2324,6324,8957,9957,11762],[1763,2320,6320,8958,9958,11763],[1764,2321,6321,8959,9959,11764],[1765,2304,6304,8963,9963,11765],[1766,2300,6300,8964,9964,11766],[1767,2301,6301,8960,9960,11767],[1768,2302,6302,8961,9961,11768],[1769,2303,6303,8962,9962,11769],[1770,2306,6306,8966,9966,11770],[1771,2307,6307,8967,9967,11771],[1772,2308,6308,8968,9968,11772],[1773,2309,6309,8969,9969,11773],[1774,2305,6305,8965,9965,11774],[1775,2338,6338,8999,9999,11775],[1776,2339,6339,8995,9995,11776],[1777,2335,6335,8996,9996,11777],[1778,2336,6336,8997,9997,11778],[1779,2337,6337,8998,9998,11779],[1780,2340,6340,8977,9977,11780],[1781,2341,6341,8978,9978,11781],[1782,2342,6342,8979,9979,11782],[1783,2343,6343,8975,9975,11783],[1784,2344,6344,8976,9976,11784],[1785,2347,6347,8980,9980,11785],[1786,2348,6348,8981,9981,11786],[1787,2349,6349,8982,9982,11787],[1788,2345,6345,8983,9983,11788],[1789,2346,6346,8984,9984,11789],[1790,2329,6329,8988,9988,11790],[1791,2325,6325,8989,9989,11791],[1792,2326,6326,8985,9985,11792],[1793,2327,6327,8986,9986,11793],[1794,2328,6328,8987,9987,11794],[1795,2331,6331,8991,9991,11795],[1796,2332,6332,8992,9992,11796],[1797,2333,6333,8993,9993,11797],[1798,2334,6334,8994,9994,11798],[1799,2330,6330,8990,9990,11799],[1800,2363,6363,8899,9899,11800],[1801,2364,6364,8895,9895,11801],[1802,2360,6360,8896,9896,11802],[1803,2361,6361,8897,9897,11803],[1804,2362,6362,8898,9898,11804],[1805,2365,6365,8877,9877,11805],[1806,2366,6366,8878,9878,11806],[1807,2367,6367,8879,9879,11807],[1808,2368,6368,8875,9875,11808],[1809,2369,6369,8876,9876,11809],[1810,2372,6372,8880,9880,11810],[1811,2373,6373,8881,9881,11811],[1812,2374,6374,8882,9882,11812],[1813,2370,6370,8883,9883,11813],[1814,2371,6371,8884,9884,11814],[1815,2354,6354,8888,9888,11815],[1816,2350,6350,8889,9889,11816],[1817,2351,6351,8885,9885,11817],[1818,2352,6352,8886,9886,11818],[1819,2353,6353,8887,9887,11819],[1820,2356,6356,8891,9891,11820],[1821,2357,6357,8892,9892,11821],[1822,2358,6358,8893,9893,11822],[1823,2359,6359,8894,9894,11823],[1824,2355,6355,8890,9890,11824],[1825,2263,6263,8924,9924,11825],[1826,2264,6264,8920,9920,11826],[1827,2260,6260,8921,9921,11827],[1828,2261,6261,8922,9922,11828],[1829,2262,6262,8923,9923,11829],[1830,2265,6265,8902,9902,11830],[1831,2266,6266,8903,9903,11831],[1832,2267,6267,8904,9904,11832],[1833,2268,6268,8900,9900,11833],[1834,2269,6269,8901,9901,11834],[1835,2272,6272,8905,9905,11835],[1836,2273,6273,8906,9906,11836],[1837,2274,6274,8907,9907,11837],[1838,2270,6270,8908,9908,11838],[1839,2271,6271,8909,9909,11839],[1840,2254,6254,8913,9913,11840],[1841,2250,6250,8914,9914,11841],[1842,2251,6251,8910,9910,11842],[1843,2252,6252,8911,9911,11843],[1844,2253,6253,8912,9912,11844],[1845,2256,6256,8916,9916,11845],[1846,2257,6257,8917,9917,11846],[1847,2258,6258,8918,9918,11847],[1848,2259,6259,8919,9919,11848],[1849,2255,6255,8915,9915,11849],[1850,2288,6288,8949,9949,11850],[1851,2289,6289,8945,9945,11851],[1852,2285,6285,8946,9946,11852],[1853,2286,6286,8947,9947,11853],[1854,2287,6287,8948,9948,11854],[1855,2290,6290,8927,9927,11855],[1856,2291,6291,8928,9928,11856],[1857,2292,6292,8929,9929,11857],[1858,2293,6293,8925,9925,11858],[1859,2294,6294,8926,9926,11859],[1860,2297,6297,8930,9930,11860],[1861,2298,6298,8931,9931,11861],[1862,2299,6299,8932,9932,11862],[1863,2295,6295,8933,9933,11863],[1864,2296,6296,8934,9934,11864],[1865,2279,6279,8938,9938,11865],[1866,2275,6275,8939,9939,11866],[1867,2276,6276,8935,9935,11867],[1868,2277,6277,8936,9936,11868],[1869,2278,6278,8937,9937,11869],[1870,2281,6281,8941,9941,11870],[1871,2282,6282,8942,9942,11871],[1872,2283,6283,8943,9943,11872],[1873,2284,6284,8944,9944,11873],[1874,2280,6280,8940,9940,11874],[1875,2438,6438,8849,9849,11875],[1876,2439,6439,8845,9845,11876],[1877,2435,6435,8846,9846,11877],[1878,2436,6436,8847,9847,11878],[1879,2437,6437,8848,9848,11879],[1880,2440,6440,8827,9827,11880],[1881,2441,6441,8828,9828,11881],[1882,2442,6442,8829,9829,11882],[1883,2443,6443,8825,9825,11883],[1884,2444,6444,8826,9826,11884],[1885,2447,6447,8830,9830,11885],[1886,2448,6448,8831,9831,11886],[1887,2449,6449,8832,9832,11887],[1888,2445,6445,8833,9833,11888],[1889,2446,6446,8834,9834,11889],[1890,2429,6429,8838,9838,11890],[1891,2425,6425,8839,9839,11891],[1892,2426,6426,8835,9835,11892],[1893,2427,6427,8836,9836,11893],[1894,2428,6428,8837,9837,11894],[1895,2431,6431,8841,9841,11895],[1896,2432,6432,8842,9842,11896],[1897,2433,6433,8843,9843,11897],[1898,2434,6434,8844,9844,11898],[1899,2430,6430,8840,9840,11899],[1900,2463,6463,8874,9874,11900],[1901,2464,6464,8870,9870,11901],[1902,2460,6460,8871,9871,11902],[1903,2461,6461,8872,9872,11903],[1904,2462,6462,8873,9873,11904],[1905,2465,6465,8852,9852,11905],[1906,2466,6466,8853,9853,11906],[1907,2467,6467,8854,9854,11907],[1908,2468,6468,8850,9850,11908],[1909,2469,6469,8851,9851,11909],[1910,2472,6472,8855,9855,11910],[1911,2473,6473,8856,9856,11911],[1912,2474,6474,8857,9857,11912],[1913,2470,6470,8858,9858,11913],[1914,2471,6471,8859,9859,11914],[1915,2454,6454,8863,9863,11915],[1916,2450,6450,8864,9864,11916],[1917,2451,6451,8860,9860,11917],[1918,2452,6452,8861,9861,11918],[1919,2453,6453,8862,9862,11919],[1920,2456,6456,8866,9866,11920],[1921,2457,6457,8867,9867,11921],[1922,2458,6458,8868,9868,11922],[1923,2459,6459,8869,9869,11923],[1924,2455,6455,8865,9865,11924],[1925,2488,6488,8774,9774,11925],[1926,2489,6489,8770,9770,11926],[1927,2485,6485,8771,9771,11927],[1928,2486,6486,8772,9772,11928],[1929,2487,6487,8773,9773,11929],[1930,2490,6490,8752,9752,11930],[1931,2491,6491,8753,9753,11931],[1932,2492,6492,8754,9754,11932],[1933,2493,6493,8750,9750,11933],[1934,2494,6494,8751,9751,11934],[1935,2497,6497,8755,9755,11935],[1936,2498,6498,8756,9756,11936],[1937,2499,6499,8757,9757,11937],[1938,2495,6495,8758,9758,11938],[1939,2496,6496,8759,9759,11939],[1940,2479,6479,8763,9763,11940],[1941,2475,6475,8764,9764,11941],[1942,2476,6476,8760,9760,11942],[1943,2477,6477,8761,9761,11943],[1944,2478,6478,8762,9762,11944],[1945,2481,6481,8766,9766,11945],[1946,2482,6482,8767,9767,11946],[1947,2483,6483,8768,9768,11947],[1948,2484,6484,8769,9769,11948],[1949,2480,6480,8765,9765,11949],[1950,2388,6388,8799,9799,11950],[1951,2389,6389,8795,9795,11951],[1952,2385,6385,8796,9796,11952],[1953,2386,6386,8797,9797,11953],[1954,2387,6387,8798,9798,11954],[1955,2390,6390,8777,9777,11955],[1956,2391,6391,8778,9778,11956],[1957,2392,6392,8779,9779,11957],[1958,2393,6393,8775,9775,11958],[1959,2394,6394,8776,9776,11959],[1960,2397,6397,8780,9780,11960],[1961,2398,6398,8781,9781,11961],[1962,2399,6399,8782,9782,11962],[1963,2395,6395,8783,9783,11963],[1964,2396,6396,8784,9784,11964],[1965,2379,6379,8788,9788,11965],[1966,2375,6375,8789,9789,11966],[1967,2376,6376,8785,9785,11967],[1968,2377,6377,8786,9786,11968],[1969,2378,6378,8787,9787,11969],[1970,2381,6381,8791,9791,11970],[1971,2382,6382,8792,9792,11971],[1972,2383,6383,8793,9793,11972],[1973,2384,6384,8794,9794,11973],[1974,2380,6380,8790,9790,11974],[1975,2413,6413,8824,9824,11975],[1976,2414,6414,8820,9820,11976],[1977,2410,6410,8821,9821,11977],[1978,2411,6411,8822,9822,11978],[1979,2412,6412,8823,9823,11979],[1980,2415,6415,8802,9802,11980],[1981,2416,6416,8803,9803,11981],[1982,2417,6417,8804,9804,11982],[1983,2418,6418,8800,9800,11983],[1984,2419,6419,8801,9801,11984],[1985,2422,6422,8805,9805,11985],[1986,2423,6423,8806,9806,11986],[1987,2424,6424,8807,9807,11987],[1988,2420,6420,8808,9808,11988],[1989,2421,6421,8809,9809,11989],[1990,2404,6404,8813,9813,11990],[1991,2400,6400,8814,9814,11991],[1992,2401,6401,8810,9810,11992],[1993,2402,6402,8811,9811,11993],[1994,2403,6403,8812,9812,11994],[1995,2406,6406,8816,9816,11995],[1996,2407,6407,8817,9817,11996],[1997,2408,6408,8818,9818,11997],[1998,2409,6409,8819,9819,11998],[1999,2405,6405,8815,9815,11999],[3000,4542,7000,8272,10272,11268],[3001,4543,7001,8273,10273,11269],[3002,4544,7002,8274,10274,11265],[3003,4540,7003,8270,10270,11266],[3004,4541,7004,8271,10271,11267],[3005,4548,7005,8252,10252,11273],[3006,4549,7006,8253,10253,11274],[3007,4545,7007,8254,10254,11270],[3008,4546,7008,8250,10250,11271],[3009,4547,7009,8251,10251,11272],[3010,4529,7010,8257,10257,11253],[3011,4525,7011,8258,10258,11254],[3012,4526,7012,8259,10259,11250],[3013,4527,7013,8255,10255,11251],[3014,4528,7014,8256,10256,11252],[3015,4530,7015,8262,10262,11258],[3016,4531,7016,8263,10263,11259],[3017,4532,7017,8264,10264,11255],[3018,4533,7018,8260,10260,11256],[3019,4534,7019,8261,10261,11257],[3020,4536,7020,8267,10267,11263],[3021,4537,7021,8268,10268,11264],[3022,4538,7022,8269,10269,11260],[3023,4539,7023,8265,10265,11261],[3024,4535,7024,8266,10266,11262],[3025,4567,7025,8297,10297,11293],[3026,4568,7026,8298,10298,11294],[3027,4569,7027,8299,10299,11290],[3028,4565,7028,8295,10295,11291],[3029,4566,7029,8296,10296,11292],[3030,4573,7030,8277,10277,11298],[3031,4574,7031,8278,10278,11299],[3032,4570,7032,8279,10279,11295],[3033,4571,7033,8275,10275,11296],[3034,4572,7034,8276,10276,11297],[3035,4554,7035,8282,10282,11278],[3036,4550,7036,8283,10283,11279],[3037,4551,7037,8284,10284,11275],[3038,4552,7038,8280,10280,11276],[3039,4553,7039,8281,10281,11277],[3040,4555,7040,8287,10287,11283],[3041,4556,7041,8288,10288,11284],[3042,4557,7042,8289,10289,11280],[3043,4558,7043,8285,10285,11281],[3044,4559,7044,8286,10286,11282],[3045,4561,7045,8292,10292,11288],[3046,4562,7046,8293,10293,11289],[3047,4563,7047,8294,10294,11285],[3048,4564,7048,8290,10290,11286],[3049,4560,7049,8291,10291,11287],[3050,4592,7050,8322,10322,11318],[3051,4593,7051,8323,10323,11319],[3052,4594,7052,8324,10324,11315],[3053,4590,7053,8320,10320,11316],[3054,4591,7054,8321,10321,11317],[3055,4598,7055,8302,10302,11323],[3056,4599,7056,8303,10303,11324],[3057,4595,7057,8304,10304,11320],[3058,4596,7058,8300,10300,11321],[3059,4597,7059,8301,10301,11322],[3060,4579,7060,8307,10307,11303],[3061,4575,7061,8308,10308,11304],[3062,4576,7062,8309,10309,11300],[3063,4577,7063,8305,10305,11301],[3064,4578,7064,8306,10306,11302],[3065,4580,7065,8312,10312,11308],[3066,4581,7066,8313,10313,11309],[3067,4582,7067,8314,10314,11305],[3068,4583,7068,8310,10310,11306],[3069,4584,7069,8311,10311,11307],[3070,4586,7070,8317,10317,11313],[3071,4587,7071,8318,10318,11314],[3072,4588,7072,8319,10319,11310],[3073,4589,7073,8315,10315,11311],[3074,4585,7074,8316,10316,11312],[3075,4617,7075,8347,10347,11343],[3076,4618,7076,8348,10348,11344],[3077,4619,7077,8349,10349,11340],[3078,4615,7078,8345,10345,11341],[3079,4616,7079,8346,10346,11342],[3080,4623,7080,8327,10327,11348],[3081,4624,7081,8328,10328,11349],[3082,4620,7082,8329,10329,11345],[3083,4621,7083,8325,10325,11346],[3084,4622,7084,8326,10326,11347],[3085,4604,7085,8332,10332,11328],[3086,4600,7086,8333,10333,11329],[3087,4601,7087,8334,10334,11325],[3088,4602,7088,8330,10330,11326],[3089,4603,7089,8331,10331,11327],[3090,4605,7090,8337,10337,11333],[3091,4606,7091,8338,10338,11334],[3092,4607,7092,8339,10339,11330],[3093,4608,7093,8335,10335,11331],[3094,4609,7094,8336,10336,11332],[3095,4611,7095,8342,10342,11338],[3096,4612,7096,8343,10343,11339],[3097,4613,7097,8344,10344,11335],[3098,4614,7098,8340,10340,11336],[3099,4610,7099,8341,10341,11337],[3100,4517,7100,8372,10372,11368],[3101,4518,7101,8373,10373,11369],[3102,4519,7102,8374,10374,11365],[3103,4515,7103,8370,10370,11366],[3104,4516,7104,8371,10371,11367],[3105,4523,7105,8352,10352,11373],[3106,4524,7106,8353,10353,11374],[3107,4520,7107,8354,10354,11370],[3108,4521,7108,8350,10350,11371],[3109,4522,7109,8351,10351,11372],[3110,4504,7110,8357,10357,11353],[3111,4500,7111,8358,10358,11354],[3112,4501,7112,8359,10359,11350],[3113,4502,7113,8355,10355,11351],[3114,4503,7114,8356,10356,11352],[3115,4505,7115,8362,10362,11358],[3116,4506,7116,8363,10363,11359],[3117,4507,7117,8364,10364,11355],[3118,4508,7118,8360,10360,11356],[3119,4509,7119,8361,10361,11357],[3120,4511,7120,8367,10367,11363],[3121,4512,7121,8368,10368,11364],[3122,4513,7122,8369,10369,11360],[3123,4514,7123,8365,10365,11361],[3124,4510,7124,8366,10366,11362],[3125,4666,7125,8378,10378,11430],[3126,4667,7126,8379,10379,11431],[3127,4668,7127,8375,10375,11432],[3128,4669,7128,8376,10376,11433],[3129,4665,7129,8377,10377,11434],[3130,4672,7130,8383,10383,11437],[3131,4673,7131,8384,10384,11438],[3132,4674,7132,8380,10380,11439],[3133,4670,7133,8381,10381,11435],[3134,4671,7134,8382,10382,11436],[3135,4653,7135,8388,10388,11444],[3136,4654,7136,8389,10389,11440],[3137,4650,7137,8385,10385,11441],[3138,4651,7138,8386,10386,11442],[3139,4652,7139,8387,10387,11443],[3140,4659,7140,8393,10393,11446],[3141,4655,7141,8394,10394,11447],[3142,4656,7142,8390,10390,11448],[3143,4657,7143,8391,10391,11449],[3144,4658,7144,8392,10392,11445],[3145,4660,7145,8398,10398,11428],[3146,4661,7146,8399,10399,11429],[3147,4662,7147,8395,10395,11425],[3148,4663,7148,8396,10396,11426],[3149,4664,7149,8397,10397,11427],[3150,4691,7150,8403,10403,11455],[3151,4692,7151,8404,10404,11456],[3152,4693,7152,8400,10400,11457],[3153,4694,7153,8401,10401,11458],[3154,4690,7154,8402,10402,11459],[3155,4697,7155,8408,10408,11462],[3156,4698,7156,8409,10409,11463],[3157,4699,7157,8405,10405,11464],[3158,4695,7158,8406,10406,11460],[3159,4696,7159,8407,10407,11461],[3160,4678,7160,8413,10413,11469],[3161,4679,7161,8414,10414,11465],[3162,4675,7162,8410,10410,11466],[3163,4676,7163,8411,10411,11467],[3164,4677,7164,8412,10412,11468],[3165,4684,7165,8418,10418,11471],[3166,4680,7166,8419,10419,11472],[3167,4681,7167,8415,10415,11473],[3168,4682,7168,8416,10416,11474],[3169,4683,7169,8417,10417,11470],[3170,4685,7170,8423,10423,11453],[3171,4686,7171,8424,10424,11454],[3172,4687,7172,8420,10420,11450],[3173,4688,7173,8421,10421,11451],[3174,4689,7174,8422,10422,11452],[3175,4716,7175,8428,10428,11480],[3176,4717,7176,8429,10429,11481],[3177,4718,7177,8425,10425,11482],[3178,4719,7178,8426,10426,11483],[3179,4715,7179,8427,10427,11484],[3180,4722,7180,8433,10433,11487],[3181,4723,7181,8434,10434,11488],[3182,4724,7182,8430,10430,11489],[3183,4720,7183,8431,10431,11485],[3184,4721,7184,8432,10432,11486],[3185,4703,7185,8438,10438,11494],[3186,4704,7186,8439,10439,11490],[3187,4700,7187,8435,10435,11491],[3188,4701,7188,8436,10436,11492],[3189,4702,7189,8437,10437,11493],[3190,4709,7190,8443,10443,11496],[3191,4705,7191,8444,10444,11497],[3192,4706,7192,8440,10440,11498],[3193,4707,7193,8441,10441,11499],[3194,4708,7194,8442,10442,11495],[3195,4710,7195,8448,10448,11478],[3196,4711,7196,8449,10449,11479],[3197,4712,7197,8445,10445,11475],[3198,4713,7198,8446,10446,11476],[3199,4714,7199,8447,10447,11477],[3200,4741,7200,8453,10453,11380],[3201,4742,7201,8454,10454,11381],[3202,4743,7202,8450,10450,11382],[3203,4744,7203,8451,10451,11383],[3204,4740,7204,8452,10452,11384],[3205,4747,7205,8458,10458,11387],[3206,4748,7206,8459,10459,11388],[3207,4749,7207,8455,10455,11389],[3208,4745,7208,8456,10456,11385],[3209,4746,7209,8457,10457,11386],[3210,4728,7210,8463,10463,11394],[3211,4729,7211,8464,10464,11390],[3212,4725,7212,8460,10460,11391],[3213,4726,7213,8461,10461,11392],[3214,4727,7214,8462,10462,11393],[3215,4734,7215,8468,10468,11396],[3216,4730,7216,8469,10469,11397],[3217,4731,7217,8465,10465,11398],[3218,4732,7218,8466,10466,11399],[3219,4733,7219,8467,10467,11395],[3220,4735,7220,8473,10473,11378],[3221,4736,7221,8474,10474,11379],[3222,4737,7222,8470,10470,11375],[3223,4738,7223,8471,10471,11376],[3224,4739,7224,8472,10472,11377],[3225,4641,7225,8478,10478,11405],[3226,4642,7226,8479,10479,11406],[3227,4643,7227,8475,10475,11407],[3228,4644,7228,8476,10476,11408],[3229,4640,7229,8477,10477,11409],[3230,4647,7230,8483,10483,11412],[3231,4648,7231,8484,10484,11413],[3232,4649,7232,8480,10480,11414],[3233,4645,7233,8481,10481,11410],[3234,4646,7234,8482,10482,11411],[3235,4628,7235,8488,10488,11419],[3236,4629,7236,8489,10489,11415],[3237,4625,7237,8485,10485,11416],[3238,4626,7238,8486,10486,11417],[3239,4627,7239,8487,10487,11418],[3240,4634,7240,8493,10493,11421],[3241,4630,7241,8494,10494,11422],[3242,4631,7242,8490,10490,11423],[3243,4632,7243,8491,10491,11424],[3244,4633,7244,8492,10492,11420],[3245,4635,7245,8498,10498,11403],[3246,4636,7246,8499,10499,11404],[3247,4637,7247,8495,10495,11400],[3248,4638,7248,8496,10496,11401],[3249,4639,7249,8497,10497,11402],[3250,4765,7250,8191,10191,11066],[3251,4766,7251,8192,10192,11067],[3252,4767,7252,8193,10193,11068],[3253,4768,7253,8194,10194,11069],[3254,4769,7254,8190,10190,11065],[3255,4770,7255,8198,10198,11073],[3256,4771,7256,8199,10199,11074],[3257,4772,7257,8195,10195,11070],[3258,4773,7258,8196,10196,11071],[3259,4774,7259,8197,10197,11072],[3260,4750,7260,8175,10175,11050],[3261,4751,7261,8176,10176,11051],[3262,4752,7262,8177,10177,11052],[3263,4753,7263,8178,10178,11053],[3264,4754,7264,8179,10179,11054],[3265,4755,7265,8182,10182,11057],[3266,4756,7266,8183,10183,11058],[3267,4757,7267,8184,10184,11059],[3268,4758,7268,8180,10180,11055],[3269,4759,7269,8181,10181,11056],[3270,4760,7270,8189,10189,11064],[3271,4761,7271,8185,10185,11060],[3272,4762,7272,8186,10186,11061],[3273,4763,7273,8187,10187,11062],[3274,4764,7274,8188,10188,11063],[3275,4790,7275,8216,10216,11091],[3276,4791,7276,8217,10217,11092],[3277,4792,7277,8218,10218,11093],[3278,4793,7278,8219,10219,11094],[3279,4794,7279,8215,10215,11090],[3280,4795,7280,8223,10223,11098],[3281,4796,7281,8224,10224,11099],[3282,4797,7282,8220,10220,11095],[3283,4798,7283,8221,10221,11096],[3284,4799,7284,8222,10222,11097],[3285,4775,7285,8200,10200,11075],[3286,4776,7286,8201,10201,11076],[3287,4777,7287,8202,10202,11077],[3288,4778,7288,8203,10203,11078],[3289,4779,7289,8204,10204,11079],[3290,4780,7290,8207,10207,11082],[3291,4781,7291,8208,10208,11083],[3292,4782,7292,8209,10209,11084],[3293,4783,7293,8205,10205,11080],[3294,4784,7294,8206,10206,11081],[3295,4785,7295,8214,10214,11089],[3296,4786,7296,8210,10210,11085],[3297,4787,7297,8211,10211,11086],[3298,4788,7298,8212,10212,11087],[3299,4789,7299,8213,10213,11088],[3300,4815,7300,8241,10241,11116],[3301,4816,7301,8242,10242,11117],[3302,4817,7302,8243,10243,11118],[3303,4818,7303,8244,10244,11119],[3304,4819,7304,8240,10240,11115],[3305,4820,7305,8248,10248,11123],[3306,4821,7306,8249,10249,11124],[3307,4822,7307,8245,10245,11120],[3308,4823,7308,8246,10246,11121],[3309,4824,7309,8247,10247,11122],[3310,4800,7310,8225,10225,11100],[3311,4801,7311,8226,10226,11101],[3312,4802,7312,8227,10227,11102],[3313,4803,7313,8228,10228,11103],[3314,4804,7314,8229,10229,11104],[3315,4805,7315,8232,10232,11107],[3316,4806,7316,8233,10233,11108],[3317,4807,7317,8234,10234,11109],[3318,4808,7318,8230,10230,11105],[3319,4809,7319,8231,10231,11106],[3320,4810,7320,8239,10239,11114],[3321,4811,7321,8235,10235,11110],[3322,4812,7322,8236,10236,11111],[3323,4813,7323,8237,10237,11112],[3324,4814,7324,8238,10238,11113],[3325,4840,7325,8141,10141,11016],[3326,4841,7326,8142,10142,11017],[3327,4842,7327,8143,10143,11018],[3328,4843,7328,8144,10144,11019],[3329,4844,7329,8140,10140,11015],[3330,4845,7330,8148,10148,11023],[3331,4846,7331,8149,10149,11024],[3332,4847,7332,8145,10145,11020],[3333,4848,7333,8146,10146,11021],[3334,4849,7334,8147,10147,11022],[3335,4825,7335,8125,10125,11000],[3336,4826,7336,8126,10126,11001],[3337,4827,7337,8127,10127,11002],[3338,4828,7338,8128,10128,11003],[3339,4829,7339,8129,10129,11004],[3340,4830,7340,8132,10132,11007],[3341,4831,7341,8133,10133,11008],[3342,4832,7342,8134,10134,11009],[3343,4833,7343,8130,10130,11005],[3344,4834,7344,8131,10131,11006],[3345,4835,7345,8139,10139,11014],[3346,4836,7346,8135,10135,11010],[3347,4837,7347,8136,10136,11011],[3348,4838,7348,8137,10137,11012],[3349,4839,7349,8138,10138,11013],[3350,4865,7350,8166,10166,11041],[3351,4866,7351,8167,10167,11042],[3352,4867,7352,8168,10168,11043],[3353,4868,7353,8169,10169,11044],[3354,4869,7354,8165,10165,11040],[3355,4870,7355,8173,10173,11048],[3356,4871,7356,8174,10174,11049],[3357,4872,7357,8170,10170,11045],[3358,4873,7358,8171,10171,11046],[3359,4874,7359,8172,10172,11047],[3360,4850,7360,8150,10150,11025],[3361,4851,7361,8151,10151,11026],[3362,4852,7362,8152,10152,11027],[3363,4853,7363,8153,10153,11028],[3364,4854,7364,8154,10154,11029],[3365,4855,7365,8157,10157,11032],[3366,4856,7366,8158,10158,11033],[3367,4857,7367,8159,10159,11034],[3368,4858,7368,8155,10155,11030],[3369,4859,7369,8156,10156,11031],[3370,4860,7370,8164,10164,11039],[3371,4861,7371,8160,10160,11035],[3372,4862,7372,8161,10161,11036],[3373,4863,7373,8162,10162,11037],[3374,4864,7374,8163,10163,11038],[3375,4893,7375,8011,10011,11128],[3376,4894,7376,8012,10012,11129],[3377,4890,7377,8013,10013,11125],[3378,4891,7378,8014,10014,11126],[3379,4892,7379,8010,10010,11127],[3380,4898,7380,8016,10016,11133],[3381,4899,7381,8017,10017,11134],[3382,4895,7382,8018,10018,11130],[3383,4896,7383,8019,10019,11131],[3384,4897,7384,8015,10015,11132],[3385,4878,7385,8021,10021,11138],[3386,4879,7386,8022,10022,11139],[3387,4875,7387,8023,10023,11135],[3388,4876,7388,8024,10024,11136],[3389,4877,7389,8020,10020,11137],[3390,4883,7390,8001,10001,11143],[3391,4884,7391,8002,10002,11144],[3392,4880,7392,8003,10003,11140],[3393,4881,7393,8004,10004,11141],[3394,4882,7394,8000,10000,11142],[3395,4888,7395,8006,10006,11148],[3396,4889,7396,8007,10007,11149],[3397,4885,7397,8008,10008,11145],[3398,4886,7398,8009,10009,11146],[3399,4887,7399,8005,10005,11147],[3400,4918,7400,8036,10036,11153],[3401,4919,7401,8037,10037,11154],[3402,4915,7402,8038,10038,11150],[3403,4916,7403,8039,10039,11151],[3404,4917,7404,8035,10035,11152],[3405,4923,7405,8041,10041,11158],[3406,4924,7406,8042,10042,11159],[3407,4920,7407,8043,10043,11155],[3408,4921,7408,8044,10044,11156],[3409,4922,7409,8040,10040,11157],[3410,4903,7410,8046,10046,11163],[3411,4904,7411,8047,10047,11164],[3412,4900,7412,8048,10048,11160],[3413,4901,7413,8049,10049,11161],[3414,4902,7414,8045,10045,11162],[3415,4908,7415,8026,10026,11168],[3416,4909,7416,8027,10027,11169],[3417,4905,7417,8028,10028,11165],[3418,4906,7418,8029,10029,11166],[3419,4907,7419,8025,10025,11167],[3420,4913,7420,8031,10031,11173],[3421,4914,7421,8032,10032,11174],[3422,4910,7422,8033,10033,11170],[3423,4911,7423,8034,10034,11171],[3424,4912,7424,8030,10030,11172],[3425,4943,7425,8061,10061,11178],[3426,4944,7426,8062,10062,11179],[3427,4940,7427,8063,10063,11175],[3428,4941,7428,8064,10064,11176],[3429,4942,7429,8060,10060,11177],[3430,4948,7430,8066,10066,11183],[3431,4949,7431,8067,10067,11184],[3432,4945,7432,8068,10068,11180],[3433,4946,7433,8069,10069,11181],[3434,4947,7434,8065,10065,11182],[3435,4928,7435,8071,10071,11188],[3436,4929,7436,8072,10072,11189],[3437,4925,7437,8073,10073,11185],[3438,4926,7438,8074,10074,11186],[3439,4927,7439,8070,10070,11187],[3440,4933,7440,8051,10051,11193],[3441,4934,7441,8052,10052,11194],[3442,4930,7442,8053,10053,11190],[3443,4931,7443,8054,10054,11191],[3444,4932,7444,8050,10050,11192],[3445,4938,7445,8056,10056,11198],[3446,4939,7446,8057,10057,11199],[3447,4935,7447,8058,10058,11195],[3448,4936,7448,8059,10059,11196],[3449,4937,7449,8055,10055,11197],[3450,4968,7450,8086,10086,11203],[3451,4969,7451,8087,10087,11204],[3452,4965,7452,8088,10088,11200],[3453,4966,7453,8089,10089,11201],[3454,4967,7454,8085,10085,11202],[3455,4973,7455,8091,10091,11208],[3456,4974,7456,8092,10092,11209],[3457,4970,7457,8093,10093,11205],[3458,4971,7458,8094,10094,11206],[3459,4972,7459,8090,10090,11207],[3460,4953,7460,8096,10096,11213],[3461,4954,7461,8097,10097,11214],[3462,4950,7462,8098,10098,11210],[3463,4951,7463,8099,10099,11211],[3464,4952,7464,8095,10095,11212],[3465,4958,7465,8076,10076,11218],[3466,4959,7466,8077,10077,11219],[3467,4955,7467,8078,10078,11215],[3468,4956,7468,8079,10079,11216],[3469,4957,7469,8075,10075,11217],[3470,4963,7470,8081,10081,11223],[3471,4964,7471,8082,10082,11224],[3472,4960,7472,8083,10083,11220],[3473,4961,7473,8084,10084,11221],[3474,4962,7474,8080,10080,11222],[3475,4993,7475,8111,10111,11228],[3476,4994,7476,8112,10112,11229],[3477,4990,7477,8113,10113,11225],[3478,4991,7478,8114,10114,11226],[3479,4992,7479,8110,10110,11227],[3480,4998,7480,8116,10116,11233],[3481,4999,7481,8117,10117,11234],[3482,4995,7482,8118,10118,11230],[3483,4996,7483,8119,10119,11231],[3484,4997,7484,8115,10115,11232],[3485,4978,7485,8121,10121,11238],[3486,4979,7486,8122,10122,11239],[3487,4975,7487,8123,10123,11235],[3488,4976,7488,8124,10124,11236],[3489,4977,7489,8120,10120,11237],[3490,4983,7490,8101,10101,11243],[3491,4984,7491,8102,10102,11244],[3492,4980,7492,8103,10103,11240],[3493,4981,7493,8104,10104,11241],[3494,4982,7494,8100,10100,11242],[3495,4988,7495,8106,10106,11248],[3496,4989,7496,8107,10107,11249],[3497,4985,7497,8108,10108,11245],[3498,4986,7498,8109,10109,11246],[3499,4987,7499,8105,10105,11247],[3500,4050,7500,8822,10822,11745],[3501,4051,7501,8823,10823,11746],[3502,4052,7502,8824,10824,11747],[3503,4053,7503,8820,10820,11748],[3504,4054,7504,8821,10821,11749],[3505,4057,7505,8804,10804,11729],[3506,4058,7506,8800,10800,11725],[3507,4059,7507,8801,10801,11726],[3508,4055,7508,8802,10802,11727],[3509,4056,7509,8803,10803,11728],[3510,4064,7510,8806,10806,11733],[3511,4060,7511,8807,10807,11734],[3512,4061,7512,8808,10808,11730],[3513,4062,7513,8809,10809,11731],[3514,4063,7514,8805,10805,11732],[3515,4066,7515,8813,10813,11737],[3516,4067,7516,8814,10814,11738],[3517,4068,7517,8810,10810,11739],[3518,4069,7518,8811,10811,11735],[3519,4065,7519,8812,10812,11736],[3520,4073,7520,8815,10815,11741],[3521,4074,7521,8816,10816,11742],[3522,4070,7522,8817,10817,11743],[3523,4071,7523,8818,10818,11744],[3524,4072,7524,8819,10819,11740],[3525,4075,7525,8847,10847,11645],[3526,4076,7526,8848,10848,11646],[3527,4077,7527,8849,10849,11647],[3528,4078,7528,8845,10845,11648],[3529,4079,7529,8846,10846,11649],[3530,4082,7530,8829,10829,11629],[3531,4083,7531,8825,10825,11625],[3532,4084,7532,8826,10826,11626],[3533,4080,7533,8827,10827,11627],[3534,4081,7534,8828,10828,11628],[3535,4089,7535,8831,10831,11633],[3536,4085,7536,8832,10832,11634],[3537,4086,7537,8833,10833,11630],[3538,4087,7538,8834,10834,11631],[3539,4088,7539,8830,10830,11632],[3540,4091,7540,8838,10838,11637],[3541,4092,7541,8839,10839,11638],[3542,4093,7542,8835,10835,11639],[3543,4094,7543,8836,10836,11635],[3544,4090,7544,8837,10837,11636],[3545,4098,7545,8840,10840,11641],[3546,4099,7546,8841,10841,11642],[3547,4095,7547,8842,10842,11643],[3548,4096,7548,8843,10843,11644],[3549,4097,7549,8844,10844,11640],[3550,4100,7550,8872,10872,11670],[3551,4101,7551,8873,10873,11671],[3552,4102,7552,8874,10874,11672],[3553,4103,7553,8870,10870,11673],[3554,4104,7554,8871,10871,11674],[3555,4107,7555,8854,10854,11654],[3556,4108,7556,8850,10850,11650],[3557,4109,7557,8851,10851,11651],[3558,4105,7558,8852,10852,11652],[3559,4106,7559,8853,10853,11653],[3560,4114,7560,8856,10856,11658],[3561,4110,7561,8857,10857,11659],[3562,4111,7562,8858,10858,11655],[3563,4112,7563,8859,10859,11656],[3564,4113,7564,8855,10855,11657],[3565,4116,7565,8863,10863,11662],[3566,4117,7566,8864,10864,11663],[3567,4118,7567,8860,10860,11664],[3568,4119,7568,8861,10861,11660],[3569,4115,7569,8862,10862,11661],[3570,4123,7570,8865,10865,11666],[3571,4124,7571,8866,10866,11667],[3572,4120,7572,8867,10867,11668],[3573,4121,7573,8868,10868,11669],[3574,4122,7574,8869,10869,11665],[3575,4000,7575,8772,10772,11695],[3576,4001,7576,8773,10773,11696],[3577,4002,7577,8774,10774,11697],[3578,4003,7578,8770,10770,11698],[3579,4004,7579,8771,10771,11699],[3580,4007,7580,8754,10754,11679],[3581,4008,7581,8750,10750,11675],[3582,4009,7582,8751,10751,11676],[3583,4005,7583,8752,10752,11677],[3584,4006,7584,8753,10753,11678],[3585,4014,7585,8756,10756,11683],[3586,4010,7586,8757,10757,11684],[3587,4011,7587,8758,10758,11680],[3588,4012,7588,8759,10759,11681],[3589,4013,7589,8755,10755,11682],[3590,4016,7590,8763,10763,11687],[3591,4017,7591,8764,10764,11688],[3592,4018,7592,8760,10760,11689],[3593,4019,7593,8761,10761,11685],[3594,4015,7594,8762,10762,11686],[3595,4023,7595,8765,10765,11691],[3596,4024,7596,8766,10766,11692],[3597,4020,7597,8767,10767,11693],[3598,4021,7598,8768,10768,11694],[3599,4022,7599,8769,10769,11690],[3600,4025,7600,8797,10797,11720],[3601,4026,7601,8798,10798,11721],[3602,4027,7602,8799,10799,11722],[3603,4028,7603,8795,10795,11723],[3604,4029,7604,8796,10796,11724],[3605,4032,7605,8779,10779,11704],[3606,4033,7606,8775,10775,11700],[3607,4034,7607,8776,10776,11701],[3608,4030,7608,8777,10777,11702],[3609,4031,7609,8778,10778,11703],[3610,4039,7610,8781,10781,11708],[3611,4035,7611,8782,10782,11709],[3612,4036,7612,8783,10783,11705],[3613,4037,7613,8784,10784,11706],[3614,4038,7614,8780,10780,11707],[3615,4041,7615,8788,10788,11712],[3616,4042,7616,8789,10789,11713],[3617,4043,7617,8785,10785,11714],[3618,4044,7618,8786,10786,11710],[3619,4040,7619,8787,10787,11711],[3620,4048,7620,8790,10790,11716],[3621,4049,7621,8791,10791,11717],[3622,4045,7622,8792,10792,11718],[3623,4046,7623,8793,10793,11719],[3624,4047,7624,8794,10794,11715],[3625,4179,7625,8927,10927,11541],[3626,4175,7626,8928,10928,11542],[3627,4176,7627,8929,10929,11543],[3628,4177,7628,8925,10925,11544],[3629,4178,7629,8926,10926,11540],[3630,4181,7630,8934,10934,11547],[3631,4182,7631,8930,10930,11548],[3632,4183,7632,8931,10931,11549],[3633,4184,7633,8932,10932,11545],[3634,4180,7634,8933,10933,11546],[3635,4188,7635,8936,10936,11528],[3636,4189,7636,8937,10937,11529],[3637,4185,7637,8938,10938,11525],[3638,4186,7638,8939,10939,11526],[3639,4187,7639,8935,10935,11527],[3640,4190,7640,8943,10943,11534],[3641,4191,7641,8944,10944,11530],[3642,4192,7642,8940,10940,11531],[3643,4193,7643,8941,10941,11532],[3644,4194,7644,8942,10942,11533],[3645,4197,7645,8945,10945,11535],[3646,4198,7646,8946,10946,11536],[3647,4199,7647,8947,10947,11537],[3648,4195,7648,8948,10948,11538],[3649,4196,7649,8949,10949,11539],[3650,4204,7650,8952,10952,11566],[3651,4200,7651,8953,10953,11567],[3652,4201,7652,8954,10954,11568],[3653,4202,7653,8950,10950,11569],[3654,4203,7654,8951,10951,11565],[3655,4206,7655,8959,10959,11572],[3656,4207,7656,8955,10955,11573],[3657,4208,7657,8956,10956,11574],[3658,4209,7658,8957,10957,11570],[3659,4205,7659,8958,10958,11571],[3660,4213,7660,8961,10961,11553],[3661,4214,7661,8962,10962,11554],[3662,4210,7662,8963,10963,11550],[3663,4211,7663,8964,10964,11551],[3664,4212,7664,8960,10960,11552],[3665,4215,7665,8968,10968,11559],[3666,4216,7666,8969,10969,11555],[3667,4217,7667,8965,10965,11556],[3668,4218,7668,8966,10966,11557],[3669,4219,7669,8967,10967,11558],[3670,4222,7670,8970,10970,11560],[3671,4223,7671,8971,10971,11561],[3672,4224,7672,8972,10972,11562],[3673,4220,7673,8973,10973,11563],[3674,4221,7674,8974,10974,11564],[3675,4229,7675,8977,10977,11591],[3676,4225,7676,8978,10978,11592],[3677,4226,7677,8979,10979,11593],[3678,4227,7678,8975,10975,11594],[3679,4228,7679,8976,10976,11590],[3680,4231,7680,8984,10984,11597],[3681,4232,7681,8980,10980,11598],[3682,4233,7682,8981,10981,11599],[3683,4234,7683,8982,10982,11595],[3684,4230,7684,8983,10983,11596],[3685,4238,7685,8986,10986,11578],[3686,4239,7686,8987,10987,11579],[3687,4235,7687,8988,10988,11575],[3688,4236,7688,8989,10989,11576],[3689,4237,7689,8985,10985,11577],[3690,4240,7690,8993,10993,11584],[3691,4241,7691,8994,10994,11580],[3692,4242,7692,8990,10990,11581],[3693,4243,7693,8991,10991,11582],[3694,4244,7694,8992,10992,11583],[3695,4247,7695,8995,10995,11585],[3696,4248,7696,8996,10996,11586],[3697,4249,7697,8997,10997,11587],[3698,4245,7698,8998,10998,11588],[3699,4246,7699,8999,10999,11589],[3700,4129,7700,8877,10877,11616],[3701,4125,7701,8878,10878,11617],[3702,4126,7702,8879,10879,11618],[3703,4127,7703,8875,10875,11619],[3704,4128,7704,8876,10876,11615],[3705,4131,7705,8884,10884,11622],[3706,4132,7706,8880,10880,11623],[3707,4133,7707,8881,10881,11624],[3708,4134,7708,8882,10882,11620],[3709,4130,7709,8883,10883,11621],[3710,4138,7710,8886,10886,11603],[3711,4139,7711,8887,10887,11604],[3712,4135,7712,8888,10888,11600],[3713,4136,7713,8889,10889,11601],[3714,4137,7714,8885,10885,11602],[3715,4140,7715,8893,10893,11609],[3716,4141,7716,8894,10894,11605],[3717,4142,7717,8890,10890,11606],[3718,4143,7718,8891,10891,11607],[3719,4144,7719,8892,10892,11608],[3720,4147,7720,8895,10895,11610],[3721,4148,7721,8896,10896,11611],[3722,4149,7722,8897,10897,11612],[3723,4145,7723,8898,10898,11613],[3724,4146,7724,8899,10899,11614],[3725,4154,7725,8902,10902,11516],[3726,4150,7726,8903,10903,11517],[3727,4151,7727,8904,10904,11518],[3728,4152,7728,8900,10900,11519],[3729,4153,7729,8901,10901,11515],[3730,4156,7730,8909,10909,11522],[3731,4157,7731,8905,10905,11523],[3732,4158,7732,8906,10906,11524],[3733,4159,7733,8907,10907,11520],[3734,4155,7734,8908,10908,11521],[3735,4163,7735,8911,10911,11503],[3736,4164,7736,8912,10912,11504],[3737,4160,7737,8913,10913,11500],[3738,4161,7738,8914,10914,11501],[3739,4162,7739,8910,10910,11502],[3740,4165,7740,8918,10918,11509],[3741,4166,7741,8919,10919,11505],[3742,4167,7742,8915,10915,11506],[3743,4168,7743,8916,10916,11507],[3744,4169,7744,8917,10917,11508],[3745,4172,7745,8920,10920,11510],[3746,4173,7746,8921,10921,11511],[3747,4174,7747,8922,10922,11512],[3748,4170,7748,8923,10923,11513],[3749,4171,7749,8924,10924,11514],[3750,4328,7750,8644,10644,11959],[3751,4329,7751,8640,10640,11955],[3752,4325,7752,8641,10641,11956],[3753,4326,7753,8642,10642,11957],[3754,4327,7754,8643,10643,11958],[3755,4331,7755,8649,10649,11962],[3756,4332,7756,8645,10645,11963],[3757,4333,7757,8646,10646,11964],[3758,4334,7758,8647,10647,11960],[3759,4330,7759,8648,10648,11961],[3760,4339,7760,8629,10629,11965],[3761,4335,7761,8625,10625,11966],[3762,4336,7762,8626,10626,11967],[3763,4337,7763,8627,10627,11968],[3764,4338,7764,8628,10628,11969],[3765,4342,7765,8634,10634,11973],[3766,4343,7766,8630,10630,11974],[3767,4344,7767,8631,10631,11970],[3768,4340,7768,8632,10632,11971],[3769,4341,7769,8633,10633,11972],[3770,4345,7770,8639,10639,11951],[3771,4346,7771,8635,10635,11952],[3772,4347,7772,8636,10636,11953],[3773,4348,7773,8637,10637,11954],[3774,4349,7774,8638,10638,11950],[3775,4353,7775,8669,10669,11984],[3776,4354,7776,8665,10665,11980],[3777,4350,7777,8666,10666,11981],[3778,4351,7778,8667,10667,11982],[3779,4352,7779,8668,10668,11983],[3780,4356,7780,8674,10674,11987],[3781,4357,7781,8670,10670,11988],[3782,4358,7782,8671,10671,11989],[3783,4359,7783,8672,10672,11985],[3784,4355,7784,8673,10673,11986],[3785,4364,7785,8654,10654,11990],[3786,4360,7786,8650,10650,11991],[3787,4361,7787,8651,10651,11992],[3788,4362,7788,8652,10652,11993],[3789,4363,7789,8653,10653,11994],[3790,4367,7790,8659,10659,11998],[3791,4368,7791,8655,10655,11999],[3792,4369,7792,8656,10656,11995],[3793,4365,7793,8657,10657,11996],[3794,4366,7794,8658,10658,11997],[3795,4370,7795,8664,10664,11976],[3796,4371,7796,8660,10660,11977],[3797,4372,7797,8661,10661,11978],[3798,4373,7798,8662,10662,11979],[3799,4374,7799,8663,10663,11975],[3800,4253,7800,8694,10694,11884],[3801,4254,7801,8690,10690,11880],[3802,4250,7802,8691,10691,11881],[3803,4251,7803,8692,10692,11882],[3804,4252,7804,8693,10693,11883],[3805,4256,7805,8699,10699,11887],[3806,4257,7806,8695,10695,11888],[3807,4258,7807,8696,10696,11889],[3808,4259,7808,8697,10697,11885],[3809,4255,7809,8698,10698,11886],[3810,4264,7810,8679,10679,11890],[3811,4260,7811,8675,10675,11891],[3812,4261,7812,8676,10676,11892],[3813,4262,7813,8677,10677,11893],[3814,4263,7814,8678,10678,11894],[3815,4267,7815,8684,10684,11898],[3816,4268,7816,8680,10680,11899],[3817,4269,7817,8681,10681,11895],[3818,4265,7818,8682,10682,11896],[3819,4266,7819,8683,10683,11897],[3820,4270,7820,8689,10689,11876],[3821,4271,7821,8685,10685,11877],[3822,4272,7822,8686,10686,11878],[3823,4273,7823,8687,10687,11879],[3824,4274,7824,8688,10688,11875],[3825,4278,7825,8719,10719,11909],[3826,4279,7826,8715,10715,11905],[3827,4275,7827,8716,10716,11906],[3828,4276,7828,8717,10717,11907],[3829,4277,7829,8718,10718,11908],[3830,4281,7830,8724,10724,11912],[3831,4282,7831,8720,10720,11913],[3832,4283,7832,8721,10721,11914],[3833,4284,7833,8722,10722,11910],[3834,4280,7834,8723,10723,11911],[3835,4289,7835,8704,10704,11915],[3836,4285,7836,8700,10700,11916],[3837,4286,7837,8701,10701,11917],[3838,4287,7838,8702,10702,11918],[3839,4288,7839,8703,10703,11919],[3840,4292,7840,8709,10709,11923],[3841,4293,7841,8705,10705,11924],[3842,4294,7842,8706,10706,11920],[3843,4290,7843,8707,10707,11921],[3844,4291,7844,8708,10708,11922],[3845,4295,7845,8714,10714,11901],[3846,4296,7846,8710,10710,11902],[3847,4297,7847,8711,10711,11903],[3848,4298,7848,8712,10712,11904],[3849,4299,7849,8713,10713,11900],[3850,4303,7850,8744,10744,11934],[3851,4304,7851,8740,10740,11930],[3852,4300,7852,8741,10741,11931],[3853,4301,7853,8742,10742,11932],[3854,4302,7854,8743,10743,11933],[3855,4306,7855,8749,10749,11937],[3856,4307,7856,8745,10745,11938],[3857,4308,7857,8746,10746,11939],[3858,4309,7858,8747,10747,11935],[3859,4305,7859,8748,10748,11936],[3860,4314,7860,8729,10729,11940],[3861,4310,7861,8725,10725,11941],[3862,4311,7862,8726,10726,11942],[3863,4312,7863,8727,10727,11943],[3864,4313,7864,8728,10728,11944],[3865,4317,7865,8734,10734,11948],[3866,4318,7866,8730,10730,11949],[3867,4319,7867,8731,10731,11945],[3868,4315,7868,8732,10732,11946],[3869,4316,7869,8733,10733,11947],[3870,4320,7870,8739,10739,11926],[3871,4321,7871,8735,10735,11927],[3872,4322,7872,8736,10736,11928],[3873,4323,7873,8737,10737,11929],[3874,4324,7874,8738,10738,11925],[3875,4450,7875,8586,10586,11796],[3876,4451,7876,8587,10587,11797],[3877,4452,7877,8588,10588,11798],[3878,4453,7878,8589,10589,11799],[3879,4454,7879,8585,10585,11795],[3880,4458,7880,8594,10594,11777],[3881,4459,7881,8590,10590,11778],[3882,4455,7882,8591,10591,11779],[3883,4456,7883,8592,10592,11775],[3884,4457,7884,8593,10593,11776],[3885,4461,7885,8597,10597,11783],[3886,4462,7886,8598,10598,11784],[3887,4463,7887,8599,10599,11780],[3888,4464,7888,8595,10595,11781],[3889,4460,7889,8596,10596,11782],[3890,4469,7890,8575,10575,11789],[3891,4465,7891,8576,10576,11785],[3892,4466,7892,8577,10577,11786],[3893,4467,7893,8578,10578,11787],[3894,4468,7894,8579,10579,11788],[3895,4472,7895,8583,10583,11790],[3896,4473,7896,8584,10584,11791],[3897,4474,7897,8580,10580,11792],[3898,4470,7898,8581,10581,11793],[3899,4471,7899,8582,10582,11794],[3900,4475,7900,8611,10611,11821],[3901,4476,7901,8612,10612,11822],[3902,4477,7902,8613,10613,11823],[3903,4478,7903,8614,10614,11824],[3904,4479,7904,8610,10610,11820],[3905,4483,7905,8619,10619,11802],[3906,4484,7906,8615,10615,11803],[3907,4480,7907,8616,10616,11804],[3908,4481,7908,8617,10617,11800],[3909,4482,7909,8618,10618,11801],[3910,4486,7910,8622,10622,11808],[3911,4487,7911,8623,10623,11809],[3912,4488,7912,8624,10624,11805],[3913,4489,7913,8620,10620,11806],[3914,4485,7914,8621,10621,11807],[3915,4494,7915,8600,10600,11814],[3916,4490,7916,8601,10601,11810],[3917,4491,7917,8602,10602,11811],[3918,4492,7918,8603,10603,11812],[3919,4493,7919,8604,10604,11813],[3920,4497,7920,8608,10608,11815],[3921,4498,7921,8609,10609,11816],[3922,4499,7922,8605,10605,11817],[3923,4495,7923,8606,10606,11818],[3924,4496,7924,8607,10607,11819],[3925,4375,7925,8511,10511,11846],[3926,4376,7926,8512,10512,11847],[3927,4377,7927,8513,10513,11848],[3928,4378,7928,8514,10514,11849],[3929,4379,7929,8510,10510,11845],[3930,4383,7930,8519,10519,11827],[3931,4384,7931,8515,10515,11828],[3932,4380,7932,8516,10516,11829],[3933,4381,7933,8517,10517,11825],[3934,4382,7934,8518,10518,11826],[3935,4386,7935,8522,10522,11833],[3936,4387,7936,8523,10523,11834],[3937,4388,7937,8524,10524,11830],[3938,4389,7938,8520,10520,11831],[3939,4385,7939,8521,10521,11832],[3940,4394,7940,8500,10500,11839],[3941,4390,7941,8501,10501,11835],[3942,4391,7942,8502,10502,11836],[3943,4392,7943,8503,10503,11837],[3944,4393,7944,8504,10504,11838],[3945,4397,7945,8508,10508,11840],[3946,4398,7946,8509,10509,11841],[3947,4399,7947,8505,10505,11842],[3948,4395,7948,8506,10506,11843],[3949,4396,7949,8507,10507,11844],[3950,4400,7950,8536,10536,11871],[3951,4401,7951,8537,10537,11872],[3952,4402,7952,8538,10538,11873],[3953,4403,7953,8539,10539,11874],[3954,4404,7954,8535,10535,11870],[3955,4408,7955,8544,10544,11852],[3956,4409,7956,8540,10540,11853],[3957,4405,7957,8541,10541,11854],[3958,4406,7958,8542,10542,11850],[3959,4407,7959,8543,10543,11851],[3960,4411,7960,8547,10547,11858],[3961,4412,7961,8548,10548,11859],[3962,4413,7962,8549,10549,11855],[3963,4414,7963,8545,10545,11856],[3964,4410,7964,8546,10546,11857],[3965,4419,7965,8525,10525,11864],[3966,4415,7966,8526,10526,11860],[3967,4416,7967,8527,10527,11861],[3968,4417,7968,8528,10528,11862],[3969,4418,7969,8529,10529,11863],[3970,4422,7970,8533,10533,11865],[3971,4423,7971,8534,10534,11866],[3972,4424,7972,8530,10530,11867],[3973,4420,7973,8531,10531,11868],[3974,4421,7974,8532,10532,11869],[3975,4425,7975,8561,10561,11771],[3976,4426,7976,8562,10562,11772],[3977,4427,7977,8563,10563,11773],[3978,4428,7978,8564,10564,11774],[3979,4429,7979,8560,10560,11770],[3980,4433,7980,8569,10569,11752],[3981,4434,7981,8565,10565,11753],[3982,4430,7982,8566,10566,11754],[3983,4431,7983,8567,10567,11750],[3984,4432,7984,8568,10568,11751],[3985,4436,7985,8572,10572,11758],[3986,4437,7986,8573,10573,11759],[3987,4438,7987,8574,10574,11755],[3988,4439,7988,8570,10570,11756],[3989,4435,7989,8571,10571,11757],[3990,4444,7990,8550,10550,11764],[3991,4440,7991,8551,10551,11760],[3992,4441,7992,8552,10552,11761],[3993,4442,7993,8553,10553,11762],[3994,4443,7994,8554,10554,11763],[3995,4447,7995,8558,10558,11765],[3996,4448,7996,8559,10559,11766],[3997,4449,7997,8555,10555,11767],[3998,4445,7998,8556,10556,11768],[3999,4446,7999,8557,10557,11769],[4000,5322,7322,9253,10253,11898],[4001,5323,7323,9254,10254,11899],[4002,5324,7324,9250,10250,11895],[4003,5320,7320,9251,10251,11896],[4004,5321,7321,9252,10252,11897],[4005,5304,7304,9258,10258,11878],[4006,5300,7300,9259,10259,11879],[4007,5301,7301,9255,10255,11875],[4008,5302,7302,9256,10256,11876],[4009,5303,7303,9257,10257,11877],[4010,5306,7306,9263,10263,11883],[4011,5307,7307,9264,10264,11884],[4012,5308,7308,9260,10260,11880],[4013,5309,7309,9261,10261,11881],[4014,5305,7305,9262,10262,11882],[4015,5313,7313,9268,10268,11888],[4016,5314,7314,9269,10269,11889],[4017,5310,7310,9265,10265,11885],[4018,5311,7311,9266,10266,11886],[4019,5312,7312,9267,10267,11887],[4020,5315,7315,9273,10273,11893],[4021,5316,7316,9274,10274,11894],[4022,5317,7317,9270,10270,11890],[4023,5318,7318,9271,10271,11891],[4024,5319,7319,9272,10272,11892],[4025,5347,7347,9278,10278,11923],[4026,5348,7348,9279,10279,11924],[4027,5349,7349,9275,10275,11920],[4028,5345,7345,9276,10276,11921],[4029,5346,7346,9277,10277,11922],[4030,5329,7329,9283,10283,11903],[4031,5325,7325,9284,10284,11904],[4032,5326,7326,9280,10280,11900],[4033,5327,7327,9281,10281,11901],[4034,5328,7328,9282,10282,11902],[4035,5331,7331,9288,10288,11908],[4036,5332,7332,9289,10289,11909],[4037,5333,7333,9285,10285,11905],[4038,5334,7334,9286,10286,11906],[4039,5330,7330,9287,10287,11907],[4040,5338,7338,9293,10293,11913],[4041,5339,7339,9294,10294,11914],[4042,5335,7335,9290,10290,11910],[4043,5336,7336,9291,10291,11911],[4044,5337,7337,9292,10292,11912],[4045,5340,7340,9298,10298,11918],[4046,5341,7341,9299,10299,11919],[4047,5342,7342,9295,10295,11915],[4048,5343,7343,9296,10296,11916],[4049,5344,7344,9297,10297,11917],[4050,5372,7372,9303,10303,11948],[4051,5373,7373,9304,10304,11949],[4052,5374,7374,9300,10300,11945],[4053,5370,7370,9301,10301,11946],[4054,5371,7371,9302,10302,11947],[4055,5354,7354,9308,10308,11928],[4056,5350,7350,9309,10309,11929],[4057,5351,7351,9305,10305,11925],[4058,5352,7352,9306,10306,11926],[4059,5353,7353,9307,10307,11927],[4060,5356,7356,9313,10313,11933],[4061,5357,7357,9314,10314,11934],[4062,5358,7358,9310,10310,11930],[4063,5359,7359,9311,10311,11931],[4064,5355,7355,9312,10312,11932],[4065,5363,7363,9318,10318,11938],[4066,5364,7364,9319,10319,11939],[4067,5360,7360,9315,10315,11935],[4068,5361,7361,9316,10316,11936],[4069,5362,7362,9317,10317,11937],[4070,5365,7365,9323,10323,11943],[4071,5366,7366,9324,10324,11944],[4072,5367,7367,9320,10320,11940],[4073,5368,7368,9321,10321,11941],[4074,5369,7369,9322,10322,11942],[4075,5272,7272,9328,10328,11973],[4076,5273,7273,9329,10329,11974],[4077,5274,7274,9325,10325,11970],[4078,5270,7270,9326,10326,11971],[4079,5271,7271,9327,10327,11972],[4080,5254,7254,9333,10333,11953],[4081,5250,7250,9334,10334,11954],[4082,5251,7251,9330,10330,11950],[4083,5252,7252,9331,10331,11951],[4084,5253,7253,9332,10332,11952],[4085,5256,7256,9338,10338,11958],[4086,5257,7257,9339,10339,11959],[4087,5258,7258,9335,10335,11955],[4088,5259,7259,9336,10336,11956],[4089,5255,7255,9337,10337,11957],[4090,5263,7263,9343,10343,11963],[4091,5264,7264,9344,10344,11964],[4092,5260,7260,9340,10340,11960],[4093,5261,7261,9341,10341,11961],[4094,5262,7262,9342,10342,11962],[4095,5265,7265,9348,10348,11968],[4096,5266,7266,9349,10349,11969],[4097,5267,7267,9345,10345,11965],[4098,5268,7268,9346,10346,11966],[4099,5269,7269,9347,10347,11967],[4100,5297,7297,9353,10353,11998],[4101,5298,7298,9354,10354,11999],[4102,5299,7299,9350,10350,11995],[4103,5295,7295,9351,10351,11996],[4104,5296,7296,9352,10352,11997],[4105,5279,7279,9358,10358,11978],[4106,5275,7275,9359,10359,11979],[4107,5276,7276,9355,10355,11975],[4108,5277,7277,9356,10356,11976],[4109,5278,7278,9357,10357,11977],[4110,5281,7281,9363,10363,11983],[4111,5282,7282,9364,10364,11984],[4112,5283,7283,9360,10360,11980],[4113,5284,7284,9361,10361,11981],[4114,5280,7280,9362,10362,11982],[4115,5288,7288,9368,10368,11988],[4116,5289,7289,9369,10369,11989],[4117,5285,7285,9365,10365,11985],[4118,5286,7286,9366,10366,11986],[4119,5287,7287,9367,10367,11987],[4120,5290,7290,9373,10373,11993],[4121,5291,7291,9374,10374,11994],[4122,5292,7292,9370,10370,11990],[4123,5293,7293,9371,10371,11991],[4124,5294,7294,9372,10372,11992],[4125,5489,7489,9381,10381,11751],[4126,5485,7485,9382,10382,11752],[4127,5486,7486,9383,10383,11753],[4128,5487,7487,9384,10384,11754],[4129,5488,7488,9380,10380,11750],[4130,5493,7493,9386,10386,11756],[4131,5494,7494,9387,10387,11757],[4132,5490,7490,9388,10388,11758],[4133,5491,7491,9389,10389,11759],[4134,5492,7492,9385,10385,11755],[4135,5497,7497,9391,10391,11761],[4136,5498,7498,9392,10392,11762],[4137,5499,7499,9393,10393,11763],[4138,5495,7495,9394,10394,11764],[4139,5496,7496,9390,10390,11760],[4140,5476,7476,9396,10396,11766],[4141,5477,7477,9397,10397,11767],[4142,5478,7478,9398,10398,11768],[4143,5479,7479,9399,10399,11769],[4144,5475,7475,9395,10395,11765],[4145,5480,7480,9376,10376,11771],[4146,5481,7481,9377,10377,11772],[4147,5482,7482,9378,10378,11773],[4148,5483,7483,9379,10379,11774],[4149,5484,7484,9375,10375,11770],[4150,5389,7389,9406,10406,11776],[4151,5385,7385,9407,10407,11777],[4152,5386,7386,9408,10408,11778],[4153,5387,7387,9409,10409,11779],[4154,5388,7388,9405,10405,11775],[4155,5393,7393,9411,10411,11781],[4156,5394,7394,9412,10412,11782],[4157,5390,7390,9413,10413,11783],[4158,5391,7391,9414,10414,11784],[4159,5392,7392,9410,10410,11780],[4160,5397,7397,9416,10416,11786],[4161,5398,7398,9417,10417,11787],[4162,5399,7399,9418,10418,11788],[4163,5395,7395,9419,10419,11789],[4164,5396,7396,9415,10415,11785],[4165,5376,7376,9421,10421,11791],[4166,5377,7377,9422,10422,11792],[4167,5378,7378,9423,10423,11793],[4168,5379,7379,9424,10424,11794],[4169,5375,7375,9420,10420,11790],[4170,5380,7380,9401,10401,11796],[4171,5381,7381,9402,10402,11797],[4172,5382,7382,9403,10403,11798],[4173,5383,7383,9404,10404,11799],[4174,5384,7384,9400,10400,11795],[4175,5414,7414,9431,10431,11801],[4176,5410,7410,9432,10432,11802],[4177,5411,7411,9433,10433,11803],[4178,5412,7412,9434,10434,11804],[4179,5413,7413,9430,10430,11800],[4180,5418,7418,9436,10436,11806],[4181,5419,7419,9437,10437,11807],[4182,5415,7415,9438,10438,11808],[4183,5416,7416,9439,10439,11809],[4184,5417,7417,9435,10435,11805],[4185,5422,7422,9441,10441,11811],[4186,5423,7423,9442,10442,11812],[4187,5424,7424,9443,10443,11813],[4188,5420,7420,9444,10444,11814],[4189,5421,7421,9440,10440,11810],[4190,5401,7401,9446,10446,11816],[4191,5402,7402,9447,10447,11817],[4192,5403,7403,9448,10448,11818],[4193,5404,7404,9449,10449,11819],[4194,5400,7400,9445,10445,11815],[4195,5405,7405,9426,10426,11821],[4196,5406,7406,9427,10427,11822],[4197,5407,7407,9428,10428,11823],[4198,5408,7408,9429,10429,11824],[4199,5409,7409,9425,10425,11820],[4200,5439,7439,9456,10456,11826],[4201,5435,7435,9457,10457,11827],[4202,5436,7436,9458,10458,11828],[4203,5437,7437,9459,10459,11829],[4204,5438,7438,9455,10455,11825],[4205,5443,7443,9461,10461,11831],[4206,5444,7444,9462,10462,11832],[4207,5440,7440,9463,10463,11833],[4208,5441,7441,9464,10464,11834],[4209,5442,7442,9460,10460,11830],[4210,5447,7447,9466,10466,11836],[4211,5448,7448,9467,10467,11837],[4212,5449,7449,9468,10468,11838],[4213,5445,7445,9469,10469,11839],[4214,5446,7446,9465,10465,11835],[4215,5426,7426,9471,10471,11841],[4216,5427,7427,9472,10472,11842],[4217,5428,7428,9473,10473,11843],[4218,5429,7429,9474,10474,11844],[4219,5425,7425,9470,10470,11840],[4220,5430,7430,9451,10451,11846],[4221,5431,7431,9452,10452,11847],[4222,5432,7432,9453,10453,11848],[4223,5433,7433,9454,10454,11849],[4224,5434,7434,9450,10450,11845],[4225,5464,7464,9481,10481,11851],[4226,5460,7460,9482,10482,11852],[4227,5461,7461,9483,10483,11853],[4228,5462,7462,9484,10484,11854],[4229,5463,7463,9480,10480,11850],[4230,5468,7468,9486,10486,11856],[4231,5469,7469,9487,10487,11857],[4232,5465,7465,9488,10488,11858],[4233,5466,7466,9489,10489,11859],[4234,5467,7467,9485,10485,11855],[4235,5472,7472,9491,10491,11861],[4236,5473,7473,9492,10492,11862],[4237,5474,7474,9493,10493,11863],[4238,5470,7470,9494,10494,11864],[4239,5471,7471,9490,10490,11860],[4240,5451,7451,9496,10496,11866],[4241,5452,7452,9497,10497,11867],[4242,5453,7453,9498,10498,11868],[4243,5454,7454,9499,10499,11869],[4244,5450,7450,9495,10495,11865],[4245,5455,7455,9476,10476,11871],[4246,5456,7456,9477,10477,11872],[4247,5457,7457,9478,10478,11873],[4248,5458,7458,9479,10479,11874],[4249,5459,7459,9475,10475,11870],[4250,5053,7053,9168,10168,11664],[4251,5054,7054,9169,10169,11660],[4252,5050,7050,9165,10165,11661],[4253,5051,7051,9166,10166,11662],[4254,5052,7052,9167,10167,11663],[4255,5055,7055,9174,10174,11665],[4256,5056,7056,9170,10170,11666],[4257,5057,7057,9171,10171,11667],[4258,5058,7058,9172,10172,11668],[4259,5059,7059,9173,10173,11669],[4260,5062,7062,9150,10150,11671],[4261,5063,7063,9151,10151,11672],[4262,5064,7064,9152,10152,11673],[4263,5060,7060,9153,10153,11674],[4264,5061,7061,9154,10154,11670],[4265,5069,7069,9156,10156,11652],[4266,5065,7065,9157,10157,11653],[4267,5066,7066,9158,10158,11654],[4268,5067,7067,9159,10159,11650],[4269,5068,7068,9155,10155,11651],[4270,5071,7071,9162,10162,11658],[4271,5072,7072,9163,10163,11659],[4272,5073,7073,9164,10164,11655],[4273,5074,7074,9160,10160,11656],[4274,5070,7070,9161,10161,11657],[4275,5078,7078,9193,10193,11689],[4276,5079,7079,9194,10194,11685],[4277,5075,7075,9190,10190,11686],[4278,5076,7076,9191,10191,11687],[4279,5077,7077,9192,10192,11688],[4280,5080,7080,9199,10199,11690],[4281,5081,7081,9195,10195,11691],[4282,5082,7082,9196,10196,11692],[4283,5083,7083,9197,10197,11693],[4284,5084,7084,9198,10198,11694],[4285,5087,7087,9175,10175,11696],[4286,5088,7088,9176,10176,11697],[4287,5089,7089,9177,10177,11698],[4288,5085,7085,9178,10178,11699],[4289,5086,7086,9179,10179,11695],[4290,5094,7094,9181,10181,11677],[4291,5090,7090,9182,10182,11678],[4292,5091,7091,9183,10183,11679],[4293,5092,7092,9184,10184,11675],[4294,5093,7093,9180,10180,11676],[4295,5096,7096,9187,10187,11683],[4296,5097,7097,9188,10188,11684],[4297,5098,7098,9189,10189,11680],[4298,5099,7099,9185,10185,11681],[4299,5095,7095,9186,10186,11682],[4300,5103,7103,9218,10218,11714],[4301,5104,7104,9219,10219,11710],[4302,5100,7100,9215,10215,11711],[4303,5101,7101,9216,10216,11712],[4304,5102,7102,9217,10217,11713],[4305,5105,7105,9224,10224,11715],[4306,5106,7106,9220,10220,11716],[4307,5107,7107,9221,10221,11717],[4308,5108,7108,9222,10222,11718],[4309,5109,7109,9223,10223,11719],[4310,5112,7112,9200,10200,11721],[4311,5113,7113,9201,10201,11722],[4312,5114,7114,9202,10202,11723],[4313,5110,7110,9203,10203,11724],[4314,5111,7111,9204,10204,11720],[4315,5119,7119,9206,10206,11702],[4316,5115,7115,9207,10207,11703],[4317,5116,7116,9208,10208,11704],[4318,5117,7117,9209,10209,11700],[4319,5118,7118,9205,10205,11701],[4320,5121,7121,9212,10212,11708],[4321,5122,7122,9213,10213,11709],[4322,5123,7123,9214,10214,11705],[4323,5124,7124,9210,10210,11706],[4324,5120,7120,9211,10211,11707],[4325,5003,7003,9243,10243,11739],[4326,5004,7004,9244,10244,11735],[4327,5000,7000,9240,10240,11736],[4328,5001,7001,9241,10241,11737],[4329,5002,7002,9242,10242,11738],[4330,5005,7005,9249,10249,11740],[4331,5006,7006,9245,10245,11741],[4332,5007,7007,9246,10246,11742],[4333,5008,7008,9247,10247,11743],[4334,5009,7009,9248,10248,11744],[4335,5012,7012,9225,10225,11746],[4336,5013,7013,9226,10226,11747],[4337,5014,7014,9227,10227,11748],[4338,5010,7010,9228,10228,11749],[4339,5011,7011,9229,10229,11745],[4340,5019,7019,9231,10231,11727],[4341,5015,7015,9232,10232,11728],[4342,5016,7016,9233,10233,11729],[4343,5017,7017,9234,10234,11725],[4344,5018,7018,9230,10230,11726],[4345,5021,7021,9237,10237,11733],[4346,5022,7022,9238,10238,11734],[4347,5023,7023,9239,10239,11730],[4348,5024,7024,9235,10235,11731],[4349,5020,7020,9236,10236,11732],[4350,5028,7028,9143,10143,11639],[4351,5029,7029,9144,10144,11635],[4352,5025,7025,9140,10140,11636],[4353,5026,7026,9141,10141,11637],[4354,5027,7027,9142,10142,11638],[4355,5030,7030,9149,10149,11640],[4356,5031,7031,9145,10145,11641],[4357,5032,7032,9146,10146,11642],[4358,5033,7033,9147,10147,11643],[4359,5034,7034,9148,10148,11644],[4360,5037,7037,9125,10125,11646],[4361,5038,7038,9126,10126,11647],[4362,5039,7039,9127,10127,11648],[4363,5035,7035,9128,10128,11649],[4364,5036,7036,9129,10129,11645],[4365,5044,7044,9131,10131,11627],[4366,5040,7040,9132,10132,11628],[4367,5041,7041,9133,10133,11629],[4368,5042,7042,9134,10134,11625],[4369,5043,7043,9130,10130,11626],[4370,5046,7046,9137,10137,11633],[4371,5047,7047,9138,10138,11634],[4372,5048,7048,9139,10139,11630],[4373,5049,7049,9135,10135,11631],[4374,5045,7045,9136,10136,11632],[4375,5138,7138,9112,10112,11543],[4376,5139,7139,9113,10113,11544],[4377,5135,7135,9114,10114,11540],[4378,5136,7136,9110,10110,11541],[4379,5137,7137,9111,10111,11542],[4380,5143,7143,9116,10116,11549],[4381,5144,7144,9117,10117,11545],[4382,5140,7140,9118,10118,11546],[4383,5141,7141,9119,10119,11547],[4384,5142,7142,9115,10115,11548],[4385,5148,7148,9120,10120,11525],[4386,5149,7149,9121,10121,11526],[4387,5145,7145,9122,10122,11527],[4388,5146,7146,9123,10123,11528],[4389,5147,7147,9124,10124,11529],[4390,5128,7128,9104,10104,11531],[4391,5129,7129,9100,10100,11532],[4392,5125,7125,9101,10101,11533],[4393,5126,7126,9102,10102,11534],[4394,5127,7127,9103,10103,11530],[4395,5133,7133,9108,10108,11537],[4396,5134,7134,9109,10109,11538],[4397,5130,7130,9105,10105,11539],[4398,5131,7131,9106,10106,11535],[4399,5132,7132,9107,10107,11536],[4400,5163,7163,9012,10012,11568],[4401,5164,7164,9013,10013,11569],[4402,5160,7160,9014,10014,11565],[4403,5161,7161,9010,10010,11566],[4404,5162,7162,9011,10011,11567],[4405,5168,7168,9016,10016,11574],[4406,5169,7169,9017,10017,11570],[4407,5165,7165,9018,10018,11571],[4408,5166,7166,9019,10019,11572],[4409,5167,7167,9015,10015,11573],[4410,5173,7173,9020,10020,11550],[4411,5174,7174,9021,10021,11551],[4412,5170,7170,9022,10022,11552],[4413,5171,7171,9023,10023,11553],[4414,5172,7172,9024,10024,11554],[4415,5153,7153,9004,10004,11556],[4416,5154,7154,9000,10000,11557],[4417,5150,7150,9001,10001,11558],[4418,5151,7151,9002,10002,11559],[4419,5152,7152,9003,10003,11555],[4420,5158,7158,9008,10008,11562],[4421,5159,7159,9009,10009,11563],[4422,5155,7155,9005,10005,11564],[4423,5156,7156,9006,10006,11560],[4424,5157,7157,9007,10007,11561],[4425,5188,7188,9037,10037,11593],[4426,5189,7189,9038,10038,11594],[4427,5185,7185,9039,10039,11590],[4428,5186,7186,9035,10035,11591],[4429,5187,7187,9036,10036,11592],[4430,5193,7193,9041,10041,11599],[4431,5194,7194,9042,10042,11595],[4432,5190,7190,9043,10043,11596],[4433,5191,7191,9044,10044,11597],[4434,5192,7192,9040,10040,11598],[4435,5198,7198,9045,10045,11575],[4436,5199,7199,9046,10046,11576],[4437,5195,7195,9047,10047,11577],[4438,5196,7196,9048,10048,11578],[4439,5197,7197,9049,10049,11579],[4440,5178,7178,9029,10029,11581],[4441,5179,7179,9025,10025,11582],[4442,5175,7175,9026,10026,11583],[4443,5176,7176,9027,10027,11584],[4444,5177,7177,9028,10028,11580],[4445,5183,7183,9033,10033,11587],[4446,5184,7184,9034,10034,11588],[4447,5180,7180,9030,10030,11589],[4448,5181,7181,9031,10031,11585],[4449,5182,7182,9032,10032,11586],[4450,5213,7213,9062,10062,11618],[4451,5214,7214,9063,10063,11619],[4452,5210,7210,9064,10064,11615],[4453,5211,7211,9060,10060,11616],[4454,5212,7212,9061,10061,11617],[4455,5218,7218,9066,10066,11624],[4456,5219,7219,9067,10067,11620],[4457,5215,7215,9068,10068,11621],[4458,5216,7216,9069,10069,11622],[4459,5217,7217,9065,10065,11623],[4460,5223,7223,9070,10070,11600],[4461,5224,7224,9071,10071,11601],[4462,5220,7220,9072,10072,11602],[4463,5221,7221,9073,10073,11603],[4464,5222,7222,9074,10074,11604],[4465,5203,7203,9054,10054,11606],[4466,5204,7204,9050,10050,11607],[4467,5200,7200,9051,10051,11608],[4468,5201,7201,9052,10052,11609],[4469,5202,7202,9053,10053,11605],[4470,5208,7208,9058,10058,11612],[4471,5209,7209,9059,10059,11613],[4472,5205,7205,9055,10055,11614],[4473,5206,7206,9056,10056,11610],[4474,5207,7207,9057,10057,11611],[4475,5238,7238,9087,10087,11518],[4476,5239,7239,9088,10088,11519],[4477,5235,7235,9089,10089,11515],[4478,5236,7236,9085,10085,11516],[4479,5237,7237,9086,10086,11517],[4480,5243,7243,9091,10091,11524],[4481,5244,7244,9092,10092,11520],[4482,5240,7240,9093,10093,11521],[4483,5241,7241,9094,10094,11522],[4484,5242,7242,9090,10090,11523],[4485,5248,7248,9095,10095,11500],[4486,5249,7249,9096,10096,11501],[4487,5245,7245,9097,10097,11502],[4488,5246,7246,9098,10098,11503],[4489,5247,7247,9099,10099,11504],[4490,5228,7228,9079,10079,11506],[4491,5229,7229,9075,10075,11507],[4492,5225,7225,9076,10076,11508],[4493,5226,7226,9077,10077,11509],[4494,5227,7227,9078,10078,11505],[4495,5233,7233,9083,10083,11512],[4496,5234,7234,9084,10084,11513],[4497,5230,7230,9080,10080,11514],[4498,5231,7231,9081,10081,11510],[4499,5232,7232,9082,10082,11511],[4500,5797,7797,9704,10704,11329],[4501,5798,7798,9700,10700,11325],[4502,5799,7799,9701,10701,11326],[4503,5795,7795,9702,10702,11327],[4504,5796,7796,9703,10703,11328],[4505,5778,7778,9707,10707,11332],[4506,5779,7779,9708,10708,11333],[4507,5775,7775,9709,10709,11334],[4508,5776,7776,9705,10705,11330],[4509,5777,7777,9706,10706,11331],[4510,5784,7784,9710,10710,11335],[4511,5780,7780,9711,10711,11336],[4512,5781,7781,9712,10712,11337],[4513,5782,7782,9713,10713,11338],[4514,5783,7783,9714,10714,11339],[4515,5785,7785,9718,10718,11343],[4516,5786,7786,9719,10719,11344],[4517,5787,7787,9715,10715,11340],[4518,5788,7788,9716,10716,11341],[4519,5789,7789,9717,10717,11342],[4520,5791,7791,9721,10721,11346],[4521,5792,7792,9722,10722,11347],[4522,5793,7793,9723,10723,11348],[4523,5794,7794,9724,10724,11349],[4524,5790,7790,9720,10720,11345],[4525,5822,7822,9729,10729,11354],[4526,5823,7823,9725,10725,11350],[4527,5824,7824,9726,10726,11351],[4528,5820,7820,9727,10727,11352],[4529,5821,7821,9728,10728,11353],[4530,5803,7803,9732,10732,11357],[4531,5804,7804,9733,10733,11358],[4532,5800,7800,9734,10734,11359],[4533,5801,7801,9730,10730,11355],[4534,5802,7802,9731,10731,11356],[4535,5809,7809,9735,10735,11360],[4536,5805,7805,9736,10736,11361],[4537,5806,7806,9737,10737,11362],[4538,5807,7807,9738,10738,11363],[4539,5808,7808,9739,10739,11364],[4540,5810,7810,9743,10743,11368],[4541,5811,7811,9744,10744,11369],[4542,5812,7812,9740,10740,11365],[4543,5813,7813,9741,10741,11366],[4544,5814,7814,9742,10742,11367],[4545,5816,7816,9746,10746,11371],[4546,5817,7817,9747,10747,11372],[4547,5818,7818,9748,10748,11373],[4548,5819,7819,9749,10749,11374],[4549,5815,7815,9745,10745,11370],[4550,5847,7847,9629,10629,11254],[4551,5848,7848,9625,10625,11250],[4552,5849,7849,9626,10626,11251],[4553,5845,7845,9627,10627,11252],[4554,5846,7846,9628,10628,11253],[4555,5828,7828,9632,10632,11257],[4556,5829,7829,9633,10633,11258],[4557,5825,7825,9634,10634,11259],[4558,5826,7826,9630,10630,11255],[4559,5827,7827,9631,10631,11256],[4560,5834,7834,9635,10635,11260],[4561,5830,7830,9636,10636,11261],[4562,5831,7831,9637,10637,11262],[4563,5832,7832,9638,10638,11263],[4564,5833,7833,9639,10639,11264],[4565,5835,7835,9643,10643,11268],[4566,5836,7836,9644,10644,11269],[4567,5837,7837,9640,10640,11265],[4568,5838,7838,9641,10641,11266],[4569,5839,7839,9642,10642,11267],[4570,5841,7841,9646,10646,11271],[4571,5842,7842,9647,10647,11272],[4572,5843,7843,9648,10648,11273],[4573,5844,7844,9649,10649,11274],[4574,5840,7840,9645,10645,11270],[4575,5872,7872,9654,10654,11279],[4576,5873,7873,9650,10650,11275],[4577,5874,7874,9651,10651,11276],[4578,5870,7870,9652,10652,11277],[4579,5871,7871,9653,10653,11278],[4580,5853,7853,9657,10657,11282],[4581,5854,7854,9658,10658,11283],[4582,5850,7850,9659,10659,11284],[4583,5851,7851,9655,10655,11280],[4584,5852,7852,9656,10656,11281],[4585,5859,7859,9660,10660,11285],[4586,5855,7855,9661,10661,11286],[4587,5856,7856,9662,10662,11287],[4588,5857,7857,9663,10663,11288],[4589,5858,7858,9664,10664,11289],[4590,5860,7860,9668,10668,11293],[4591,5861,7861,9669,10669,11294],[4592,5862,7862,9665,10665,11290],[4593,5863,7863,9666,10666,11291],[4594,5864,7864,9667,10667,11292],[4595,5866,7866,9671,10671,11296],[4596,5867,7867,9672,10672,11297],[4597,5868,7868,9673,10673,11298],[4598,5869,7869,9674,10674,11299],[4599,5865,7865,9670,10670,11295],[4600,5772,7772,9679,10679,11304],[4601,5773,7773,9675,10675,11300],[4602,5774,7774,9676,10676,11301],[4603,5770,7770,9677,10677,11302],[4604,5771,7771,9678,10678,11303],[4605,5753,7753,9682,10682,11307],[4606,5754,7754,9683,10683,11308],[4607,5750,7750,9684,10684,11309],[4608,5751,7751,9680,10680,11305],[4609,5752,7752,9681,10681,11306],[4610,5759,7759,9685,10685,11310],[4611,5755,7755,9686,10686,11311],[4612,5756,7756,9687,10687,11312],[4613,5757,7757,9688,10688,11313],[4614,5758,7758,9689,10689,11314],[4615,5760,7760,9693,10693,11318],[4616,5761,7761,9694,10694,11319],[4617,5762,7762,9690,10690,11315],[4618,5763,7763,9691,10691,11316],[4619,5764,7764,9692,10692,11317],[4620,5766,7766,9696,10696,11321],[4621,5767,7767,9697,10697,11322],[4622,5768,7768,9698,10698,11323],[4623,5769,7769,9699,10699,11324],[4624,5765,7765,9695,10695,11320],[4625,5962,7962,9586,10586,11392],[4626,5963,7963,9587,10587,11393],[4627,5964,7964,9588,10588,11394],[4628,5960,7960,9589,10589,11390],[4629,5961,7961,9585,10585,11391],[4630,5965,7965,9594,10594,11397],[4631,5966,7966,9590,10590,11398],[4632,5967,7967,9591,10591,11399],[4633,5968,7968,9592,10592,11395],[4634,5969,7969,9593,10593,11396],[4635,5973,7973,9597,10597,11377],[4636,5974,7974,9598,10598,11378],[4637,5970,7970,9599,10599,11379],[4638,5971,7971,9595,10595,11375],[4639,5972,7972,9596,10596,11376],[4640,5951,7951,9575,10575,11382],[4641,5952,7952,9576,10576,11383],[4642,5953,7953,9577,10577,11384],[4643,5954,7954,9578,10578,11380],[4644,5950,7950,9579,10579,11381],[4645,5959,7959,9583,10583,11387],[4646,5955,7955,9584,10584,11388],[4647,5956,7956,9580,10580,11389],[4648,5957,7957,9581,10581,11385],[4649,5958,7958,9582,10582,11386],[4650,5987,7987,9611,10611,11417],[4651,5988,7988,9612,10612,11418],[4652,5989,7989,9613,10613,11419],[4653,5985,7985,9614,10614,11415],[4654,5986,7986,9610,10610,11416],[4655,5990,7990,9619,10619,11422],[4656,5991,7991,9615,10615,11423],[4657,5992,7992,9616,10616,11424],[4658,5993,7993,9617,10617,11420],[4659,5994,7994,9618,10618,11421],[4660,5998,7998,9622,10622,11402],[4661,5999,7999,9623,10623,11403],[4662,5995,7995,9624,10624,11404],[4663,5996,7996,9620,10620,11400],[4664,5997,7997,9621,10621,11401],[4665,5976,7976,9600,10600,11407],[4666,5977,7977,9601,10601,11408],[4667,5978,7978,9602,10602,11409],[4668,5979,7979,9603,10603,11405],[4669,5975,7975,9604,10604,11406],[4670,5984,7984,9608,10608,11412],[4671,5980,7980,9609,10609,11413],[4672,5981,7981,9605,10605,11414],[4673,5982,7982,9606,10606,11410],[4674,5983,7983,9607,10607,11411],[4675,5887,7887,9511,10511,11442],[4676,5888,7888,9512,10512,11443],[4677,5889,7889,9513,10513,11444],[4678,5885,7885,9514,10514,11440],[4679,5886,7886,9510,10510,11441],[4680,5890,7890,9519,10519,11447],[4681,5891,7891,9515,10515,11448],[4682,5892,7892,9516,10516,11449],[4683,5893,7893,9517,10517,11445],[4684,5894,7894,9518,10518,11446],[4685,5898,7898,9522,10522,11427],[4686,5899,7899,9523,10523,11428],[4687,5895,7895,9524,10524,11429],[4688,5896,7896,9520,10520,11425],[4689,5897,7897,9521,10521,11426],[4690,5876,7876,9500,10500,11432],[4691,5877,7877,9501,10501,11433],[4692,5878,7878,9502,10502,11434],[4693,5879,7879,9503,10503,11430],[4694,5875,7875,9504,10504,11431],[4695,5884,7884,9508,10508,11437],[4696,5880,7880,9509,10509,11438],[4697,5881,7881,9505,10505,11439],[4698,5882,7882,9506,10506,11435],[4699,5883,7883,9507,10507,11436],[4700,5912,7912,9536,10536,11467],[4701,5913,7913,9537,10537,11468],[4702,5914,7914,9538,10538,11469],[4703,5910,7910,9539,10539,11465],[4704,5911,7911,9535,10535,11466],[4705,5915,7915,9544,10544,11472],[4706,5916,7916,9540,10540,11473],[4707,5917,7917,9541,10541,11474],[4708,5918,7918,9542,10542,11470],[4709,5919,7919,9543,10543,11471],[4710,5923,7923,9547,10547,11452],[4711,5924,7924,9548,10548,11453],[4712,5920,7920,9549,10549,11454],[4713,5921,7921,9545,10545,11450],[4714,5922,7922,9546,10546,11451],[4715,5901,7901,9525,10525,11457],[4716,5902,7902,9526,10526,11458],[4717,5903,7903,9527,10527,11459],[4718,5904,7904,9528,10528,11455],[4719,5900,7900,9529,10529,11456],[4720,5909,7909,9533,10533,11462],[4721,5905,7905,9534,10534,11463],[4722,5906,7906,9530,10530,11464],[4723,5907,7907,9531,10531,11460],[4724,5908,7908,9532,10532,11461],[4725,5937,7937,9561,10561,11492],[4726,5938,7938,9562,10562,11493],[4727,5939,7939,9563,10563,11494],[4728,5935,7935,9564,10564,11490],[4729,5936,7936,9560,10560,11491],[4730,5940,7940,9569,10569,11497],[4731,5941,7941,9565,10565,11498],[4732,5942,7942,9566,10566,11499],[4733,5943,7943,9567,10567,11495],[4734,5944,7944,9568,10568,11496],[4735,5948,7948,9572,10572,11477],[4736,5949,7949,9573,10573,11478],[4737,5945,7945,9574,10574,11479],[4738,5946,7946,9570,10570,11475],[4739,5947,7947,9571,10571,11476],[4740,5926,7926,9550,10550,11482],[4741,5927,7927,9551,10551,11483],[4742,5928,7928,9552,10552,11484],[4743,5929,7929,9553,10553,11480],[4744,5925,7925,9554,10554,11481],[4745,5934,7934,9558,10558,11487],[4746,5930,7930,9559,10559,11488],[4747,5931,7931,9555,10555,11489],[4748,5932,7932,9556,10556,11485],[4749,5933,7933,9557,10557,11486],[4750,5576,7576,9840,10840,11055],[4751,5577,7577,9841,10841,11056],[4752,5578,7578,9842,10842,11057],[4753,5579,7579,9843,10843,11058],[4754,5575,7575,9844,10844,11059],[4755,5584,7584,9848,10848,11062],[4756,5580,7580,9849,10849,11063],[4757,5581,7581,9845,10845,11064],[4758,5582,7582,9846,10846,11060],[4759,5583,7583,9847,10847,11061],[4760,5587,7587,9826,10826,11069],[4761,5588,7588,9827,10827,11065],[4762,5589,7589,9828,10828,11066],[4763,5585,7585,9829,10829,11067],[4764,5586,7586,9825,10825,11068],[4765,5590,7590,9834,10834,11071],[4766,5591,7591,9830,10830,11072],[4767,5592,7592,9831,10831,11073],[4768,5593,7593,9832,10832,11074],[4769,5594,7594,9833,10833,11070],[4770,5598,7598,9837,10837,11053],[4771,5599,7599,9838,10838,11054],[4772,5595,7595,9839,10839,11050],[4773,5596,7596,9835,10835,11051],[4774,5597,7597,9836,10836,11052],[4775,5601,7601,9865,10865,11080],[4776,5602,7602,9866,10866,11081],[4777,5603,7603,9867,10867,11082],[4778,5604,7604,9868,10868,11083],[4779,5600,7600,9869,10869,11084],[4780,5609,7609,9873,10873,11087],[4781,5605,7605,9874,10874,11088],[4782,5606,7606,9870,10870,11089],[4783,5607,7607,9871,10871,11085],[4784,5608,7608,9872,10872,11086],[4785,5612,7612,9851,10851,11094],[4786,5613,7613,9852,10852,11090],[4787,5614,7614,9853,10853,11091],[4788,5610,7610,9854,10854,11092],[4789,5611,7611,9850,10850,11093],[4790,5615,7615,9859,10859,11096],[4791,5616,7616,9855,10855,11097],[4792,5617,7617,9856,10856,11098],[4793,5618,7618,9857,10857,11099],[4794,5619,7619,9858,10858,11095],[4795,5623,7623,9862,10862,11078],[4796,5624,7624,9863,10863,11079],[4797,5620,7620,9864,10864,11075],[4798,5621,7621,9860,10860,11076],[4799,5622,7622,9861,10861,11077],[4800,5501,7501,9765,10765,11105],[4801,5502,7502,9766,10766,11106],[4802,5503,7503,9767,10767,11107],[4803,5504,7504,9768,10768,11108],[4804,5500,7500,9769,10769,11109],[4805,5509,7509,9773,10773,11112],[4806,5505,7505,9774,10774,11113],[4807,5506,7506,9770,10770,11114],[4808,5507,7507,9771,10771,11110],[4809,5508,7508,9772,10772,11111],[4810,5512,7512,9751,10751,11119],[4811,5513,7513,9752,10752,11115],[4812,5514,7514,9753,10753,11116],[4813,5510,7510,9754,10754,11117],[4814,5511,7511,9750,10750,11118],[4815,5515,7515,9759,10759,11121],[4816,5516,7516,9755,10755,11122],[4817,5517,7517,9756,10756,11123],[4818,5518,7518,9757,10757,11124],[4819,5519,7519,9758,10758,11120],[4820,5523,7523,9762,10762,11103],[4821,5524,7524,9763,10763,11104],[4822,5520,7520,9764,10764,11100],[4823,5521,7521,9760,10760,11101],[4824,5522,7522,9761,10761,11102],[4825,5526,7526,9790,10790,11005],[4826,5527,7527,9791,10791,11006],[4827,5528,7528,9792,10792,11007],[4828,5529,7529,9793,10793,11008],[4829,5525,7525,9794,10794,11009],[4830,5534,7534,9798,10798,11012],[4831,5530,7530,9799,10799,11013],[4832,5531,7531,9795,10795,11014],[4833,5532,7532,9796,10796,11010],[4834,5533,7533,9797,10797,11011],[4835,5537,7537,9776,10776,11019],[4836,5538,7538,9777,10777,11015],[4837,5539,7539,9778,10778,11016],[4838,5535,7535,9779,10779,11017],[4839,5536,7536,9775,10775,11018],[4840,5540,7540,9784,10784,11021],[4841,5541,7541,9780,10780,11022],[4842,5542,7542,9781,10781,11023],[4843,5543,7543,9782,10782,11024],[4844,5544,7544,9783,10783,11020],[4845,5548,7548,9787,10787,11003],[4846,5549,7549,9788,10788,11004],[4847,5545,7545,9789,10789,11000],[4848,5546,7546,9785,10785,11001],[4849,5547,7547,9786,10786,11002],[4850,5551,7551,9815,10815,11030],[4851,5552,7552,9816,10816,11031],[4852,5553,7553,9817,10817,11032],[4853,5554,7554,9818,10818,11033],[4854,5550,7550,9819,10819,11034],[4855,5559,7559,9823,10823,11037],[4856,5555,7555,9824,10824,11038],[4857,5556,7556,9820,10820,11039],[4858,5557,7557,9821,10821,11035],[4859,5558,7558,9822,10822,11036],[4860,5562,7562,9801,10801,11044],[4861,5563,7563,9802,10802,11040],[4862,5564,7564,9803,10803,11041],[4863,5560,7560,9804,10804,11042],[4864,5561,7561,9800,10800,11043],[4865,5565,7565,9809,10809,11046],[4866,5566,7566,9805,10805,11047],[4867,5567,7567,9806,10806,11048],[4868,5568,7568,9807,10807,11049],[4869,5569,7569,9808,10808,11045],[4870,5573,7573,9812,10812,11028],[4871,5574,7574,9813,10813,11029],[4872,5570,7570,9814,10814,11025],[4873,5571,7571,9810,10810,11026],[4874,5572,7572,9811,10811,11027],[4875,5660,7660,9909,10909,11142],[4876,5661,7661,9905,10905,11143],[4877,5662,7662,9906,10906,11144],[4878,5663,7663,9907,10907,11140],[4879,5664,7664,9908,10908,11141],[4880,5666,7666,9910,10910,11147],[4881,5667,7667,9911,10911,11148],[4882,5668,7668,9912,10912,11149],[4883,5669,7669,9913,10913,11145],[4884,5665,7665,9914,10914,11146],[4885,5672,7672,9916,10916,11127],[4886,5673,7673,9917,10917,11128],[4887,5674,7674,9918,10918,11129],[4888,5670,7670,9919,10919,11125],[4889,5671,7671,9915,10915,11126],[4890,5653,7653,9922,10922,11132],[4891,5654,7654,9923,10923,11133],[4892,5650,7650,9924,10924,11134],[4893,5651,7651,9920,10920,11130],[4894,5652,7652,9921,10921,11131],[4895,5659,7659,9903,10903,11137],[4896,5655,7655,9904,10904,11138],[4897,5656,7656,9900,10900,11139],[4898,5657,7657,9901,10901,11135],[4899,5658,7658,9902,10902,11136],[4900,5685,7685,9934,10934,11167],[4901,5686,7686,9930,10930,11168],[4902,5687,7687,9931,10931,11169],[4903,5688,7688,9932,10932,11165],[4904,5689,7689,9933,10933,11166],[4905,5691,7691,9935,10935,11172],[4906,5692,7692,9936,10936,11173],[4907,5693,7693,9937,10937,11174],[4908,5694,7694,9938,10938,11170],[4909,5690,7690,9939,10939,11171],[4910,5697,7697,9941,10941,11152],[4911,5698,7698,9942,10942,11153],[4912,5699,7699,9943,10943,11154],[4913,5695,7695,9944,10944,11150],[4914,5696,7696,9940,10940,11151],[4915,5678,7678,9947,10947,11157],[4916,5679,7679,9948,10948,11158],[4917,5675,7675,9949,10949,11159],[4918,5676,7676,9945,10945,11155],[4919,5677,7677,9946,10946,11156],[4920,5684,7684,9928,10928,11162],[4921,5680,7680,9929,10929,11163],[4922,5681,7681,9925,10925,11164],[4923,5682,7682,9926,10926,11160],[4924,5683,7683,9927,10927,11161],[4925,5710,7710,9959,10959,11192],[4926,5711,7711,9955,10955,11193],[4927,5712,7712,9956,10956,11194],[4928,5713,7713,9957,10957,11190],[4929,5714,7714,9958,10958,11191],[4930,5716,7716,9960,10960,11197],[4931,5717,7717,9961,10961,11198],[4932,5718,7718,9962,10962,11199],[4933,5719,7719,9963,10963,11195],[4934,5715,7715,9964,10964,11196],[4935,5722,7722,9966,10966,11177],[4936,5723,7723,9967,10967,11178],[4937,5724,7724,9968,10968,11179],[4938,5720,7720,9969,10969,11175],[4939,5721,7721,9965,10965,11176],[4940,5703,7703,9972,10972,11182],[4941,5704,7704,9973,10973,11183],[4942,5700,7700,9974,10974,11184],[4943,5701,7701,9970,10970,11180],[4944,5702,7702,9971,10971,11181],[4945,5709,7709,9953,10953,11187],[4946,5705,7705,9954,10954,11188],[4947,5706,7706,9950,10950,11189],[4948,5707,7707,9951,10951,11185],[4949,5708,7708,9952,10952,11186],[4950,5735,7735,9984,10984,11217],[4951,5736,7736,9980,10980,11218],[4952,5737,7737,9981,10981,11219],[4953,5738,7738,9982,10982,11215],[4954,5739,7739,9983,10983,11216],[4955,5741,7741,9985,10985,11222],[4956,5742,7742,9986,10986,11223],[4957,5743,7743,9987,10987,11224],[4958,5744,7744,9988,10988,11220],[4959,5740,7740,9989,10989,11221],[4960,5747,7747,9991,10991,11202],[4961,5748,7748,9992,10992,11203],[4962,5749,7749,9993,10993,11204],[4963,5745,7745,9994,10994,11200],[4964,5746,7746,9990,10990,11201],[4965,5728,7728,9997,10997,11207],[4966,5729,7729,9998,10998,11208],[4967,5725,7725,9999,10999,11209],[4968,5726,7726,9995,10995,11205],[4969,5727,7727,9996,10996,11206],[4970,5734,7734,9978,10978,11212],[4971,5730,7730,9979,10979,11213],[4972,5731,7731,9975,10975,11214],[4973,5732,7732,9976,10976,11210],[4974,5733,7733,9977,10977,11211],[4975,5635,7635,9884,10884,11242],[4976,5636,7636,9880,10880,11243],[4977,5637,7637,9881,10881,11244],[4978,5638,7638,9882,10882,11240],[4979,5639,7639,9883,10883,11241],[4980,5641,7641,9885,10885,11247],[4981,5642,7642,9886,10886,11248],[4982,5643,7643,9887,10887,11249],[4983,5644,7644,9888,10888,11245],[4984,5640,7640,9889,10889,11246],[4985,5647,7647,9891,10891,11227],[4986,5648,7648,9892,10892,11228],[4987,5649,7649,9893,10893,11229],[4988,5645,7645,9894,10894,11225],[4989,5646,7646,9890,10890,11226],[4990,5628,7628,9897,10897,11232],[4991,5629,7629,9898,10898,11233],[4992,5625,7625,9899,10899,11234],[4993,5626,7626,9895,10895,11230],[4994,5627,7627,9896,10896,11231],[4995,5634,7634,9878,10878,11237],[4996,5630,7630,9879,10879,11238],[4997,5631,7631,9875,10875,11239],[4998,5632,7632,9876,10876,11235],[4999,5633,7633,9877,10877,11236]],"logical_witnesses":{"X":[250,646,1146,1250,1646,2184,2243,3146,4446,4661,4966,5184,5453,5729,6243,6646,6750,7453,7999],"Z":[0,469,500,1469,1909,2844,3000,3063,4063,4573,4812,5322,5514,6063,6469,6500,7322,7514,7844]}}
#|
# END MEMBER
# BEGIN MEMBER  double/upper_witnesses.json
#|{
#|  "X": [
#|    0,
#|    60,
#|    122,
#|    186,
#|    242,
#|    1500,
#|    1560,
#|    1622,
#|    1686,
#|    1742,
#|    4000,
#|    4060,
#|    4122,
#|    4186,
#|    4242,
#|    5500,
#|    5560,
#|    5622,
#|    5686,
#|    5742,
#|    12000,
#|    12060,
#|    12122,
#|    12186,
#|    12242,
#|    13500,
#|    13560,
#|    13622,
#|    13686,
#|    13742
#|  ],
#|  "Z": [
#|    0,
#|    60,
#|    122,
#|    186,
#|    242,
#|    1500,
#|    1560,
#|    1622,
#|    1686,
#|    1742,
#|    2000,
#|    2060,
#|    2122,
#|    2186,
#|    2242,
#|    3500,
#|    3560,
#|    3622,
#|    3686,
#|    3742,
#|    4000,
#|    4060,
#|    4122,
#|    4186,
#|    4242,
#|    5500,
#|    5560,
#|    5622,
#|    5686,
#|    5742
#|  ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  double/verify_double.py
#|"""Rebuild and check the connected double of the 12,000-qubit CSS code."""
#|import argparse
#|import json
#|import subprocess
#|import tempfile
#|from pathlib import Path
#|
#|HERE = Path(__file__).parent
#|EXPECTED = {"X": (1006410717, 16, 16, 2000), "Z": (1032373602, 19, 18, 2250)}
#|
#|
#|def pivots(rows):
#|    table = {}
#|    for row in rows:
#|        value = sum(1 << q for q in row)
#|        while value:
#|            k = value.bit_length() - 1
#|            if k not in table:
#|                table[k] = value
#|                break
#|            value ^= table[k]
#|    return table
#|
#|
#|def nontrivial(word, table):
#|    value = sum(1 << q for q in word)
#|    while value:
#|        j = value.bit_length() - 1
#|        if j not in table:
#|            return True
#|        value ^= table[j]
#|    return False
#|
#|
#|def syndrome_is_zero(word, columns):
#|    touched = set()
#|    for q in word:
#|        touched.symmetric_difference_update(columns[q])
#|    return not touched
#|
#|
#|def columns(rows, n):
#|    out = [[] for _ in range(n)]
#|    for i, row in enumerate(rows):
#|        for q in row:
#|            out[q].append(i)
#|    return out
#|
#|
#|def syndromed_edges(rows, masks, n):
#|    result = [[] for _ in range(n)]
#|    for i, (row, mask) in enumerate(zip(rows, masks)):
#|        for k, q in enumerate(row):
#|            result[q].append((i, (mask >> k) & 1))
#|    return result
#|
#|
#|def sheet_assignment(word, incident):
#|    # Variable j chooses the bit over the j-th qubit of this word.
#|    equations = {}
#|    for j, q in enumerate(word):
#|        for check, sign in incident[q]:
#|            mask, rhs = equations.get(check, (0, 0))
#|            equations[check] = mask ^ (1 << j), rhs ^ sign
#|    linear = {}
#|    for mask, rhs in equations.values():
#|        assert mask.bit_count() % 2 == 0
#|        while mask:
#|            k = mask.bit_length() - 1
#|            if k not in linear:
#|                linear[k] = mask, rhs
#|                break
#|            basis, bit = linear[k]
#|            mask ^= basis
#|            rhs ^= bit
#|        if mask == 0 and rhs:
#|            return None
#|    result = 0
#|    for k, (mask, rhs) in sorted(linear.items()):
#|        bit = rhs ^ ((result & mask).bit_count() % 2)
#|        result |= bit << k
#|    return result
#|
#|
#|def right_index(index, u, v, w):
#|    base, sheet = divmod(index, 125)
#|    ab, c = divmod(sheet, 5)
#|    a, b = divmod(ab, 5)
#|    return 125 * base + 25 * ((a + u) % 5) + 5 * ((b + v) % 5) + (c + w + a * v) % 5
#|
#|
#|def verify_parent_symmetry(parent):
#|    generators = [(1, 0, 0), (0, 1, 0)]
#|    orbit = {0}
#|    todo = [0]
#|    while todo:
#|        q = todo.pop()
#|        for g in generators:
#|            target = right_index(q, *g)
#|            if target not in orbit:
#|                orbit.add(target)
#|                todo.append(target)
#|    assert len(orbit) == 125
#|    for sector in "XZ":
#|        rows = parent[sector]
#|        for g in generators:
#|            for i, row in enumerate(rows):
#|                assert [right_index(q, *g) for q in row] == rows[right_index(i, *g)]
#|
#|
#|def translates(word):
#|    # The input is ordered by 96 types, with physical sheets of H(F_5)
#|    # enumerated by 25*a + 5*b + c. Right multiplication preserves all rows.
#|    coordinates = []
#|    for q in word:
#|        base, sheet = divmod(q, 125)
#|        ab, c = divmod(sheet, 5)
#|        a, b = divmod(ab, 5)
#|        coordinates.append((base, a, b, c))
#|    output = set()
#|    for u in range(5):
#|        for v in range(5):
#|            for w in range(5):
#|                shifted = [
#|                    125 * base + 25 * ((a + u) % 5) + 5 * ((b + v) % 5)
#|                    + ((c + w + a * v) % 5)
#|                    for base, a, b, c in coordinates
#|                ]
#|                output.add(tuple(sorted(shifted)))
#|    return output
#|
#|
#|def native_words(sector, parent, directory):
#|    nodes, count, orbit_count, physical_count = EXPECTED[sector]
#|    path = directory / ("native_" + sector.lower() + "_words.txt")
#|    text = path.read_text().splitlines()
#|    assert text[0].split() == [sector, "19", "0", "96", str(nodes), str(count), "0"]
#|    assert len(text) - 1 == count
#|    raw = set()
#|    representatives = set()
#|    for line in text[1:]:
#|        fields = line.split()
#|        assert fields[:2] == [sector, "logical"]
#|        word = tuple(map(int, fields[2:]))
#|        assert len(word) == len(set(word)) == 19
#|        assert list(word) == sorted(word) and word[0] % 125 == 0
#|        extended = translates(word)
#|        assert len(extended) == 125
#|        representatives.add(min(extended))
#|        raw.update(extended)
#|    assert len(representatives) == orbit_count and len(raw) == physical_count
#|    return sorted(raw)
#|
#|
#|def expand(parent, labels):
#|    n = parent["n"]
#|    rows = parent["X"] + parent["Z"]
#|    masks = labels["row_sign_masks"]
#|    assert labels["sheets"] == 2 and len(rows) == len(masks)
#|    result = []
#|    graph = [[] for _ in range(n + len(rows))]
#|    for i, (row, mask) in enumerate(zip(rows, masks)):
#|        assert 0 <= mask < 64 and len(row) == len(set(row)) == 6
#|        for t in range(2):
#|            result.append([2 * q + (t ^ ((mask >> k) & 1)) for k, q in enumerate(row)])
#|        for k, q in enumerate(row):
#|            voltage = (mask >> k) & 1
#|            graph[q].append((n + i, voltage))
#|            graph[n + i].append((q, voltage))
#|    potential = {0: 0}
#|    todo = [0]
#|    connected_double = False
#|    while todo:
#|        q = todo.pop()
#|        for r, bit in graph[q]:
#|            expected = potential[q] ^ bit
#|            if r not in potential:
#|                potential[r] = expected
#|                todo.append(r)
#|            elif potential[r] != expected:
#|                connected_double = True
#|    assert len(potential) == len(graph) and connected_double
#|    split = 2 * len(parent["X"])
#|    return {"X": result[:split], "Z": result[split:]}
#|
#|
#|def rerun_census(parent, directory):
#|    rows = parent["X"] + parent["Z"]
#|    input_text = (
#|        f"{parent['n']} 125 {len(parent['X'])} {len(parent['Z'])} 19\n"
#|        + "".join(f"{len(row)} " + " ".join(map(str, row)) + "\n" for row in rows)
#|    )
#|    with tempfile.TemporaryDirectory() as tmp:
#|        exe = Path(tmp) / "words"
#|        subprocess.run(["c++", "-std=c++17", "-O3", str(directory / "enumerate_words.cpp"),
#|                        "-o", str(exe)], check=True)
#|        inheritance = Path(tmp) / "projection"
#|        subprocess.run(["c++", "-std=c++17", "-O3", str(directory / "cover_projection.cpp"),
#|                        "-o", str(inheritance)], check=True)
#|        cutoff_input = input_text.replace(" 19\n", " 18\n", 1)
#|        for sector, nodes in (("X", 863754909), ("Z", 889304100)):
#|            job = subprocess.run([str(inheritance), sector], input=cutoff_input,
#|                                 text=True, capture_output=True, check=True)
#|            lines = job.stdout.splitlines()
#|            assert f"nodes {nodes}" in lines
#|            for line in lines:
#|                if line.startswith("weight "):
#|                    assert line.endswith(" unresolved 0")
#|                else:
#|                    assert not line.startswith("first ")
#|            print("Replayed parent all-descendant exclusion through 18", sector, flush=True)
#|        for sector in ("X", "Z"):
#|            job = subprocess.run(
#|                [str(exe), sector, "19", "0", "96", "0", "1"], input=input_text,
#|                text=True, capture_output=True, check=True
#|            )
#|            record = directory / ("native_" + sector.lower() + "_words.txt")
#|            assert job.stdout.splitlines() == record.read_text().splitlines()
#|            print("Replayed full census", sector, flush=True)
#|
#|
#|def main():
#|    parser = argparse.ArgumentParser()
#|    parser.add_argument("--full", action="store_true", help="recompute the parent all-descendant exclusion and native weight-19 census")
#|    parser.add_argument("--emit", type=Path, help="write the physical child rows and distance intervals")
#|    args = parser.parse_args()
#|    parent = json.loads((HERE / "parent_12000_sparse.json").read_text())
#|    labels = json.loads((HERE / "double_signs.json").read_text())
#|    verify_parent_symmetry(parent)
#|    if args.full:
#|        rerun_census(parent, HERE)
#|    physical = expand(parent, labels)
#|    n = 2 * parent["n"]
#|    check_columns = {s: columns(physical[s], n) for s in "XZ"}
#|    assert all(syndrome_is_zero(row, check_columns["X"]) for row in physical["Z"])
#|    dimensions = {s: len(pivots(physical[s])) for s in "XZ"}
#|    assert dimensions == {"X": 10000, "Z": 10000}
#|    assert n == 24000 and n - sum(dimensions.values()) == 4000
#|    assert max(len(a) + len(b) for a, b in zip(check_columns["X"], check_columns["Z"])) == 6
#|    masks = labels["row_sign_masks"]
#|    offset = len(parent["X"])
#|    stored_upper = json.loads((HERE / "upper_witnesses.json").read_text())
#|    for sector, opposite in (("X", "Z"), ("Z", "X")):
#|        native = native_words(sector, parent, HERE)
#|        own = pivots(parent[sector])
#|        parity = columns(parent[opposite], parent["n"])
#|        edges = syndromed_edges(parent[opposite], masks[offset:] if opposite == "Z" else masks[:offset], parent["n"])
#|        for word in native:
#|            assert syndrome_is_zero(word, parity) and nontrivial(word, own)
#|            assert sheet_assignment(word, edges) is None
#|        word = stored_upper[sector]
#|        assert len(word) == len(set(word))
#|        assert syndrome_is_zero(word, check_columns[opposite])
#|        assert nontrivial(word, pivots(physical[sector]))
#|        print(sector, len(native), "blocked native minimum words; physical distance interval",
#|              [20, len(word)], flush=True)
#|    if args.emit:
#|        out = {"n": n, "k": 4000, "index_base": 0, "lift_degree_from_h5b": 2,
#|               "root_12_projection_divisor": 2000,
#|               "indexing": "For data and each separate check sector, index // 2 gives its H5b parent. index // 2000 gives its original 12-type index.",
#|               "d_X_lower": 20, "d_Z_lower": 20, "d_X_upper": len(stored_upper["X"]),
#|               "d_Z_upper": len(stored_upper["Z"]), "X": physical["X"], "Z": physical["Z"],
#|               "logical_witnesses": stored_upper}
#|        args.emit.write_text(json.dumps(out, separators=(",", ":")) + "\n")
#|
#|
#|if __name__ == "__main__":
#|    main()
#|
# END MEMBER
# BEGIN MEMBER  double/cover_projection.cpp
#|// Enumerate connected supports in a physical base which may lift to a
#|// minimum CSS logical of a commuting Tanner cover. All indices are zero-based.
#|#include <algorithm>
#|#include <array>
#|#include <iostream>
#|#include <string>
#|#include <set>
#|#include <vector>
#|using Row=std::array<int,6>;
#|using Rows=std::vector<Row>;
#|
#|class ProjectionSearch {
#| public:
#|  ProjectionSearch(int n,int stride,int bound,const Rows& checks,const Rows& stabilizers)
#|      : n(n),stride(stride),bound(bound),parity(checks),stabs(stabilizers),inc(n),sinc(n),
#|        counts(checks.size()),where(checks.size(),-1),assigned(n),present(n),
#|        marks(n),extra(n),stopping(bound+1),unresolved(bound+1) {
#|    for(int i=0;i<int(parity.size());i++) for(int q:parity[i])inc[q].push_back(i);
#|    for(int i=0;i<int(stabs.size());i++) for(int q:stabs[i])sinc[q].push_back(i);
#|    for(const auto& v:inc)maxDegree=std::max(maxDegree,int(v.size()));
#|  }
#|  void run(){
#|    for(int q=0;q<n;q+=stride){
#|      root=q;assigned[q]=1;push(q);search(bound-1);pop(q);assigned[q]=0;
#|    }
#|    std::cout<<"nodes "<<nodes<<"\n";
#|    for(int i=1;i<=bound;i++) if(stopping[i]||unresolved[i])
#|      std::cout<<"weight "<<i<<" supports "<<stopping[i]<<" unresolved "<<unresolved[i]<<"\n";
#|  }
#| private:
#|  int n,stride,bound,root=0,maxDegree=0;
#|  const Rows& parity;
#|  const Rows& stabs;
#|  std::vector<std::vector<int>> inc,sinc;
#|  std::vector<int> counts,where,open,support;
#|  std::vector<char> assigned,present;
#|  std::vector<unsigned long long> marks;
#|  unsigned long long stamp=0,nodes=0;
#|  std::vector<int> extra;
#|  std::vector<unsigned long long> stopping,unresolved;
#|
#|  void change(int q,int d){
#|    for(int i:inc[q]){
#|      int old=counts[i];
#|      counts[i]+=d;
#|      if(old==1){
#|        int k=where[i],back=open.back();
#|        open[k]=back;where[back]=k;open.pop_back();where[i]=-1;
#|      }
#|      if(counts[i]==1){where[i]=open.size();open.push_back(i);}
#|    }
#|  }
#|  void push(int q){present[q]=1;support.push_back(q);change(q,1);}
#|  void pop(int q){change(q,-1);support.pop_back();present[q]=0;}
#|
#|  bool forcedShortening()const{
#|    // If four occupied sites of h are joined by parity checks which meet both
#|    // the projected support and h in precisely the same pair, any realization
#|    // occupies at least four sites in one lifted stabilizer row over h.
#|    std::vector<int> candidates;
#|    for(int q:support)candidates.insert(candidates.end(),sinc[q].begin(),sinc[q].end());
#|    std::sort(candidates.begin(),candidates.end());
#|    for(auto it=candidates.begin();it!=candidates.end();){
#|      int h=*it;auto end=std::upper_bound(it,candidates.end(),h);
#|      int size=int(end-it);it=end;
#|      if(size<4)continue;
#|      const Row& row=stabs[h];
#|      std::array<int,6> component{0,1,2,3,4,5};
#|      auto find=[&component](int i){while(component[i]!=i)i=component[i];return i;};
#|      for(int a=0;a<6;a++)if(present[row[a]]){
#|        for(int c:inc[row[a]])if(counts[c]==2){
#|          int number=0,second=-1;
#|          for(int j=0;j<6;j++){
#|            if(std::find(parity[c].begin(),parity[c].end(),row[j])!=parity[c].end()){
#|              number++;if(j!=a)second=j;
#|            }
#|          }
#|          if(number==2&&present[row[second]])component[find(a)]=find(second);
#|        }
#|      }
#|      std::array<int,6> sizes{};
#|      for(int j=0;j<6;j++)if(present[row[j]]&&++sizes[find(j)]>=4)return true;
#|    }
#|    return false;
#|  }
#|
#|  void multiplicities(size_t first,int left,const std::set<int>& hit,bool& feasible){
#|    if(feasible)return;
#|    if(!left){
#|      for(int i:hit){
#|        int sum=0,mx=0;
#|        for(int q:parity[i])if(present[q]){
#|          int v=extra[q]+1;sum+=v;mx=std::max(mx,v);
#|        }
#|        if(sum%2||2*mx>sum)return;
#|      }
#|      feasible=true;return;
#|    }
#|    for(size_t i=first;i<support.size();i++){
#|      int q=support[i];extra[q]++;
#|      multiplicities(i,left-1,hit,feasible);
#|      extra[q]--;
#|      if(feasible)return;
#|    }
#|  }
#|
#|  void search(int left){
#|    nodes++;
#|    std::vector<int> choices;
#|    if(!open.empty()){
#|      if(!left||int(open.size())>left*maxDegree)return;
#|      std::vector<int> ordered=open;
#|      std::sort(ordered.begin(),ordered.end());
#|      unsigned long long id=++stamp;
#|      int best=7,disjoint=0;
#|      for(int i:ordered){
#|        int available=0;bool shared=false;
#|        for(int q:parity[i])if(q>=root&&!assigned[q]){
#|          available++;if(marks[q]==id)shared=true;
#|        }
#|        if(!available)return;
#|        if(available<best){
#|          best=available;choices.clear();
#|          for(int q:parity[i])if(q>=root&&!assigned[q])choices.push_back(q);
#|        }
#|        if(!shared){
#|          if(++disjoint>left)return;
#|          for(int q:parity[i])if(q>=root&&!assigned[q])marks[q]=id;
#|        }
#|      }
#|    }else{
#|      auto size=support.size();stopping[size]++;
#|      std::set<int> hit;
#|      for(int q:support)hit.insert(inc[q].begin(),inc[q].end());
#|      if(!forcedShortening()){
#|        for(int d=0;d<=left;d++){
#|          bool feasible=false;
#|          multiplicities(0,d,hit,feasible);
#|          if(feasible){
#|            int weight=int(size)+d;
#|            if(!unresolved[weight]){
#|              std::cout<<"first "<<weight;
#|              for(int q:support)std::cout<<" "<<q;
#|              std::cout<<"\n";
#|            }
#|            unresolved[weight]++;
#|          }
#|        }
#|      }
#|      if(!left)return;
#|      for(int i:hit)for(int q:parity[i])if(q>=root&&!assigned[q])choices.push_back(q);
#|      std::sort(choices.begin(),choices.end());
#|      choices.erase(std::unique(choices.begin(),choices.end()),choices.end());
#|    }
#|    for(int q:choices){
#|      assigned[q]=1;push(q);search(left-1);pop(q);
#|      // Siblings after this one omit q. The flags are cleared at this node's end.
#|    }
#|    for(int q:choices)assigned[q]=0;
#|  }
#|};
#|
#|int main(int argc,char** argv){
#|  int n,o,nx,nz,cap;
#|  if(argc!=2||!(std::cin>>n>>o>>nx>>nz>>cap))return 2;
#|  Rows x(nx),z(nz);
#|  for(Rows* block:{&x,&z})for(Row& row:*block){
#|    int weight;std::cin>>weight;if(weight!=6)return 3;
#|    for(int& q:row){std::cin>>q;if(q<0||q>=n)return 4;}
#|  }
#|  for(char s:std::string(argv[1])){
#|    if(s!='X'&&s!='Z')return 5;
#|    std::cout<<"sector "<<s<<"\n";
#|    ProjectionSearch test(n,o,cap,s=='X'?z:x,s=='X'?x:z);
#|    test.run();
#|  }
#|}
#|
# END MEMBER
