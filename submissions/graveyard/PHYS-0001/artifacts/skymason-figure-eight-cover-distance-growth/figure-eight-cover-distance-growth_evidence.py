# -*- coding: utf-8 -*-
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
# There are 292 pairs of base rows sharing two sites and six sharing four. A two-site pair gives one equality of transports. The four transports of a four-site pair have at least one of three perfect matchings into equal pairs. Thus every commuting abelian lift factors through at least one of 3^6 = 729 presented abelian groups. Coinciding transport values can admit several matchings. Every finite connected cover with abelian monodromy can be put into this regular form: the effective abelian permutation group acts transitively, every point stabilizer is the same, and faithfulness makes that stabilizer trivial.
# 
# `sixteen_templates.json` contains two lists of 16 qubit occurrences and their explicit incidence pairings, one for each error sector. In each list the mod-two projection onto the 96 data types has weight 14, commutes with the opposite checks and lies outside the same-sector stabilizer span. The replay directly verifies all three facts. Each occurrence is paired exactly once at every relevant opposite check. In a pairing between data occurrences a and b at a check h, the required sheet displacement equals the label on (h,b) minus that on (h,a). Assign one arbitrary sheet per connected component of this pairing graph. All remaining occurrences can be placed consistently if the displacement around every closed walk vanishes.
# 
# `verify_ceiling.py` computes a spanning set of these cycle conditions and verifies that every condition vanishes in each of the 729 finitely presented abelian groups. It uses substitutions with unit integer coefficients and Euclidean **unimodular integer** row and column operations, also transforming the test coordinates. Divisibility by the diagonal relations and zero entries in the free coordinates certify vanishing, including finite torsion. Paired incidences therefore meet the same lifted check. Occurrences falling on the same data qubit cancel in pairs. The binary projection still equals the given 14-site parent logical; every lifted stabilizer projects into the parent stabilizer span. The resulting pure error is logical and has weight at most 16 in both sectors. Exact distance 16 for the cyclic 71-sheet example proves sharpness.
# 
# An independent bound follows from maximal minors. In a parity submatrix touching exactly r checks on r+1 selected data columns, the determinants after deleting each column form a kernel word over the commutative group algebra in characteristic two. A perfect matching contributes one group element. If the vector of their parities on the parent is logical, so is the cover word. The supplied minors give bounds 11 in both sectors of the original 12-qubit presentation, and bounds 22 and 20 for the 96-qubit presentation. In 648 of the 729 pairing systems, matching terms cancel in a 96-parent Z minor to give the stronger bound 10. The remaining 81 systems have pairing option zero at both indices 2 and 3 under the file's lexicographic enumeration. A single physical code can satisfy multiple systems.
# 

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

RUNS = [['all_covers/verify_ceiling.py', '--matrix', '../abelian/PHYS_0001_288_48_7_sparse.json'], ['abelian/verify_ceiling.py'], ['abelian/verify_covers.py', '--case', 'cyclic71']]
FULL_RUNS = [['all_covers/figure_eight_binary_audit.py'], ['abelian/verify_covers.py', '--case', 'cyclic71', '--full']]
INDEX = {'abelian/PHYS_0001_288_48_7_sparse.json': ('utf8', '4fe36e4a9bcf0ff36cd6ff0f5e37e65a4ef84fac7971bc0f6aec294bd63b0df7', 6188), 'abelian/base96.json': ('utf8', 'a495c7126f0bf18a4c877fe0e5acdd02eb4b9de540eb518ada3e3535e123f97e', 5946), 'abelian/cofactor_certificates.json': ('utf8', 'f722847d2717a2a1246c0b2e531fa43f135d1d1bb609bac44ede85c0d4375541', 1640), 'abelian/plain_distance.cpp': ('utf8', '1a0a7cba09230541111e6dc97241a1dd8671ef788a4ca3b3fffac42d18a6d291', 4842), 'abelian/search_records.json': ('utf8', 'b5bf2cef652679e311151421396cfe569297f3b59eaf6a2fd872498920f5bae3', 295), 'abelian/shorten_distance.cpp': ('utf8', 'b5b3e06f8b8ca1a1c33cede66660c9f9481b3647fb80a89e3b4c911f87d6a821', 5077), 'abelian/sixteen_templates.json': ('utf8', '7904f7d3408754032aa3260a638043e66b78474e89b113d5ed791f45daf61e2f', 2270), 'abelian/verify_ceiling.py': ('utf8', '3c43412736ebca48c1d138c67028a421be685d368f9f51b35fd60bbc633f1bf7', 8388), 'abelian/verify_covers.py': ('utf8', '699bcdbf5abdc709f977719ac6964d340b702cf3db48bce25ffb7d6470cc369c', 6254), 'abelian/voltage_certificates.json': ('utf8', '294452977146ac4efae37b2f1eb2afa001dbb6baf5ef2ef20eb110846b5859b5', 7552), 'all_covers/FIGURE_EIGHT_DISTANCE_CEILING.md': ('utf8', '4c6ba36df80cc6c397ed3c059c54bf5d2a835d9f34106a54bd6420f068aa0795', 10586), 'all_covers/FIGURE_EIGHT_PROOF_AUDIT.md': ('utf8', '8f4481054a76b37ae49ab197e8bed0435fa0f1395f1391cc76bdb236987c31d2', 7218), 'all_covers/figure_eight_binary_audit.py': ('utf8', '320802e39df5d2356daac000a12b1bd0ffd6e061dbe487c014c9849443be880f', 5176), 'all_covers/figure_eight_binary_results.json': ('utf8', 'eec070c762ae748338067f0b95b5203c72c671135ba79ae4c70e786d953d7a33', 387), 'all_covers/physical_checks.json': ('utf8', '78937d8aa0a4f29c5b29f335cf2e3d3ffb25aa527881cbd728b8cc35737d0ab6', 6737), 'all_covers/verify_ceiling.py': ('utf8', '9f3d80270eb996ef1929af82a328e73b49a064f8ac080b610d26b454e173dec7', 11569)}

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
    args=opts.parse_args()
    with tempfile.TemporaryDirectory() as td:
        root=Path(td)
        restore(root)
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
#|    int n,p,nx,nz,limit;
#|    if(!(std::cin>>n>>p>>nx>>nz>>limit))return 2;
#|    Checks x(nx),z(nz);
#|    for(Checks* block:{&x,&z})for(auto& row:*block){
#|        int size;std::cin>>size;row.resize(size);
#|        for(int& q:row)std::cin>>q;
#|    }
#|    for(int side=0;side<2;++side){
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
#|        run=subprocess.run([str(bin1)],input=inp,text=True,capture_output=True,check=True)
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
