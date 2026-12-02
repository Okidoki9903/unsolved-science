# -*- coding: utf-8 -*-
# # A distance-four ceiling for intact four-qubit inner blocks
# 
# **Theorem.** Suppose a binary stabilizer code contains XXXX and ZZZZ on each of M disjoint four-qubit blocks. It may also have U bare data qubits. It has some generating presentation of physical weight at most six. Let N=4M+U, K its encoded dimension and d its physical Pauli distance. The extra generators can be general mixed Paulis, enter different logical axes at each block, and be arbitrarily redundant.
# 
# 1. If d≥5, then 20K≤10M+11U. With U=0 this gives K/N≤1/8. Hence when all sites are in intact blocks and K/N≥15%, **d≤4**. The connected weight-six examples below attain four at rate one sixth.
# 2. If d≥7, then 13K≤6M+7U. With U=0 this gives K/N≤3/26.
# 3. For a family with d/log N tending to infinity, 17K≤6M+7U+o(N). In particular physical rate at least 15% requires liminf U/N≥21/110, about 19.09%. This is a necessary condition. Achievability at that bare-site fraction is open here.
# 
# These conclusions apply to the local four-qubit stabilizer itself, which may be part of a larger stabilizer space. They allow arbitrary cover groups or coupling graphs. Gauge-only inner checks that do not belong to the static stabilizer space fall outside the hypotheses.
# 
# ## Local costs and ranks
# 
# An intact [[4,2,2]] block represents two virtual qubits. Its normalizer modulo its two stabilizers has 15 nonidentity labels. Nine have minimum physical weight two, and six have minimum weight three. An explicit binary symplectic basis uses X supports 0011 and 0101 and Z supports 0101 and 0011. Taking the smallest of the four representatives of each label proves these counts. A bare site represents one virtual qubit, with all nonzero costs one.
# 
# For either d≥5 or d≥7 all single-group centralizers are stabilizers, since their representatives cost at most three. Quotient first by the full subspace of onsite stabilizers on each group, discarding its locally fixed logical degrees. This is a local symplectic reduction. If a single-group stabilizer remained after reduction, it could be lifted and cleaned of its fixed onsite coordinates, contradicting maximality of the original onsite space. Let c_i=2 on a packed group and 1 on a bare site, a_i the number of onsite logical degrees removed there, and q_i=c_i−a_i. Put A_p=Σa_i over packed sites, A_b=Σa_i over bare sites, A=A_p+A_b and Q=2M+U−A. Physical representatives of reduced labels minimize over their underlying local cosets. No cost increases. Any nonzero label on packed data costs two or three, and any bare label costs one.
# 
# Let B be the dimension of the span of all reduced stabilizers supported on at most two groups. Choose its independent basis from those short stabilizers and extend to a basis of the full code using the original rows. Write R=Q−K. Each chosen short stabilizer has physical cost at most six, since any two groups require at most six sites. Its weighted group incidence is at most four. Every other basis row has weighted incidence at most six by the original measured presentation. Here a group incidence costs c_i. Let d_i count incident basis checks at i, D=Σc_i d_i, and E count local incidences of cost three on packed groups. Then
# ```
# D ≤ 6R−2B,           D+E ≤ 6R.
# ```
# 
# The symplectic syndrome map from the 2q_i local binary degrees at i to its d_i incident check bits is injective. Otherwise there would be a surviving one-group centralizer. Let F be the weighted size Σ c_i of groups where d_i=2q_i, C=2M+U, and Q_w=Σ c_i q_i. If T=Σ c_i max(d_i−2q_i−1,0), the exact incidence count is
# ```
# D = 2Q_w+C−F+T,       Q_w=4M+U−2A_p−A_b.
# ```
# 
# ## Unit syndromes and physical distance five
# 
# On a group counted in F every unit incident syndrome has a unique local Pauli preimage, and these preimages form a basis. For a measured row j, take unit-syndrome preimages from distinct groups, and take their pairwise sums against one chosen reference preimage. If there are l_j eligible preimages, this yields max(l_j−1,0) independent two-group centralizers. All of these pairwise differences over all rows j are independent. In any linear relation among them, their coefficients in the above local bases must vanish separately at every group. The nonreference coefficient in each row therefore vanishes. When these differences all have sufficiently small physical weight to be stabilizers, their total number is at most B. Thus the number of eligible preimages summed over rows is at most R+B.
# 
# For d≥5 take only packed preimages of physical cost two and all bare ones. A qualifying pair costs at most four. A full-rank two-qubit packed group with h cost-three incidences has at least 4−h−1 eligible dual-basis preimages. This finite local inequality can be verified on the 840 unordered bases of the four-dimensional binary symplectic space. In `local_audit.py`, for every independent four-tuple of nonzero labels, compute the four unique vectors with each unit commutator syndrome. The number of heavy dual vectors never exceeds one plus the number of heavy primal labels. For a reduced one-qubit packed group the two dual preimages are the original two basis labels interchanged. A fully removed group contributes zero. Every full bare group has all 2q_i unit syndromes eligible.
# 
# Let F_p count unweighted packed groups in F. The number of eligible preimages is at least 2F−2A−F_p−E. Since F_p≤F/2, we have
# ```
# 3F/2 ≤ R+B+2A+E ≤ 10R+2A−3D/2.
# ```
# The second inequality uses B≤(6R−D)/2 and E≤6R−D. Substitution of D≥2Q_w+C−F gives 20R≥6Q_w+3C−4A. Equivalently,
# ```
# 20K + 4A_p + 10A_b ≤ 10M+11U.
# ```
# This proves the first bound and the upper distance four at 15% with U=0.
# 
# ## Physical distance seven and the asymptotic bound
# 
# At d≥7 use all local unit-syndrome preimages, since a pair costs at most six. Then 2F−2A≤R+B. Combining this with the incidence identity gives
# ```
# 13K + 3A_p + 7A_b + 3B + 2T ≤ 6M+7U.                 (1)
# ```
# Dropping nonnegative terms gives the second finite bound.
# 
# For the asymptotic step, choose locally independent **commuting** axes whose nonzero syndromes have weight at most two. If f_i is the number missing from a full q_i-element commuting basis, one can choose them so
# ```
# 2 f_i ≤ c_i max(d_i−2q_i−1,0).                        (2)
# ```
# For q_i=1, the three nonzero local Paulis have total syndrome weight 2d_i. If d_i≤4, at least one syndrome has weight at most two. If d_i≥5, the right side covers even one missing axis. For q_i=2 and d_i=4, the full space contains ten nonzero syndromes of weight at most two. For d_i=5 the image is a hyperplane. If its single parity equation involves s coordinates, the number of nonzero syndromes of weight at most two is (5−s)+binom(5−s,2)+binom(s,2), at least six. A set of six local binary Paulis in four symplectic dimensions cannot all anticommute in pairs, since their off-diagonal all-ones Gram matrix has rank six. Two distinct commuting axes therefore exist. For d_i=6 a length-six binary code of dimension four has a nonzero word of weight at most two, since 16 disjoint radius-one Hamming balls would require 112 points in a 64-point space. Only one axis can be missing. For d_i≥7 both missing axes are allowed in (2). The degree-4,5,6 cases were independently enumerated over multisets of local labels.
# 
# The local frame yields s≥Q−T/2 independent commuting operators with syndrome weight at most two. If S is the rank-R stabilizer and V is this frame span, its accessible logical dimension is
# ```
# ell = s − R + dim(S∩V-perp) − dim(S∩V) ≥ K−T/2.
# ```
# Its total physical frame weight is at most 3Q. Represent each frame element by an edge joining its two flipped stabilizers, using an auxiliary vertex to absorb single or zero syndromes. The frame centralizers are the graph cycles. Delete one pivot edge for each independent stabilizer cycle. The remaining cycle space has dimension ell and all of its nonzero members are logical. Weighted graph systolic bounds then give d≤12Q log₂(1+ell)/ell whenever ell≥2. This is the same graph-frame principle used in the preceding PHYS-0001 study, now applied in the reduced, mixed-Pauli block space with physical frame costs.
# 
# Equation (1) implies ell≥(17K−6M−7U)/4. A linear positive excess on this expression forces d=O(log N). This gives the limsup statement. At K≥3(4M+U)/20 it requires 84M≤89U+o(N), equivalent to U/N≥21/110−o(1).
# 
# ## Sources and scope
# 
# The [[4,2,2]] stabilizer is standard. See the [Error Correction Zoo entry](https://errorcorrectionzoo.org/c/stab_4_2_2). The metric graph inequality used in the frame step is stated after equation (2.6) of [Balacheff, Parlier and Sabourau](https://math.uni.lu/parlier/Papers/BPS-Final.pdf). The earlier three-block packing calculation for pure CSS logicals used six physical sites per block. Here the physical blocks have four sites. Mixed logical axes, weighted local representatives, the four-site finite ceiling and the heterogeneous necessary condition are treated directly.
# 
# 
# # Octahedral checks and bare-site experiments
# 
# ## A connected family that attains the distance ceiling
# 
# Use six four-qubit blocks on the vertices of an octahedron. Its eight triangular faces supply eight outer stabilizer rows. At each vertex the four incident faces receive four independent local logical Pauli labels of physical cost two. Choose these labels so two faces anticommute locally precisely when their shared edge belongs to a chosen nine-edge set. This set is the complement of the perfect matching (0,2), (1,4), (3,5), with opposite vertex pairs (0,1), (2,3), (4,5). There is no local anticommutation when two faces share only that vertex. A shared chosen edge supplies a second anticommutation at its other endpoint. All eight rows therefore commute, and each has physical weight six.
# 
# `octahedron24.json` specifies the physical rows and the local representations. For this particular frame assignment, none of the 255 nonzero products of the outer rows is purely X or purely Z in the chosen virtual Pauli coordinates. This is a mixed stabilizer construction in that basis.
# 
# The triangle-check adjacency graph contains 24 edges and 14 vertices. Set its 13 tree voltages to zero. Nine independent equations on the 11 remaining edge variables match the two face-to-face paths on each chosen octahedral edge. The replay solves these equations over the rationals, checks the chosen solution is integral, and normalizes one non-tree voltage to 1. Applying the voltages modulo any positive sheet count m gives a connected cyclic cover. Connectivity follows from the zero-voltage spanning tree and the unit cycle. Pauli checks of weight six and the four-label local bases lift to every sheet.
# 
# A nonempty product of lifted outer rows acts nontrivially on every touched block. At that block the incident local labels are independent. Thus all 8m lifted outer rows are independent and no nonidentity outer stabilizer has support on fewer than three blocks. The two independent inner rows on each block give total physical rank 20m, so N=24m and K=4m. Each one-block Pauli outside the inner stabilizers has nonzero outer syndrome. A logical needs at least two blocks, each costing at least two physical data sites. Conversely the matrix contains a face with two incident groups whose separate unit-syndrome preimages have physical cost two. Choose their copies along one lifted face. Together they have zero syndrome and cannot be a stabilizer because they occupy only two groups. Hence the distance is exactly four at every m.
# 
# | Sheets | N | K | Physical distance |
# |---:|---:|---:|---:|
# | 1 | 24 | 4 | 4 |
# | 2 | 48 | 8 | 4 |
# | 3 | 72 | 12 | 4 |
# | 5 | 120 | 20 | 4 |
# | 11 | 264 | 44 | 4 |
# | 21 | 504 | 84 | 4 |
# 
# For each of these six sizes the physical rank, commutation, connectedness and the nontrivial weight-four witness were also checked directly.
# 
# ## Unpacking the octahedron and repacking a perfect code
# 
# Replace each chosen four-qubit block in the 24-site instance by its two bare logical qubits, keeping the same outer labels. The physical row weights still obey the six-site limit. For each of the 64 subsets the physical syndrome and row-span computation gives the exact distance.
# 
# | Number of blocks unpacked | d=2 | d=3 | d=4 |
# |---:|---:|---:|---:|
# | 0 | 0 | 0 | 1 |
# | 1 | 0 | 6 | 0 |
# | 2 | 8 | 7 | 0 |
# | 3 | 19 | 1 | 0 |
# | 4 | 15 | 0 | 0 |
# | 5 | 6 | 0 | 0 |
# | 6 | 1 | 0 | 0 |
# 
# A second test embeds the five-qubit perfect code and one fixed ancilla into three four-qubit blocks. There are 15 unordered pair partitions of the six virtual sites and ten distinct minimum-Pauli-cost tables up to two-qubit Clifford changes at each block. The replay exhausts all 15,000 combinations. It considers the full stabilizer span and accepts a layout if its physical weight-at-most-six elements generate the code. Exactly 12,960 layouts pass, all with physical distance four. The other 2,040 lack a six-local generating basis. Distances are exact by enumeration of the three logical Pauli cosets and the full stabilizer group. [Laflamme et al., *Perfect Quantum Error Correction Code*](https://arxiv.org/abs/quant-ph/9602019).
# 
# ## An explicit connected hybrid with distance five
# 
# Starting from two 31-site measured descendants of a 36-qubit mirror code from the prior PHYS-0001 study, we tried inserting intact four-qubit blocks into arbitrary pairs of measured data qubits, retaining the supplied outer generators. A nonzero paired logical label costs at least two, so every original weight-six row must meet a candidate pair at both sites or neither. This leaves only three pairs for the paper-coordinate example and one pair for the alternative-coordinate example. Trying all subsets and all ten local cost patterns exhausts this fixed-generator insertion class.
# 
# For the paper-coordinate input, three single-pair layouts and one two-pair layout preserve six-local checks. All four have physical distance five. None passes for the alternative input. The two-pair result uses pairs (listed in `PHYS_0001_35_6_5_hybrid.json`) with 27 other sites bare. Its 35 qubits encode six at rate 6/35, or 17.14%. It matches the input distance while using four additional physical sites.
# 
# The independent physical export checks connectivity, rank 29, all commutators and each check weight. It enumerates every physical Pauli of weight at most two and compares all syndrome collisions modulo the stabilizer span. Any logical of weight at most four would split into two such entries. No collision changes encoded information, and an explicit Pauli of weight five does. The complete physical rows and witness are in the JSON. Independently, the input-level search enumerated all 64 weight-five and 275 weight-six source logical Paulis on the paper-coordinate example and all 58 and 254 respectively on the alternative. The source rows and original qubit indices are included for reproducibility. [Khesin and Lu, mirror-code source](https://arxiv.org/abs/2603.05496).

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

RUNS = [['replay.py']]
FULL_RUNS = []
INDEX = {'CONSTRUCTIONS.md': ('utf8', '29400d74c8fff1e708a16e03766642cda1539338bde0540d2e208d449e4b8505', 5961), 'FOUR_BLOCK_BOUND.md': ('utf8', '7602281f0c035816bbb68b0eb65c34b8f3fd380ab31bc665ddb9662b2254535f', 9059), 'PHYS_0001_35_6_5_hybrid.json': ('utf8', 'a998f02993cf21739d16cf3f3bb073248e782bb911e2f2a36fbecc8fdf17d064', 4165), 'README.md': ('utf8', '8e0dada33620552bc920807795e34bf0af495b7a23b2420401b945fc63f0823a', 1218), 'blocks.py': ('utf8', '86f3f92950e6c86c525d48dddf38022dc189898d2ca01c009af410c83b5a19bc', 888), 'export_hybrid.py': ('utf8', 'a6a428ab8e1af86a1beaa350389e3b01abc913b9d3b1053920d7fbbf1613d0c3', 3595), 'finite_audit.py': ('utf8', '80318a809fba28a5a78bf28aab2180fa5164245643f0f67356103093f4d8c896', 2791), 'hybrid_exact.json': ('utf8', 'b8b36babf5ef53000e9e178efbee295de47e91e89e6af3323b63b875937d22c8', 13931), 'hybrid_mirror.py': ('utf8', 'ba80aeef171bfe5ad68b51db5a87d1c28b87d946964fad42babe7522b9a02b65', 3795), 'local_audit.py': ('utf8', '35dbb7511550a90150ac4de2732ecd1d2e2e06722ff9bfb066e233c4f417d6b6', 1807), 'local_census.json': ('utf8', 'f7701b74b0ab05f77dfa9f9b867c1161216ddfb804fd4fefba28ae940e497a98', 580), 'mirror31_inputs.json': ('utf8', '605f58baf3ced700d5578535fc475076bfee5d4f0ecafb68803f9119993dadd5', 1845), 'mirror_hybrids.json': ('utf8', '478dde2f132976bdba7b19dde10c660ce8a378802995d66c01adc65697370bd9', 1769), 'octahedron.py': ('utf8', '164fbf58b789b89074e85a72e219af3e3d34c1424ae51474d8c85c5eeb65a074', 5744), 'octahedron24.json': ('utf8', 'e69be9a581b5b59e300e6e0023f17c27265a72ade5cee6c472ecc9faeb92fe5d', 2338), 'octahedron_tower.json': ('utf8', '030076b6fa575be6ed2efcb4af8367ce8788a8cdd546308216e3b5d9af56f471', 1694), 'perfect_results.json': ('utf8', 'd3c217c7824ec38795e110ad2ac389cdc0dd7b03b4abc10c5a81cae84e83760b', 814), 'perfect_trials.py': ('utf8', '9b3fefea92ec16e8dd5ae02e725900ba5115f0b12c555949e45d1fe202a55114', 2169), 'replay.py': ('utf8', '2f760f5141c9386866dcf06acafc51d2ddb27fa7db0b6308034a2f183ccb0c81', 1069)}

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


# BEGIN MEMBER  CONSTRUCTIONS.md
#|# Octahedral checks and bare-site experiments
#|
#|## A connected family that attains the distance ceiling
#|
#|Use six four-qubit blocks on the vertices of an octahedron. Its eight triangular faces supply eight outer stabilizer rows. At each vertex the four incident faces receive four independent local logical Pauli labels of physical cost two. Choose these labels so two faces anticommute locally precisely when their shared edge belongs to a chosen nine-edge set. This set is the complement of the perfect matching (0,2), (1,4), (3,5), with opposite vertex pairs (0,1), (2,3), (4,5). There is no local anticommutation when two faces share only that vertex. A shared chosen edge supplies a second anticommutation at its other endpoint. All eight rows therefore commute, and each has physical weight six.
#|
#|`octahedron24.json` specifies the physical rows and the local representations. For this particular frame assignment, none of the 255 nonzero products of the outer rows is purely X or purely Z in the chosen virtual Pauli coordinates. This is a mixed stabilizer construction in that basis.
#|
#|The triangle-check adjacency graph contains 24 edges and 14 vertices. Set its 13 tree voltages to zero. Nine independent equations on the 11 remaining edge variables match the two face-to-face paths on each chosen octahedral edge. The replay solves these equations over the rationals, checks the chosen solution is integral, and normalizes one non-tree voltage to 1. Applying the voltages modulo any positive sheet count m gives a connected cyclic cover. Connectivity follows from the zero-voltage spanning tree and the unit cycle. Pauli checks of weight six and the four-label local bases lift to every sheet.
#|
#|A nonempty product of lifted outer rows acts nontrivially on every touched block. At that block the incident local labels are independent. Thus all 8m lifted outer rows are independent and no nonidentity outer stabilizer has support on fewer than three blocks. The two independent inner rows on each block give total physical rank 20m, so N=24m and K=4m. Each one-block Pauli outside the inner stabilizers has nonzero outer syndrome. A logical needs at least two blocks, each costing at least two physical data sites. Conversely the matrix contains a face with two incident groups whose separate unit-syndrome preimages have physical cost two. Choose their copies along one lifted face. Together they have zero syndrome and cannot be a stabilizer because they occupy only two groups. Hence the distance is exactly four at every m.
#|
#|| Sheets | N | K | Physical distance |
#||---:|---:|---:|---:|
#|| 1 | 24 | 4 | 4 |
#|| 2 | 48 | 8 | 4 |
#|| 3 | 72 | 12 | 4 |
#|| 5 | 120 | 20 | 4 |
#|| 11 | 264 | 44 | 4 |
#|| 21 | 504 | 84 | 4 |
#|
#|For each of these six sizes the physical rank, commutation, connectedness and the nontrivial weight-four witness were also checked directly.
#|
#|## Unpacking the octahedron and repacking a perfect code
#|
#|Replace each chosen four-qubit block in the 24-site instance by its two bare logical qubits, keeping the same outer labels. The physical row weights still obey the six-site limit. For each of the 64 subsets the physical syndrome and row-span computation gives the exact distance.
#|
#|| Number of blocks unpacked | d=2 | d=3 | d=4 |
#||---:|---:|---:|---:|
#|| 0 | 0 | 0 | 1 |
#|| 1 | 0 | 6 | 0 |
#|| 2 | 8 | 7 | 0 |
#|| 3 | 19 | 1 | 0 |
#|| 4 | 15 | 0 | 0 |
#|| 5 | 6 | 0 | 0 |
#|| 6 | 1 | 0 | 0 |
#|
#|A second test embeds the five-qubit perfect code and one fixed ancilla into three four-qubit blocks. There are 15 unordered pair partitions of the six virtual sites and ten distinct minimum-Pauli-cost tables up to two-qubit Clifford changes at each block. The replay exhausts all 15,000 combinations. It considers the full stabilizer span and accepts a layout if its physical weight-at-most-six elements generate the code. Exactly 12,960 layouts pass, all with physical distance four. The other 2,040 lack a six-local generating basis. Distances are exact by enumeration of the three logical Pauli cosets and the full stabilizer group. [Laflamme et al., *Perfect Quantum Error Correction Code*](https://arxiv.org/abs/quant-ph/9602019).
#|
#|## An explicit connected hybrid with distance five
#|
#|Starting from two 31-site measured descendants of a 36-qubit mirror code from the prior PHYS-0001 study, we tried inserting intact four-qubit blocks into arbitrary pairs of measured data qubits, retaining the supplied outer generators. A nonzero paired logical label costs at least two, so every original weight-six row must meet a candidate pair at both sites or neither. This leaves only three pairs for the paper-coordinate example and one pair for the alternative-coordinate example. Trying all subsets and all ten local cost patterns exhausts this fixed-generator insertion class.
#|
#|For the paper-coordinate input, three single-pair layouts and one two-pair layout preserve six-local checks. All four have physical distance five. None passes for the alternative input. The two-pair result uses pairs (listed in `PHYS_0001_35_6_5_hybrid.json`) with 27 other sites bare. Its 35 qubits encode six at rate 6/35, or 17.14%. It matches the input distance while using four additional physical sites.
#|
#|The independent physical export checks connectivity, rank 29, all commutators and each check weight. It enumerates every physical Pauli of weight at most two and compares all syndrome collisions modulo the stabilizer span. Any logical of weight at most four would split into two such entries. No collision changes encoded information, and an explicit Pauli of weight five does. The complete physical rows and witness are in the JSON. Independently, the input-level search enumerated all 64 weight-five and 275 weight-six source logical Paulis on the paper-coordinate example and all 58 and 254 respectively on the alternative. The source rows and original qubit indices are included for reproducibility. [Khesin and Lu, mirror-code source](https://arxiv.org/abs/2603.05496).
#|
# END MEMBER
# BEGIN MEMBER  FOUR_BLOCK_BOUND.md
#|# A distance-four ceiling for intact four-qubit inner blocks
#|
#|**Theorem.** Suppose a binary stabilizer code contains XXXX and ZZZZ on each of M disjoint four-qubit blocks. It may also have U bare data qubits. It has some generating presentation of physical weight at most six. Let N=4M+U, K its encoded dimension and d its physical Pauli distance. The extra generators can be general mixed Paulis, enter different logical axes at each block, and be arbitrarily redundant.
#|
#|1. If d≥5, then 20K≤10M+11U. With U=0 this gives K/N≤1/8. Hence when all sites are in intact blocks and K/N≥15%, **d≤4**. The connected weight-six examples below attain four at rate one sixth.
#|2. If d≥7, then 13K≤6M+7U. With U=0 this gives K/N≤3/26.
#|3. For a family with d/log N tending to infinity, 17K≤6M+7U+o(N). In particular physical rate at least 15% requires liminf U/N≥21/110, about 19.09%. This is a necessary condition. Achievability at that bare-site fraction is open here.
#|
#|These conclusions apply to the local four-qubit stabilizer itself, which may be part of a larger stabilizer space. They allow arbitrary cover groups or coupling graphs. Gauge-only inner checks that do not belong to the static stabilizer space fall outside the hypotheses.
#|
#|## Local costs and ranks
#|
#|An intact [[4,2,2]] block represents two virtual qubits. Its normalizer modulo its two stabilizers has 15 nonidentity labels. Nine have minimum physical weight two, and six have minimum weight three. An explicit binary symplectic basis uses X supports 0011 and 0101 and Z supports 0101 and 0011. Taking the smallest of the four representatives of each label proves these counts. A bare site represents one virtual qubit, with all nonzero costs one.
#|
#|For either d≥5 or d≥7 all single-group centralizers are stabilizers, since their representatives cost at most three. Quotient first by the full subspace of onsite stabilizers on each group, discarding its locally fixed logical degrees. This is a local symplectic reduction. If a single-group stabilizer remained after reduction, it could be lifted and cleaned of its fixed onsite coordinates, contradicting maximality of the original onsite space. Let c_i=2 on a packed group and 1 on a bare site, a_i the number of onsite logical degrees removed there, and q_i=c_i−a_i. Put A_p=Σa_i over packed sites, A_b=Σa_i over bare sites, A=A_p+A_b and Q=2M+U−A. Physical representatives of reduced labels minimize over their underlying local cosets. No cost increases. Any nonzero label on packed data costs two or three, and any bare label costs one.
#|
#|Let B be the dimension of the span of all reduced stabilizers supported on at most two groups. Choose its independent basis from those short stabilizers and extend to a basis of the full code using the original rows. Write R=Q−K. Each chosen short stabilizer has physical cost at most six, since any two groups require at most six sites. Its weighted group incidence is at most four. Every other basis row has weighted incidence at most six by the original measured presentation. Here a group incidence costs c_i. Let d_i count incident basis checks at i, D=Σc_i d_i, and E count local incidences of cost three on packed groups. Then
#|```
#|D ≤ 6R−2B,           D+E ≤ 6R.
#|```
#|
#|The symplectic syndrome map from the 2q_i local binary degrees at i to its d_i incident check bits is injective. Otherwise there would be a surviving one-group centralizer. Let F be the weighted size Σ c_i of groups where d_i=2q_i, C=2M+U, and Q_w=Σ c_i q_i. If T=Σ c_i max(d_i−2q_i−1,0), the exact incidence count is
#|```
#|D = 2Q_w+C−F+T,       Q_w=4M+U−2A_p−A_b.
#|```
#|
#|## Unit syndromes and physical distance five
#|
#|On a group counted in F every unit incident syndrome has a unique local Pauli preimage, and these preimages form a basis. For a measured row j, take unit-syndrome preimages from distinct groups, and take their pairwise sums against one chosen reference preimage. If there are l_j eligible preimages, this yields max(l_j−1,0) independent two-group centralizers. All of these pairwise differences over all rows j are independent. In any linear relation among them, their coefficients in the above local bases must vanish separately at every group. The nonreference coefficient in each row therefore vanishes. When these differences all have sufficiently small physical weight to be stabilizers, their total number is at most B. Thus the number of eligible preimages summed over rows is at most R+B.
#|
#|For d≥5 take only packed preimages of physical cost two and all bare ones. A qualifying pair costs at most four. A full-rank two-qubit packed group with h cost-three incidences has at least 4−h−1 eligible dual-basis preimages. This finite local inequality can be verified on the 840 unordered bases of the four-dimensional binary symplectic space. In `local_audit.py`, for every independent four-tuple of nonzero labels, compute the four unique vectors with each unit commutator syndrome. The number of heavy dual vectors never exceeds one plus the number of heavy primal labels. For a reduced one-qubit packed group the two dual preimages are the original two basis labels interchanged. A fully removed group contributes zero. Every full bare group has all 2q_i unit syndromes eligible.
#|
#|Let F_p count unweighted packed groups in F. The number of eligible preimages is at least 2F−2A−F_p−E. Since F_p≤F/2, we have
#|```
#|3F/2 ≤ R+B+2A+E ≤ 10R+2A−3D/2.
#|```
#|The second inequality uses B≤(6R−D)/2 and E≤6R−D. Substitution of D≥2Q_w+C−F gives 20R≥6Q_w+3C−4A. Equivalently,
#|```
#|20K + 4A_p + 10A_b ≤ 10M+11U.
#|```
#|This proves the first bound and the upper distance four at 15% with U=0.
#|
#|## Physical distance seven and the asymptotic bound
#|
#|At d≥7 use all local unit-syndrome preimages, since a pair costs at most six. Then 2F−2A≤R+B. Combining this with the incidence identity gives
#|```
#|13K + 3A_p + 7A_b + 3B + 2T ≤ 6M+7U.                 (1)
#|```
#|Dropping nonnegative terms gives the second finite bound.
#|
#|For the asymptotic step, choose locally independent **commuting** axes whose nonzero syndromes have weight at most two. If f_i is the number missing from a full q_i-element commuting basis, one can choose them so
#|```
#|2 f_i ≤ c_i max(d_i−2q_i−1,0).                        (2)
#|```
#|For q_i=1, the three nonzero local Paulis have total syndrome weight 2d_i. If d_i≤4, at least one syndrome has weight at most two. If d_i≥5, the right side covers even one missing axis. For q_i=2 and d_i=4, the full space contains ten nonzero syndromes of weight at most two. For d_i=5 the image is a hyperplane. If its single parity equation involves s coordinates, the number of nonzero syndromes of weight at most two is (5−s)+binom(5−s,2)+binom(s,2), at least six. A set of six local binary Paulis in four symplectic dimensions cannot all anticommute in pairs, since their off-diagonal all-ones Gram matrix has rank six. Two distinct commuting axes therefore exist. For d_i=6 a length-six binary code of dimension four has a nonzero word of weight at most two, since 16 disjoint radius-one Hamming balls would require 112 points in a 64-point space. Only one axis can be missing. For d_i≥7 both missing axes are allowed in (2). The degree-4,5,6 cases were independently enumerated over multisets of local labels.
#|
#|The local frame yields s≥Q−T/2 independent commuting operators with syndrome weight at most two. If S is the rank-R stabilizer and V is this frame span, its accessible logical dimension is
#|```
#|ell = s − R + dim(S∩V-perp) − dim(S∩V) ≥ K−T/2.
#|```
#|Its total physical frame weight is at most 3Q. Represent each frame element by an edge joining its two flipped stabilizers, using an auxiliary vertex to absorb single or zero syndromes. The frame centralizers are the graph cycles. Delete one pivot edge for each independent stabilizer cycle. The remaining cycle space has dimension ell and all of its nonzero members are logical. Weighted graph systolic bounds then give d≤12Q log₂(1+ell)/ell whenever ell≥2. This is the same graph-frame principle used in the preceding PHYS-0001 study, now applied in the reduced, mixed-Pauli block space with physical frame costs.
#|
#|Equation (1) implies ell≥(17K−6M−7U)/4. A linear positive excess on this expression forces d=O(log N). This gives the limsup statement. At K≥3(4M+U)/20 it requires 84M≤89U+o(N), equivalent to U/N≥21/110−o(1).
#|
#|## Sources and scope
#|
#|The [[4,2,2]] stabilizer is standard. See the [Error Correction Zoo entry](https://errorcorrectionzoo.org/c/stab_4_2_2). The metric graph inequality used in the frame step is stated after equation (2.6) of [Balacheff, Parlier and Sabourau](https://math.uni.lu/parlier/Papers/BPS-Final.pdf). The earlier three-block packing calculation for pure CSS logicals used six physical sites per block. Here the physical blocks have four sites. Mixed logical axes, weighted local representatives, the four-site finite ceiling and the heterogeneous necessary condition are treated directly.
#|
# END MEMBER
# BEGIN MEMBER  PHYS_0001_35_6_5_hybrid.json
#|{
#|  "data": 35,
#|  "encoded": 6,
#|  "distance": 5,
#|  "rank": 29,
#|  "connected": true,
#|  "weight_histogram": {
#|    "4": 4,
#|    "6": 19,
#|    "5": 6
#|  },
#|  "up_to_two_paulis": 5461,
#|  "lower_separation_collisions_stabilizer": 18,
#|  "source": "mirror36_paper_projected",
#|  "original_pairs": [
#|    [
#|      3,
#|      30
#|    ],
#|    [
#|      21,
#|      22
#|    ]
#|  ],
#|  "logical_symplectic_bases": [
#|    [
#|      1,
#|      2,
#|      4,
#|      8
#|    ],
#|    [
#|      1,
#|      2,
#|      4,
#|      8
#|    ]
#|  ],
#|  "physical_check_supports": [
#|    {
#|      "X": [
#|        0,
#|        1,
#|        2,
#|        3
#|      ],
#|      "Z": []
#|    },
#|    {
#|      "X": [],
#|      "Z": [
#|        0,
#|        1,
#|        2,
#|        3
#|      ]
#|    },
#|    {
#|      "X": [
#|        4,
#|        5,
#|        6,
#|        7
#|      ],
#|      "Z": []
#|    },
#|    {
#|      "X": [],
#|      "Z": [
#|        4,
#|        5,
#|        6,
#|        7
#|      ]
#|    },
#|    {
#|      "X": [
#|        19,
#|        21,
#|        25
#|      ],
#|      "Z": [
#|        14,
#|        29,
#|        30
#|      ]
#|    },
#|    {
#|      "X": [
#|        18,
#|        24,
#|        30
#|      ],
#|      "Z": [
#|        15,
#|        25,
#|        30
#|      ]
#|    },
#|    {
#|      "X": [
#|        4,
#|        6,
#|        17,
#|        29
#|      ],
#|      "Z": [
#|        25,
#|        26
#|      ]
#|    },
#|    {
#|      "X": [
#|        4,
#|        5,
#|        16,
#|        28
#|      ],
#|      "Z": [
#|        26,
#|        27
#|      ]
#|    },
#|    {
#|      "X": [
#|        20,
#|        23,
#|        27
#|      ],
#|      "Z": [
#|        12,
#|        27,
#|        28
#|      ]
#|    },
#|    {
#|      "X": [
#|        15,
#|        17,
#|        22
#|      ],
#|      "Z": [
#|        18,
#|        32,
#|        33
#|      ]
#|    },
#|    {
#|      "X": [
#|        14,
#|        16,
#|        21
#|      ],
#|      "Z": [
#|        19,
#|        33,
#|        34
#|      ]
#|    },
#|    {
#|      "X": [
#|        13,
#|        20,
#|        24
#|      ],
#|      "Z": [
#|        0,
#|        1,
#|        34
#|      ]
#|    },
#|    {
#|      "X": [
#|        11,
#|        12,
#|        17
#|      ],
#|      "Z": [
#|        0,
#|        2,
#|        11,
#|        23
#|      ]
#|    },
#|    {
#|      "X": [
#|        8,
#|        14,
#|        19
#|      ],
#|      "Z": [
#|        9,
#|        10,
#|        21
#|      ]
#|    },
#|    {
#|      "X": [
#|        13,
#|        18
#|      ],
#|      "Z": [
#|        0,
#|        2,
#|        10,
#|        22
#|      ]
#|    },
#|    {
#|      "X": [
#|        9,
#|        12,
#|        33
#|      ],
#|      "Z": [
#|        14,
#|        15,
#|        27
#|      ]
#|    },
#|    {
#|      "X": [
#|        11,
#|        15,
#|        31
#|      ],
#|      "Z": [
#|        12,
#|        30
#|      ]
#|    },
#|    {
#|      "X": [
#|        1,
#|        2,
#|        14
#|      ],
#|      "Z": [
#|        12,
#|        13,
#|        25
#|      ]
#|    },
#|    {
#|      "X": [
#|        10,
#|        13,
#|        34
#|      ],
#|      "Z": [
#|        13,
#|        14,
#|        26
#|      ]
#|    },
#|    {
#|      "X": [
#|        0,
#|        2,
#|        8,
#|        28
#|      ],
#|      "Z": [
#|        20,
#|        32
#|      ]
#|    },
#|    {
#|      "X": [
#|        27,
#|        34
#|      ],
#|      "Z": [
#|        16,
#|        20,
#|        33
#|      ]
#|    },
#|    {
#|      "X": [
#|        11,
#|        26,
#|        33
#|      ],
#|      "Z": [
#|        16,
#|        17,
#|        34
#|      ]
#|    },
#|    {
#|      "X": [
#|        0,
#|        1,
#|        25,
#|        32
#|      ],
#|      "Z": [
#|        0,
#|        1,
#|        17,
#|        18
#|      ]
#|    },
#|    {
#|      "X": [
#|        10,
#|        30
#|      ],
#|      "Z": [
#|        18,
#|        19,
#|        31
#|      ]
#|    },
#|    {
#|      "X": [
#|        4,
#|        6,
#|        26,
#|        31
#|      ],
#|      "Z": [
#|        5,
#|        6,
#|        10
#|      ]
#|    },
#|    {
#|      "X": [
#|        0,
#|        2,
#|        4,
#|        5,
#|        25
#|      ],
#|      "Z": [
#|        0,
#|        2,
#|        4,
#|        5,
#|        24
#|      ]
#|    },
#|    {
#|      "X": [
#|        23,
#|        30,
#|        34
#|      ],
#|      "Z": [
#|        11,
#|        21,
#|        24
#|      ]
#|    },
#|    {
#|      "X": [
#|        21,
#|        28,
#|        32
#|      ],
#|      "Z": [
#|        8,
#|        22,
#|        23
#|      ]
#|    },
#|    {
#|      "X": [
#|        24,
#|        27
#|      ],
#|      "Z": [
#|        4,
#|        6,
#|        9,
#|        23
#|      ]
#|    }
#|  ],
#|  "upper_witness": {
#|    "X": [
#|      8,
#|      9,
#|      11,
#|      21,
#|      23
#|    ],
#|    "Z": []
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  README.md
#|# PHYS-0001 and four-qubit inner blocks
#|
#|`FOUR_BLOCK_BOUND.md` proves the exact maximum physical distance four for intact [[4,2,2]] packing at data rate at least 15%, including general mixed-Pauli outer rows. It also proves that superlogarithmic distance at that rate in a hybrid of packed and bare sites requires a limiting bare-site fraction of at least 21/110.
#|
#|`CONSTRUCTIONS.md` describes an infinite connected [[24m,4m,4]] construction, 64 selectively unpacked variants, 15,000 perfect-code layouts and a connected, exact [[35,6,5]] hybrid using 27 bare sites. The hybrid is a finite example. These calculations do not establish square-root distance or a circuit-level threshold.
#|
#|Python 3.10 or newer suffices. All data and scripts are local and use only the standard library. From this directory run:
#|
#|```sh
#|python3 replay.py
#|```
#|
#|The replay rebuilds each JSON, compares every field, and regenerates the six tested tower matrices. To export a new tower member, run `python3 octahedron.py SHEETS` with a positive sheet count. Rows use the binary Pauli convention (X support, Z support); a site listed in both carries Y. The explicit 35-site hybrid includes the per-row support lists and an upper-bound witness.
#|
# END MEMBER
# BEGIN MEMBER  blocks.py
#|"""Four-qubit inner normalizer and its logical symplectic coordinates."""
#|from itertools import product
#|
#|def parity(v):return v.bit_count() & 1
#|
#|def sym(a,b):
#|    return parity(((a&3)&(b>>2))^((a>>2)&(b&3)))
#|
#|def xor(items):
#|    ans=0
#|    for x in items:ans^=x
#|    return ans
#|
#|def rank(forms):
#|    piv={}
#|    for v in forms:
#|        while v:
#|            k=v.bit_length()-1
#|            if k in piv:v^=piv[k]
#|            else:piv[k]=v;break
#|    return len(piv)
#|
#|# Physical x,z bit masks on 4 qubits. Z representatives pair with the X basis.
#|X=(0b0011,0b0101)
#|Z=(0b0101,0b0011)
#|def representative(label):
#|    x=xor(X[i] for i in range(2) if label>>i&1)
#|    z=xor(Z[i] for i in range(2) if label>>(2+i)&1)
#|    return min(((x^(15*a),z^(15*b)) for a,b in product(range(2),repeat=2)),key=lambda v:((v[0]|v[1]).bit_count(),v))
#|
#|def cost(a):
#|    x,z=representative(a)
#|    return (x|z).bit_count()
#|
# END MEMBER
# BEGIN MEMBER  export_hybrid.py
#|"""Export and independently check the connected 35-qubit hybrid code."""
#|from collections import Counter,defaultdict
#|from itertools import combinations
#|from pathlib import Path
#|import json
#|from blocks import xor,representative,parity
#|from finite_audit import binary_basis,outside
#|
#|
#|def export(source,design):
#|    pairs=design['original_site_pairs'];frames=design['symplectic_frames']
#|    bound=set(q for pr in pairs for q in pr);positions=[];at=0
#|    for pair,fr in zip(pairs,frames):positions.append((pair,fr,at));at+=4
#|    for q in source['original_sites']:
#|        if q not in bound:positions.append(([q],None,at));at+=1
#|    n=at;rows=[]
#|    for pair,fr,pos in positions:
#|        if fr is not None:rows.extend([(15<<pos,0),(0,15<<pos)])
#|    def transform(P):
#|        xx=zz=0
#|        for pair,fr,pos in positions:
#|            if fr is None:
#|                a=int(pair[0] in P['X']);b=int(pair[0] in P['Z'])
#|            else:
#|                val=sum(int(q in P[key])<<(2*r+j) for j,q in enumerate(pair) for r,key in enumerate(['X','Z']))
#|                v=xor(fr[i] for i in range(4) if val>>i&1)
#|                a,b=representative(v)
#|            xx|=a<<pos;zz|=b<<pos
#|        return xx,zz
#|    rows.extend(transform(P) for P in source['physical_check_rows'])
#|    w={k:{q for i,q in enumerate(source['original_sites']) if int(hexmask,16)>>i&1}
#|       for k,hexmask in zip(['X','Z'],design['source_logical_witness_xz_hex'])}
#|    return n,rows,transform(w)
#|
#|
#|def audit(n,rows,w):
#|    b=binary_basis(x|(z<<n) for x,z in rows)
#|    assert all(not parity((x&v)^(z&u)) for i,(x,z) in enumerate(rows) for u,v in rows[i+1:])
#|    x,z=w;assert (x|z).bit_count()==5 and all(not parity((x&v)^(z&u)) for u,v in rows) and outside(x|(z<<n),b)
#|    single=[]
#|    for q in range(n):
#|        for a,b1 in [(1,0),(0,1),(1,1)]:
#|            ee=(a<<q)|(b1<<(n+q))
#|            h=sum(((((a<<q)&v)^((b1<<q)&u)).bit_count()%2)<<j for j,(u,v) in enumerate(rows))
#|            single.append((q,ee,h))
#|    buckets={0:0};cases=1;collisions=0
#|    def save(e,h):
#|        nonlocal collisions,cases
#|        cases+=1
#|        if h in buckets:assert not outside(e^buckets[h],b);collisions+=1
#|        else:buckets[h]=e
#|    for q,e,h in single:save(e,h)
#|    for (q,e,h),(r,f,g) in combinations(single,2):
#|        if q!=r:save(e^f,h^g)
#|    # Exact support graph connectedness.
#|    adj=[set() for i in range(n+len(rows))]
#|    for j,(x,z) in enumerate(rows):
#|        for i in range(n):
#|            if (x|z)>>i&1:adj[i].add(n+j);adj[n+j].add(i)
#|    seen={0};left=[0]
#|    while left:
#|        q=left.pop()
#|        for i in adj[q]-seen:seen.add(i);left.append(i)
#|    assert len(seen)==len(adj) and n-len(b)==6
#|    return {'data':n,'encoded':n-len(b),'distance':5,'rank':len(b),'connected':True,
#|            'weight_histogram':dict(Counter((x|z).bit_count() for x,z in rows)),'up_to_two_paulis':cases,'lower_separation_collisions_stabilizer':collisions}
#|
#|
#|def main():
#|    src=json.loads(Path('mirror31_inputs.json').read_text())[0]
#|    des=json.loads(Path('mirror_hybrids.json').read_text())[src['name']]['best_per_pair_count']['2']
#|    n,rows,w=export(src,des)
#|    ans=audit(n,rows,w);assert max(map(int,ans['weight_histogram']))<=6
#|    ans.update(source=src['name'],original_pairs=des['original_site_pairs'],logical_symplectic_bases=des['symplectic_frames'],
#|               physical_check_supports=[{k:[i for i in range(n) if a>>i&1] for k,a in zip(('X','Z'),row)} for row in rows],
#|               upper_witness={k:[i for i in range(n) if a>>i&1] for k,a in zip(('X','Z'),w)})
#|    print(json.dumps(ans,indent=2))
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  finite_audit.py
#|"""Independently find minimum physical Pauli weight for all 64 hybrid variants."""
#|from collections import Counter,defaultdict
#|from itertools import combinations
#|import json
#|from pathlib import Path
#|import blocks
#|
#|
#|def binary_basis(words):
#|    out={}
#|    for w in words:
#|        while w and w.bit_length()-1 in out:w^=out[w.bit_length()-1]
#|        if w:out[w.bit_length()-1]=w
#|    return out
#|
#|
#|def outside(w,b):
#|    while w:
#|        h=w.bit_length()-1
#|        if h not in b:return True
#|        w^=b[h]
#|    return False
#|
#|
#|def physical(code,bare):
#|    rows=[];at=0;pos=[]
#|    for i in range(6):
#|        pos.append(at)
#|        if i in bare:at+=2
#|        else:rows.extend([(15<<at,0),(0,15<<at)]);at+=4
#|    for local in code['outer_labels']:
#|        x=z=0
#|        for i,a in enumerate(local):
#|            if i in bare:A,B=a&3,a>>2
#|            else:A,B=blocks.representative(a)
#|            x|=A<<pos[i];z|=B<<pos[i]
#|        rows.append((x,z))
#|    return at,rows
#|
#|
#|def distance(n,rows):
#|    b=binary_basis(x|(z<<n) for x,z in rows)
#|    assert all(not blocks.parity((x&v)^(z&u)) for i,(x,z) in enumerate(rows) for u,v in rows[i+1:])
#|    assert max((x|z).bit_count() for x,z in rows)<=6
#|    singles=[];doubles=[];pair_index=defaultdict(list);one_index=defaultdict(list)
#|    for i in range(n):
#|        a=1<<i
#|        for w in (a,a<<n,a|(a<<n)):
#|            residual=sum(blocks.parity(((w&((1<<n)-1))&z)^((w>>n)&x))<<j for j,(x,z) in enumerate(rows))
#|            if residual==0 and outside(w,b):return 1,w
#|            singles.append((a,w,residual));one_index[residual].append((a,w))
#|    for (a,v,h),(b1,w,j) in combinations(singles,2):
#|        if a&b1:continue
#|        mask,op,synd=a|b1,v^w,h^j
#|        if not synd and outside(op,b):return 2,op
#|        doubles.append((mask,op,synd));pair_index[synd].append((mask,op))
#|    for mask,op,synd in doubles:
#|        for s,w in one_index.get(synd,[]):
#|            if not (s&mask) and outside(op^w,b):return 3,op^w
#|    for group in pair_index.values():
#|        for (a,x),(b1,z) in combinations(group,2):
#|            if not (a&b1) and outside(x^z,b):return 4,x^z
#|    raise ValueError('no distance through four')
#|
#|
#|def main():
#|    code=json.loads(Path('octahedron24.json').read_text())
#|    cases=[]
#|    for i in range(64):
#|        bare={v for v in range(6) if i>>v&1}
#|        n,rows=physical(code,bare)
#|        rk=blocks.rank([x|(z<<n) for x,z in rows]);assert n-rk==4
#|        d,w=distance(n,rows)
#|        cases.append({'unpacked_block_indices':sorted(bare),'N':n,'K':n-rk,'distance':d,'physical_logical_xz_hex':[hex(w&((1<<n)-1)),hex(w>>n)]})
#|    print(json.dumps({'hybrid_trials':cases,'by_unpacked_count':{str(t):dict(Counter(v['distance'] for v in cases if len(v['unpacked_block_indices'])==t)) for t in range(7)}},indent=2))
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  hybrid_exact.json
#|{
#|  "hybrid_trials": [
#|    {
#|      "unpacked_block_indices": [],
#|      "N": 24,
#|      "K": 4,
#|      "distance": 4,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x3000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0
#|      ],
#|      "N": 22,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0xc00"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1
#|      ],
#|      "N": 22,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x1400",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x300"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2
#|      ],
#|      "N": 22,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x5",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x2",
#|        "0x80"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x5",
#|        "0x80"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x2",
#|        "0x20"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        3
#|      ],
#|      "N": 22,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x2000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        3
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x800"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        3
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x800",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        3
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        3
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x800"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        3
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        3
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x200",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        3
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x80"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        4
#|      ],
#|      "N": 22,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x10005",
#|        "0x0"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        4
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x4002",
#|        "0x0"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        4
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x4010",
#|        "0x4010"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        4
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1002",
#|        "0x0"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        4
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x4000",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        4
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x2",
#|        "0x80"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        4
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1010",
#|        "0x1010"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        4
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x2",
#|        "0x20"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        3,
#|        4
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x2000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        3,
#|        4
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x800"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        3,
#|        4
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x800",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        3,
#|        4
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        3,
#|        4
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1000",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        3,
#|        4
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        3,
#|        4
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x200",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        3,
#|        4
#|      ],
#|      "N": 14,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x80"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        5
#|      ],
#|      "N": 22,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x100000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        5
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x40000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        5
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x40000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x10000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        5
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x40000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x10000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x10000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x4000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        3,
#|        5
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x0",
#|        "0x42000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        3,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x800"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        3,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x800",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        3,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        3,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x0",
#|        "0x10800"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        3,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        3,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x200",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        3,
#|        5
#|      ],
#|      "N": 14,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x80"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        4,
#|        5
#|      ],
#|      "N": 20,
#|      "K": 4,
#|      "distance": 3,
#|      "physical_logical_xz_hex": [
#|        "0x3",
#|        "0x40000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        4,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x10000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        4,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x4010",
#|        "0x4010"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        4,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x4000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        4,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x4000",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        4,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x4000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        4,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1010",
#|        "0x1010"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        4,
#|        5
#|      ],
#|      "N": 14,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x1000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 18,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x0",
#|        "0x12000"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x800"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x800",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 14,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        2,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 16,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1000",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        2,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 14,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x200"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        1,
#|        2,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 14,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x200",
#|        "0x10"
#|      ]
#|    },
#|    {
#|      "unpacked_block_indices": [
#|        0,
#|        1,
#|        2,
#|        3,
#|        4,
#|        5
#|      ],
#|      "N": 12,
#|      "K": 4,
#|      "distance": 2,
#|      "physical_logical_xz_hex": [
#|        "0x1",
#|        "0x80"
#|      ]
#|    }
#|  ],
#|  "by_unpacked_count": {
#|    "0": {
#|      "4": 1
#|    },
#|    "1": {
#|      "3": 6
#|    },
#|    "2": {
#|      "3": 7,
#|      "2": 8
#|    },
#|    "3": {
#|      "2": 19,
#|      "3": 1
#|    },
#|    "4": {
#|      "2": 15
#|    },
#|    "5": {
#|      "2": 6
#|    },
#|    "6": {
#|      "2": 1
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  hybrid_mirror.py
#|"""Try every locally distinct [[4,2,2]] pair insertion compatible with each supplied check presentation."""
#|from collections import defaultdict,Counter
#|from itertools import combinations,product
#|import json
#|from pathlib import Path
#|from blocks import parity,rank
#|from perfect_trials import local_frames
#|from finite_audit import binary_basis,outside
#|
#|
#|def words_upto_six(n,rows):
#|    b=binary_basis(a|(z<<n) for a,z in rows);assert len(b)==n-6
#|    singles=[]
#|    for q in range(n):
#|        u=1<<q
#|        for v in [u,u<<n,u|(u<<n)]:
#|            h=sum(parity((v&z)^((v>>n)&x))<<j for j,(x,z) in enumerate(rows))
#|            singles.append((u,v,h))
#|    groups=[defaultdict(list) for _ in range(4)]
#|    for r in (1,2,3):
#|        for tup in combinations(singles,r):
#|            sites=0;word=0;h=0
#|            for q,v,ss in tup:sites|=q;word^=v;h^=ss
#|            if sites.bit_count()==r:groups[r][h].append((sites,word))
#|    ret={}
#|    for k in range(1,7):
#|        if k<2:found={v for q,v in groups[1].get(0,[]) if outside(v,b)}
#|        else:
#|            a=k//2;c=k-a;found=set()
#|            for h,items in groups[a].items():
#|                for q,v in items:
#|                    for t,w in groups[c].get(h,[]):
#|                        if q&t or (a==c and q>=t):continue
#|                        if outside(v^w,b):found.add(v^w)
#|        ret[k]=sorted(found)
#|    assert all(not ret[k] for k in range(1,5)) and ret[5]
#|    return ret
#|
#|
#|def main():
#|    src=json.loads(Path('mirror31_inputs.json').read_text());frames=local_frames();out={}
#|    for code in src:
#|        sites=code['original_sites'];n=len(sites);idx={q:i for i,q in enumerate(sites)}
#|        mat=[tuple(sum(1<<idx[q] for q in o[k]) for k in ('X','Z')) for o in code['physical_check_rows']]
#|        rows=[x|(z<<n) for x,z in mat];alll=words_upto_six(n,mat)
#|        def wgt(w):return ((w&((1<<n)-1))|(w>>n)).bit_count()
#|        def block(w,pair):
#|            return sum(((w>>(n*r+i))&1)<<(2*r+j) for j,i in enumerate(pair) for r in (0,1))
#|        # A weight-six row cannot grow, even before testing which local frame is used.
#|        pairs=[pair for pair in combinations(range(n),2) if all(wgt(w)!=6 or ((block(w,pair)&3)|(block(w,pair)>>2)).bit_count()!=1 for w in rows)]
#|        union=sorted({v for k in (5,6) for v in alll[k]})
#|        table={};best={};kept=Counter();bad=0
#|        for choices in product(range(-1,10),repeat=len(pairs)):
#|            active=[(pair,j) for pair,j in zip(pairs,choices) if j>=0]
#|            if not active:continue
#|            if len({x for pair,j in active for x in pair})!=2*len(active):continue
#|            def physicalweight(w):
#|                val=wgt(w)
#|                for pair,j in active:
#|                    a=block(w,pair)
#|                    val+=frames[j][0][a]-((a&3)|(a>>2)).bit_count()
#|                return val
#|            if any(physicalweight(w)>6 for w in rows):bad+=1;continue
#|            dw,w=min((physicalweight(w),w) for w in union)
#|            assert dw<=7
#|            p=len(active);kept[p,dw]+=1
#|            if p not in best or dw>best[p]['d']:
#|                best[p]={'original_site_pairs':[[sites[i] for i in pair] for pair,_ in active],
#|                         'symplectic_frames':[frames[j][1] for _,j in active],'n':n+2*p,'k':6,'d':dw,
#|                         'source_logical_witness_xz_hex':[hex(w&((1<<n)-1)),hex(w>>n)]}
#|        out[code['name']]={'all_logicals_by_weight':{k:len(v) for k,v in alll.items()},
#|                          'saturated_row_compatible_pairs':[[sites[i] for i in pair] for pair in pairs],
#|                          'passed_by_pair_count_and_distance':{str(j):v for j,v in sorted(kept.items())},'failing_due_to_check_weight':bad,
#|                          'best_per_pair_count':best}
#|    print(json.dumps(out,indent=2))
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  local_audit.py
#|"""Enumerate local logical Pauli costs, near-full syndrome axes and weighted dual bases."""
#|from collections import Counter
#|from itertools import combinations,combinations_with_replacement
#|import json
#|from blocks import sym,cost,rank
#|
#|def cheap_frame(rows):
#|    good=[a for a in range(1,16) if sum(sym(a,b) for b in rows)<=2]
#|    if any(not sym(a,b) for a,b in combinations(good,2)):return 2
#|    return int(bool(good))
#|
#|def main():
#|    local=Counter(map(cost,range(1,16)));assert local=={2:9,3:6}
#|    dual=Counter()
#|    for rows in combinations(range(1,16),4):
#|        if rank(rows)<4:continue
#|        duals=[next(v for v in range(1,16) if tuple(sym(v,u) for u in rows)==tuple(int(i==j) for j in range(4))) for i in range(4)]
#|        h=sum(cost(v)==3 for v in rows);g=sum(cost(v)==3 for v in duals)
#|        assert g<=h+1
#|        dual[h,g]+=1
#|    reduced=Counter()
#|    for a in range(1,16):
#|        rest=[min(cost(v),cost(v^a)) for v in range(1,16) if v!=a and sym(a,v)==0 and v<(v^a)]
#|        assert sorted(rest) in ([2,2,2],[2,2,3])
#|        reduced[tuple(sorted(rest))]+=1
#|    minima={};casecounts={}
#|    for d in (4,5,6):
#|        found=[]
#|        for rows in combinations_with_replacement(range(1,16),d):
#|            if rank(rows)==4:found.append(cheap_frame(rows))
#|        minima[d]=min(found);casecounts[d]=len(found)
#|    assert minima=={4:2,5:2,6:1}
#|    print(json.dumps({'local_costs':dict(local),'ordered_independent_duals_up_to_permutation':sum(dual.values()),
#|                      'heavy_primal_by_heavy_dual':{str(k):v for k,v in sorted(dual.items())},
#|                      'one_fixed_logical_coset_costs':{str(k):v for k,v in sorted(reduced.items())},
#|                      'local_full_rank_multisets':casecounts,'minimum_commuting_cheap_axes':minima},indent=2))
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  local_census.json
#|{
#|  "local_costs": {
#|    "2": 9,
#|    "3": 6
#|  },
#|  "ordered_independent_duals_up_to_permutation": 840,
#|  "heavy_primal_by_heavy_dual": {
#|    "(0, 0)": 45,
#|    "(0, 1)": 36,
#|    "(1, 0)": 36,
#|    "(1, 1)": 192,
#|    "(1, 2)": 72,
#|    "(2, 1)": 72,
#|    "(2, 2)": 234,
#|    "(2, 3)": 36,
#|    "(3, 2)": 36,
#|    "(3, 3)": 72,
#|    "(4, 4)": 9
#|  },
#|  "one_fixed_logical_coset_costs": {
#|    "(2, 2, 2)": 6,
#|    "(2, 2, 3)": 9
#|  },
#|  "local_full_rank_multisets": {
#|    "4": 840,
#|    "5": 6048,
#|    "6": 26740
#|  },
#|  "minimum_commuting_cheap_axes": {
#|    "4": 2,
#|    "5": 2,
#|    "6": 1
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  mirror31_inputs.json
#|[{"name":"mirror36_paper_projected","n":31,"k":6,"d":5,"original_sites":[0,1,2,3,4,7,8,9,10,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,33,34,35],"physical_check_rows":[{"X":[15,18,24],"Z":[9,28,29]},{"X":[14,23,29],"Z":[10,24,29]},{"X":[13,22,28],"Z":[24,25]},{"X":[12,21,27],"Z":[25,26]},{"X":[17,20,26],"Z":[7,26,27]},{"X":[10,13,19],"Z":[14,33,34]},{"X":[9,12,18],"Z":[15,34,35]},{"X":[8,17,23],"Z":[30,35]},{"X":[4,7,13],"Z":[3,4,20]},{"X":[0,9,15],"Z":[1,2,18]},{"X":[8,14],"Z":[2,3,19]},{"X":[1,7,34],"Z":[9,10,26]},{"X":[4,10,31],"Z":[7,29]},{"X":[3,9,30],"Z":[7,8,24]},{"X":[2,8,35],"Z":[8,9,25]},{"X":[0,27,30],"Z":[17,33]},{"X":[26,35],"Z":[12,17,34]},{"X":[4,25,34],"Z":[12,13,35]},{"X":[3,24,33],"Z":[13,14,30]},{"X":[2,29],"Z":[14,15,31]},{"X":[22,25,31],"Z":[2,21,22]},{"X":[21,24,30],"Z":[3,22,23]},{"X":[20,29,35],"Z":[4,18,23]},{"X":[18,27,33],"Z":[0,19,20]},{"X":[23,26],"Z":[1,20,21]}]},{"name":"mirror36_alternative_projected","n":31,"k":6,"d":5,"original_sites":[0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,17,18,19,21,22,23,24,25,26,29,30,31,32,33,34,35],"physical_check_rows":[{"X":[0,10,17],"Z":[1,2,21]},{"X":[4,8,15],"Z":[3,4,23]},{"X":[3,7,14],"Z":[4,5,18]},{"X":[2,6,13],"Z":[0,5,19]},{"X":[5,6,31],"Z":[6,7,26]},{"X":[4,11,30],"Z":[7,8]},{"X":[3,10,35],"Z":[8]},{"X":[1,8,33],"Z":[10,11,24]},{"X":[0,7,32],"Z":[6,11,25]},{"X":[0,25,35],"Z":[12,13,32]},{"X":[5,24,34],"Z":[13,14,33]},{"X":[4,29,33],"Z":[14,15,34]},{"X":[1,26,30],"Z":[12,17,31]},{"X":[19,29,30],"Z":[2,18,19]},{"X":[22,26,33],"Z":[5,21,22]},{"X":[21,25,32],"Z":[0,22,23]},{"X":[24,31],"Z":[1,18,23]},{"X":[13,23,24],"Z":[8,24,25]},{"X":[12,22,29],"Z":[25,26]},{"X":[15,19,26],"Z":[6,29]},{"X":[14,18,25],"Z":[7,24,29]},{"X":[7,17,18],"Z":[14,30,31]},{"X":[6,23],"Z":[15,31,32]},{"X":[10,14,21],"Z":[17,33,34]},{"X":[8,12,19],"Z":[13,30,35]}]}]
#|
# END MEMBER
# BEGIN MEMBER  mirror_hybrids.json
#|{
#|  "mirror36_paper_projected": {
#|    "all_logicals_by_weight": {
#|      "1": 0,
#|      "2": 0,
#|      "3": 0,
#|      "4": 0,
#|      "5": 64,
#|      "6": 275
#|    },
#|    "saturated_row_compatible_pairs": [
#|      [
#|        3,
#|        30
#|      ],
#|      [
#|        17,
#|        31
#|      ],
#|      [
#|        21,
#|        22
#|      ]
#|    ],
#|    "passed_by_pair_count_and_distance": {
#|      "(1, 5)": 3,
#|      "(2, 5)": 1
#|    },
#|    "failing_due_to_check_weight": 1326,
#|    "best_per_pair_count": {
#|      "1": {
#|        "original_site_pairs": [
#|          [
#|            21,
#|            22
#|          ]
#|        ],
#|        "symplectic_frames": [
#|          [
#|            1,
#|            2,
#|            4,
#|            8
#|          ]
#|        ],
#|        "n": 33,
#|        "k": 6,
#|        "d": 5,
#|        "source_logical_witness_xz_hex": [
#|          "0x14013",
#|          "0x0"
#|        ]
#|      },
#|      "2": {
#|        "original_site_pairs": [
#|          [
#|            3,
#|            30
#|          ],
#|          [
#|            21,
#|            22
#|          ]
#|        ],
#|        "symplectic_frames": [
#|          [
#|            1,
#|            2,
#|            4,
#|            8
#|          ],
#|          [
#|            1,
#|            2,
#|            4,
#|            8
#|          ]
#|        ],
#|        "n": 35,
#|        "k": 6,
#|        "d": 5,
#|        "source_logical_witness_xz_hex": [
#|          "0x14013",
#|          "0x0"
#|        ]
#|      }
#|    }
#|  },
#|  "mirror36_alternative_projected": {
#|    "all_logicals_by_weight": {
#|      "1": 0,
#|      "2": 0,
#|      "3": 0,
#|      "4": 0,
#|      "5": 58,
#|      "6": 254
#|    },
#|    "saturated_row_compatible_pairs": [
#|      [
#|        22,
#|        23
#|      ]
#|    ],
#|    "passed_by_pair_count_and_distance": {},
#|    "failing_due_to_check_weight": 10,
#|    "best_per_pair_count": {}
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  octahedron.py
#|"""A connected voltage family of mixed checks on octahedral arrays of four-qubit blocks."""
#|from collections import deque,Counter
#|from fractions import Fraction
#|from itertools import combinations,permutations,product
#|import argparse,json,random
#|from pathlib import Path
#|from blocks import sym,cost,rank,parity,representative,xor
#|
#|
#|def type_graph():
#|    # Faces of the octahedron choose exactly one vertex from each opposite pair.
#|    faces=[tuple(2*j+b for j,b in enumerate(bits)) for bits in product(range(2),repeat=3)]
#|    removed={frozenset(x) for x in [(0,2),(1,4),(3,5)]}
#|    data=[sorted(i for i,F in enumerate(faces) if v in F) for v in range(6)]
#|    grams=[]
#|    for v in range(6):
#|        want=[]
#|        for i,j in combinations(data[v],2):
#|            both=set(faces[i])&set(faces[j])
#|            want.append(int(len(both)==2 and frozenset(both) not in removed))
#|        grams.append(tuple(want))
#|    light=[a for a in range(1,16) if cost(a)==2]
#|    forms={}
#|    for basis in permutations(light,4):
#|        if rank(basis)!=4:continue
#|        key=tuple(sym(a,b) for a,b in combinations(basis,2))
#|        forms.setdefault(key,[]).append(basis)
#|    # Each candidate frame is light. Select a presentation whose outer stabilizer
#|    # span contains no globally pure X or globally pure Z Pauli in this basis.
#|    rng=random.Random(52423)
#|    for trial in range(1000):
#|        local=[rng.choice(forms[key]) for key in grams]
#|        lx=[dict(zip(data[v],local[v])) for v in range(6)]
#|        words=[[lx[v].get(i,0) for v in range(6)] for i in range(8)]
#|        all_paulis=[[xor(words[i][v] for i in range(8) if a>>i&1) for v in range(6)] for a in range(1,256)]
#|        if all(any(v&3 for v in W) and any(v>>2 for v in W) for W in all_paulis):
#|            return faces,removed,words,trial
#|    raise ArithmeticError('no mixed set found')
#|
#|
#|def integral_twist(faces,removed):
#|    links=[(i,v) for i,F in enumerate(faces) for v in F]
#|    # Gauge a spanning tree of the bipartite face/vertex graph to zero.
#|    seen={('f',0)};queue=deque(seen);tree=set()
#|    while queue:
#|        kind,u=queue.popleft()
#|        for i,v in links:
#|            a,b=('f',i),('v',v)
#|            if (kind,u)==a:other=b
#|            elif (kind,u)==b:other=a
#|            else:continue
#|            if other not in seen:seen.add(other);tree.add((i,v));queue.append(other)
#|    free=[e for e in links if e not in tree];mat=[]
#|    for i,j in combinations(range(8),2):
#|        inter=sorted(set(faces[i])&set(faces[j]))
#|        if len(inter)!=2 or frozenset(inter) in removed:continue
#|        u,v=inter
#|        row={(i,u):1,(j,u):-1,(i,v):-1,(j,v):1}
#|        mat.append([Fraction(row.get(e,0)) for e in free])
#|    piv=[];k=0
#|    for j in range(len(free)):
#|        h=next((i for i in range(k,len(mat)) if mat[i][j]),None)
#|        if h is None:continue
#|        mat[k],mat[h]=mat[h],mat[k]
#|        c=mat[k][j];mat[k]=[x/c for x in mat[k]]
#|        for i in range(len(mat)):
#|            if i!=k and mat[i][j]:
#|                c=mat[i][j];mat[i]=[a-c*b for a,b in zip(mat[i],mat[k])]
#|        piv.append(j);k+=1
#|    j=next(j for j in range(len(free)) if j not in piv)
#|    x=[Fraction(0)]*len(free);x[j]=1
#|    for i,u in enumerate(piv):x[u]=-mat[i][j]
#|    assert all(y.denominator==1 for y in x)
#|    out=dict.fromkeys(links,0);out.update({e:int(y) for e,y in zip(free,x)})
#|    assert out[free[j]]==1
#|    return out,len(free)-len(piv)
#|
#|
#|def construct(sheets):
#|    faces,removed,labels,trial=type_graph()
#|    twist,dim=integral_twist(faces,removed)
#|    m=sheets;groups=6*m;n=4*groups;rows=[]
#|    for v in range(groups):
#|        rows.extend([(15<<(4*v),0),(0,15<<(4*v))])
#|    for j,F in enumerate(faces):
#|        for b in range(m):
#|            x=z=0
#|            for v in F:
#|                q=v*m+(b+twist[j,v])%m
#|                a,c=representative(labels[j][v]);x|=a<<(4*q);z|=c<<(4*q)
#|            rows.append((x,z))
#|    assert all((a|b).bit_count() in (4,6) for a,b in rows)
#|    assert all(not parity((a&d)^(b&c)) for i,(a,b) in enumerate(rows) for c,d in rows[i+1:])
#|    r=rank([a|(b<<n) for a,b in rows]);assert r==20*m
#|    # A pair of light preimages of one unit syndrome gives a four-site logical.
#|    for j,F in enumerate(faces):
#|        light=[]
#|        for v in F:
#|            val=next(a for a in range(1,16) if all(sym(a,labels[k][v])==(k==j) for k in range(8) if labels[k][v]))
#|            if cost(val)==2:light.append((v,val))
#|        if len(light)>=2:break
#|    else:raise ValueError('no light witness')
#|    x=z=0
#|    for v,val in light[:2]:
#|        q=v*m+(twist[j,v]%m)
#|        a,c=representative(val);x|=a<<(4*q);z|=c<<(4*q)
#|    assert (x|z).bit_count()==4 and all(not parity((x&b)^(z&a)) for a,b in rows)
#|    assert rank([a|(b<<n) for a,b in rows]+[x|(z<<n)])==r+1
#|    # Check physical incidence connectivity in each finite matrix.
#|    adj=[set() for _ in range(n+len(rows))]
#|    for i,(a,b) in enumerate(rows):
#|        for q in range(n):
#|            if (a|b)>>q&1:adj[q].add(n+i);adj[n+i].add(q)
#|    seen={0};stack=[0]
#|    while stack:
#|        k=stack.pop()
#|        for a in adj[k]-seen:seen.add(a);stack.append(a)
#|    assert len(seen)==len(adj)
#|    return {'physical':n,'logical':n-r,'distance':4,'row_weights':dict(Counter((a|b).bit_count() for a,b in rows)),
#|            'mixed_outer_presentation_trial':trial,'square_complex_integer_rank':dim,
#|            'outer_labels':labels,'voltage_by_face':[[twist[j,v] for v in f] for j,f in enumerate(faces)],
#|            'face_vertices':faces,'rows_XZ_hex':[[hex(a),hex(b)] for a,b in rows],
#|            'weight_four_witness_hex':[hex(x),hex(z)]}
#|
#|
#|if __name__=='__main__':
#|    a=argparse.ArgumentParser();a.add_argument('sheets',type=int,nargs='?',default=1);p=a.parse_args()
#|    print(json.dumps(construct(p.sheets),indent=2))
#|
# END MEMBER
# BEGIN MEMBER  octahedron24.json
#|{
#|  "physical": 24,
#|  "logical": 4,
#|  "distance": 4,
#|  "row_weights": {
#|    "4": 12,
#|    "6": 8
#|  },
#|  "mixed_outer_presentation_trial": 3,
#|  "square_complex_integer_rank": 2,
#|  "outer_labels": [
#|    [
#|      9,
#|      0,
#|      15,
#|      0,
#|      15,
#|      0
#|    ],
#|    [
#|      1,
#|      0,
#|      9,
#|      0,
#|      0,
#|      12
#|    ],
#|    [
#|      3,
#|      0,
#|      0,
#|      4,
#|      2,
#|      0
#|    ],
#|    [
#|      6,
#|      0,
#|      0,
#|      3,
#|      0,
#|      1
#|    ],
#|    [
#|      0,
#|      12,
#|      1,
#|      0,
#|      1,
#|      0
#|    ],
#|    [
#|      0,
#|      2,
#|      12,
#|      0,
#|      0,
#|      2
#|    ],
#|    [
#|      0,
#|      4,
#|      0,
#|      1,
#|      9,
#|      0
#|    ],
#|    [
#|      0,
#|      15,
#|      0,
#|      12,
#|      0,
#|      8
#|    ]
#|  ],
#|  "voltage_by_face": [
#|    [
#|      0,
#|      0,
#|      0
#|    ],
#|    [
#|      0,
#|      1,
#|      0
#|    ],
#|    [
#|      0,
#|      0,
#|      0
#|    ],
#|    [
#|      0,
#|      0,
#|      0
#|    ],
#|    [
#|      0,
#|      0,
#|      0
#|    ],
#|    [
#|      0,
#|      0,
#|      -1
#|    ],
#|    [
#|      1,
#|      0,
#|      0
#|    ],
#|    [
#|      1,
#|      0,
#|      0
#|    ]
#|  ],
#|  "face_vertices": [
#|    [
#|      0,
#|      2,
#|      4
#|    ],
#|    [
#|      0,
#|      2,
#|      5
#|    ],
#|    [
#|      0,
#|      3,
#|      4
#|    ],
#|    [
#|      0,
#|      3,
#|      5
#|    ],
#|    [
#|      1,
#|      2,
#|      4
#|    ],
#|    [
#|      1,
#|      2,
#|      5
#|    ],
#|    [
#|      1,
#|      3,
#|      4
#|    ],
#|    [
#|      1,
#|      3,
#|      5
#|    ]
#|  ],
#|  "rows_XZ_hex": [
#|    [
#|      "0xf",
#|      "0x0"
#|    ],
#|    [
#|      "0x0",
#|      "0xf"
#|    ],
#|    [
#|      "0xf0",
#|      "0x0"
#|    ],
#|    [
#|      "0x0",
#|      "0xf0"
#|    ],
#|    [
#|      "0xf00",
#|      "0x0"
#|    ],
#|    [
#|      "0x0",
#|      "0xf00"
#|    ],
#|    [
#|      "0xf000",
#|      "0x0"
#|    ],
#|    [
#|      "0x0",
#|      "0xf000"
#|    ],
#|    [
#|      "0xf0000",
#|      "0x0"
#|    ],
#|    [
#|      "0x0",
#|      "0xf0000"
#|    ],
#|    [
#|      "0xf00000",
#|      "0x0"
#|    ],
#|    [
#|      "0x0",
#|      "0xf00000"
#|    ],
#|    [
#|      "0x60603",
#|      "0x60603"
#|    ],
#|    [
#|      "0x303",
#|      "0x600300"
#|    ],
#|    [
#|      "0x50006",
#|      "0x5000"
#|    ],
#|    [
#|      "0x306005",
#|      "0x5"
#|    ],
#|    [
#|      "0x30300",
#|      "0x60"
#|    ],
#|    [
#|      "0x500050",
#|      "0x600"
#|    ],
#|    [
#|      "0x33000",
#|      "0x30050"
#|    ],
#|    [
#|      "0x60",
#|      "0x306060"
#|    ]
#|  ],
#|  "weight_four_witness_hex": [
#|    "0x5",
#|    "0x300"
#|  ]
#|}
#|
# END MEMBER
# BEGIN MEMBER  octahedron_tower.json
#|[
#|  {
#|    "physical": 24,
#|    "logical": 4,
#|    "distance": 4,
#|    "row_weights": {
#|      "4": 12,
#|      "6": 8
#|    },
#|    "mixed_outer_presentation_trial": 3,
#|    "square_complex_integer_rank": 2,
#|    "weight_four_witness_hex": [
#|      "0x5",
#|      "0x300"
#|    ]
#|  },
#|  {
#|    "physical": 48,
#|    "logical": 8,
#|    "distance": 4,
#|    "row_weights": {
#|      "4": 24,
#|      "6": 16
#|    },
#|    "mixed_outer_presentation_trial": 3,
#|    "square_complex_integer_rank": 2,
#|    "weight_four_witness_hex": [
#|      "0x5",
#|      "0x30000"
#|    ]
#|  },
#|  {
#|    "physical": 72,
#|    "logical": 12,
#|    "distance": 4,
#|    "row_weights": {
#|      "4": 36,
#|      "6": 24
#|    },
#|    "mixed_outer_presentation_trial": 3,
#|    "square_complex_integer_rank": 2,
#|    "weight_four_witness_hex": [
#|      "0x5",
#|      "0x3000000"
#|    ]
#|  },
#|  {
#|    "physical": 120,
#|    "logical": 20,
#|    "distance": 4,
#|    "row_weights": {
#|      "4": 60,
#|      "6": 40
#|    },
#|    "mixed_outer_presentation_trial": 3,
#|    "square_complex_integer_rank": 2,
#|    "weight_four_witness_hex": [
#|      "0x5",
#|      "0x30000000000"
#|    ]
#|  },
#|  {
#|    "physical": 264,
#|    "logical": 44,
#|    "distance": 4,
#|    "row_weights": {
#|      "4": 132,
#|      "6": 88
#|    },
#|    "mixed_outer_presentation_trial": 3,
#|    "square_complex_integer_rank": 2,
#|    "weight_four_witness_hex": [
#|      "0x5",
#|      "0x30000000000000000000000"
#|    ]
#|  },
#|  {
#|    "physical": 504,
#|    "logical": 84,
#|    "distance": 4,
#|    "row_weights": {
#|      "4": 252,
#|      "6": 168
#|    },
#|    "mixed_outer_presentation_trial": 3,
#|    "square_complex_integer_rank": 2,
#|    "weight_four_witness_hex": [
#|      "0x5",
#|      "0x3000000000000000000000000000000000000000000"
#|    ]
#|  }
#|]
#|
# END MEMBER
# BEGIN MEMBER  perfect_results.json
#|{
#|  "tested_presentations": 15000,
#|  "histogram": {
#|    "4": 12960,
#|    "incomplete_span": 2040
#|  },
#|  "examples": {
#|    "4": {
#|      "pairing": [
#|        [
#|          0,
#|          1
#|        ],
#|        [
#|          2,
#|          3
#|        ],
#|        [
#|          4,
#|          5
#|        ]
#|      ],
#|      "local_symplectic_bases": [
#|        [
#|          1,
#|          2,
#|          4,
#|          8
#|        ],
#|        [
#|          1,
#|          2,
#|          4,
#|          8
#|        ],
#|        [
#|          1,
#|          2,
#|          4,
#|          8
#|        ]
#|      ],
#|      "all_short_outer_indices": [
#|        0,
#|        1,
#|        2,
#|        4,
#|        5,
#|        8,
#|        9,
#|        12,
#|        13,
#|        15,
#|        16,
#|        17,
#|        18,
#|        20,
#|        21,
#|        24,
#|        25,
#|        31
#|      ]
#|    }
#|  }
#|}
#|
# END MEMBER
# BEGIN MEMBER  perfect_trials.py
#|"""Exhaust one 5-qubit perfect code plus a fixed qubit inside three four-qubit blocks."""
#|from itertools import permutations,product,combinations
#|from collections import Counter
#|import json
#|from blocks import cost,sym,rank,xor
#|
#|
#|def local_frames():
#|    representatives={}
#|    for a,b,c,d in permutations(range(1,16),4):
#|        if any((sym(a,b),sym(c,d),sym(a,d),sym(b,c))) or not sym(a,c) or not sym(b,d):continue
#|        chart=tuple(xor([v for i,v in enumerate((a,b,c,d)) if mask>>i&1]) for mask in range(16))
#|        costs=tuple(map(cost,chart))
#|        representatives.setdefault(costs,[a,b,c,d])
#|    assert len(representatives)==10
#|    return list(representatives.items())
#|
#|
#|def pairings(rest):
#|    if not rest:yield [];return
#|    for j in rest[1:]:
#|        for tail in pairings([k for k in rest if k not in (rest[0],j)]):
#|            yield [(rest[0],j)]+tail
#|
#|
#|def one(x):
#|    return sum((c in 'XY')<<i for i,c in enumerate(x)) | sum((c in 'ZY')<<(6+i) for i,c in enumerate(x))
#|
#|
#|def local(w,part):
#|    return tuple(sum(((w>>(a+6*r))&1)<<(p+2*r) for p,a in enumerate(pair) for r in range(2)) for pair in part)
#|
#|
#|def main():
#|    fs=local_frames();rows=list(map(one,['XZZXII','IXZZXI','XIXZZI','ZXIXZI','IIIIIZ']))
#|    st=[xor(rows[i] for i in range(5) if t>>i&1) for t in range(32)]
#|    xx,zz=one('XXXXXI'),one('ZZZZZI')
#|    logical=[v^s for v in (xx,zz,xx^zz) for s in st]
#|    tally=Counter();best={};num=0
#|    for part in pairings(list(range(6))):
#|        ss=[local(v,part) for v in st];ls=[local(v,part) for v in logical]
#|        for c0,c1,c2 in product(fs,repeat=3):
#|            num+=1;a,b,c=c0[0],c1[0],c2[0]
#|            short=[i for i,(u,v,w) in enumerate(ss) if a[u]+b[v]+c[w]<=6]
#|            if rank(short)!=5:
#|                tally['incomplete_span']+=1;continue
#|            distance=min(a[u]+b[v]+c[w] for u,v,w in ls);tally[distance]+=1
#|            if distance not in best:
#|                best[distance]={'pairing':part,'local_symplectic_bases':[c0[1],c1[1],c2[1]],'all_short_outer_indices':short}
#|    assert num==15000
#|    print(json.dumps({'tested_presentations':num,'histogram':dict(tally),'examples':best},indent=2))
#|if __name__=='__main__':main()
#|
# END MEMBER
# BEGIN MEMBER  replay.py
#|"""Reproduce every finite certificate in this directory, including all 15,000 perfect-code layouts."""
#|import json
#|from pathlib import Path
#|import subprocess
#|import sys
#|from octahedron import construct
#|
#|def main():
#|    root=Path(__file__).resolve().parent
#|    for program,output in [('local_audit.py','local_census.json'),('octahedron.py','octahedron24.json'),
#|                           ('finite_audit.py','hybrid_exact.json'),('perfect_trials.py','perfect_results.json'),
#|                           ('hybrid_mirror.py','mirror_hybrids.json'),('export_hybrid.py','PHYS_0001_35_6_5_hybrid.json')]:
#|        raw=subprocess.check_output([sys.executable,str(root/program)],cwd=root,text=True)
#|        assert json.loads(raw)==json.loads((root/output).read_text())
#|        print(output,'matched')
#|    rec=json.loads((root/'octahedron_tower.json').read_text())
#|    for row,m in zip(rec,[1,2,3,5,11,21]):
#|        c=construct(m)
#|        assert json.loads(json.dumps({k:c[k] for k in row}))==row
#|    print('six physical octahedral covers matched')
#|if __name__=='__main__':main()
#|
# END MEMBER
