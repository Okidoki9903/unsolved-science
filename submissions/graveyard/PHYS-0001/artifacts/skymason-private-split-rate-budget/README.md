# PHYS-0001: Qubit budget for private weight-six splitting

This is a bounded Graveyard screening study, not a distance or threshold submission. It tests whether the 15% encoding rate can survive a common splitting strategy. It does not rule out shared ancillas, changed encodings, a different code family, or all methods in the broader weight-reduction literature. Distances in the input code labels identify the source instances; we did not recompute those distances.

## A basis-aware budget for private splitting after the product

For an input [[n,k]], retaining k at rate at least 3/20 allows at most floor(20k/3) - n added data qubits. A private tree replaces one generator of weight w with t smaller checks and t-1 new data qubits, used only by that tree among split generators. Counting incidences in those t checks gives 6t >= w+2(t-1). Thus the private tree costs at least max(0,ceil((w-6)/4)) added qubits. Needed extensions in opposite-sector checks may increase overhead. This counts data qubits in the resulting code, not measurement ancillas.

Let rX and rZ be the ranks of the input CSS stabilizer spaces. Let lX and lZ be the ranks of the spans of their vectors of weight at most six. Whatever CSS generating sets are chosen, at least (rX-lX)+(rZ-lZ) original generators must be heavier than six. With distinct private trees, each requires at least one new data qubit. A certified upper bound on each light span rank is sufficient to exclude a rate target. This bound is independent of which CSS generator basis is chosen; it does not apply to earlier transformations changing the stabilizer spaces or to shared trees.

### Exact verification from two disjoint information sets

An information set is a list of r coordinates on which a rank-r sector row space projects bijectively. The script constructs and verifies two disjoint sets for each sector and expresses that row space in systematic form separately for each set. A binary vector of total weight at most six must project to weight at most three in at least one of these disjoint sets. We enumerate all systematic coefficient vectors of weight at most three in both representations, rebuild the full vector and check Hamming weight. If the two searches both find zero, the entire space has no nonzero stabilizer of weight at most six, not only the particular rows provided. If a search has hits, their total count, even with duplicates, is an upper bound on the light span rank. The archived output records each coordinate set, exact combination counts, and hits. Failure to find two disjoint sets returns no conclusion; it is not evidence of absence.

For all eight ordinary mitten instances with 150 to 975 data qubits distributed in [the authors' processor code release](https://github.com/a7b/yarn/tree/1b58edd24e19b6b5da6814fd3a74ebb376b6e90f/processor_codes/mitten), both sector searches found zero light stabilizers. Their binary ranks and commutation were verified. They start at 20% rate with weight-nine canonical generators. Recombining **any CSS basis of these same row spaces** before private splitting still needs at least 4n/5 added data qubits, so the final rate is at most 1/9 (about 11.1%). For the 540-qubit, 108-logical-qubit example, the cap allows 180 extra qubits, but the screen requires at least 432. The generator-space check is not a quantum distance computation. These are the ordinary instances only, not every possible mitten code.

## A separate budget for private splitting before a canonical lifted product

Take two full-row-rank expanded seed matrices over a finite group, with base shapes m_i by n_i where c_i=n_i-m_i>0. Count E_i distinct expanded monomial incidences per group element and assume E_i >= 3n_i for both seeds. A private incidence-partitioning row or column split adds one base row, one base column and two incidences. After a_i splits, the average column degree stays above two, since (E_i+2a_i)/(n_i+a_i)>2. Hence maximum expanded column degree is at least three in each factor. In the canonical lifted product the X and Z maximum row weights are R_A+C_B and C_A+R_B; these are disjoint tensor blocks and the canonical rows realize all opposing row/column type pairs. To reach weight six, each seed's maximum row degree must be at most three. Therefore 3(m_i+a_i) >= E_i+2a_i implies a_i >= 3c_i. Private splits preserve full row rank: invertible row/column operations undo each split and separate its new unit pivot. The canonical product then encodes c_A*c_B*|G|, since the first block of each CSS check matrix by itself has full row rank, using the corresponding seed action in that sector. As a result the rate is capped by

    c_A*c_B / ((4c_A+m_A)*(4c_B+m_B) + (3c_A+m_A)*(3c_B+m_B)) <= 1/25.

This applies to the degree-additive construction with independent private splits, including nonabelian groups. It does not assume or establish distance preservation. It does not apply to seed row recombination changing incidence counts, to noncanonical product generating sets, or when a seed's initial average column degree is below three. For the 1-by-2 two-trinomial mitten seeds this cap becomes 1/41. A dihedral order-eight control retaining all 8 logical qubits goes from 40 to 328 data qubits, ranks (16,16) to (160,160), and check weight 9 to weights 5 and 6. This attains the specific size bound on that control. In a separate basis-aware post-product check of the unsplit control, there are six nonzero light stabilizers per sector, not zero; even using that count as an optimistic rank upper bound yields at least 20 added qubits against a budget of 13.

## Replay

The C++ enumerator is standard C++20. The published instance loader requires NumPy and the public source data. The minimized artifact shares hashes and code, not copies of other authors' data or code. Use public yarn commit 1b58edd24e19b6b5da6814fd3a74ebb376b6e90f and check that it is checked out. Run from this artifact directory:

    c++ -O3 -std=c++20 lowwords.cc -o /tmp/phys-lowwords
    python screen.py /tmp/phys-lowwords | cmp - receipt.json
    python two_bases.py /tmp/phys-lowwords /path/to/yarn | cmp - two_bases_receipt.json

On the two smallest released instances an independent run enumerating up to six coordinates of a single full-sector information set gives the same zero hits. The exact pinned byte hashes of every loaded Hx and Hz are in the receipt. No simulator was run because the rate screen already fails.

References: [High-rate qLDPC processors](https://arxiv.org/abs/2607.28795), [Weight-reduced stabilizer codes with lower overhead](https://doi.org/10.1103/PRXQuantum.5.040302), [Simplified quantum weight reduction with optimal bounds](https://arxiv.org/abs/2510.09601), and [separate Unsolved Science HGP bound](https://github.com/Okidoki9903/unsolved-science/pull/3998).
