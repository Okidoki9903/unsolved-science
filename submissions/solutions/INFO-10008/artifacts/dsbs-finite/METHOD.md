# When two sensors can each send one bit

The source is a uniform binary vector X of length n. The second sensor sees Y, obtained by flipping each coordinate of X independently with probability p. The sensors cannot communicate. Each sends one bit to a joint decoder that estimates both vectors. Write D_n(p) for the minimum expected number of mistaken bits divided by 2n, for 0 ≤ p ≤ 1/2. Both sensors and the decoder may know p before choosing their rules. Shared or private random seeds independent of the source cannot improve this expectation, since conditioning on all seeds fixes a deterministic code.

| Length | Range of p | D_n(p) | Encoder messages |
| --- | --- | --- | --- |
| 2 | 0 to 1/2 | p/2 | X's first coordinate and Y's second |
| 3 | 0 to 1/4 | (1+2p)/6 | X's first coordinate and Y's second |
| 3 | 1/4 to 1/2 | 1/4 | Each block's majority |
| 4 | 0 to 1/3 | (3+5p)/16 | Majority of X's first three and Y's fourth coordinate |
| 4 | 1/3 to 1/2 | (2+p)/8 | Majority of X's first three and of Y's last three |

Adjacent formulas tie at their common boundary. These are finite-block optima for an average across both streams. Swapping the roles of the two encoders on alternating blocks gives equal expected per-stream distortions over each pair of blocks, at rate 1/n per source coordinate. Repetition therefore supplies achievable symmetric points in the long-block setting. Optimality among unrestricted long-block codes remains open in this analysis.

## Explicit reconstruction

For lengths two and three in the coordinate scheme, place the two received bits in positions one and two of both outputs. Fill position three with zero if present. In the three-bit majority scheme, repeat each received majority three times for its own block. For length four, call the received bits m and s in the order shown above. In the majority-plus-coordinate scheme output (m,m,m,s) for both blocks. In the overlapping-majorities scheme output (m,m,m,s) for X and (m,s,s,s) for Y. The verifier checks their costs by summing over every source pair.

## Reducing a continuum to integer-weighted channels

Fix an interval [L,R] with rational endpoints a/c and b/c, and write p=(1-u)L+uR. For a pair x,y of Hamming distance h, its joint probability is 2^(-n) p^h (1-p)^(n-h). Define the integer W(h,j) as the coefficient of z^j in

    (a+bz)^h ((c-a)+(c-b)z)^(n-h).

For each j from 0 to n, form the component law Q_j(x,y) = W(h,j) / [2^n c^n binom(n,j)]. Summing first over h proves normalization using the binomial theorem. The source law at p is exactly the weighted sum of the component laws, with nonnegative weights binom(n,j) u^j (1-u)^(n-j). The per-column integer gcd can be divided out when scoring a component.

For every fixed code, its average loss under a mixture is the same mixture of its component losses. For an affine target T, the same weights average T(L+j(R-L)/n) to T(p) because the mean of a binomial index is nu. Consequently it suffices to lower-bound every code on each component by T(L+j(R-L)/n) and to exhibit a single code attaining all the component bounds on that interval. This proves the whole interval at once. The interior components generally have dependent coordinate flips. Their index is not a sample of the original independent-flip channel.

## Computing and cross-checking the component optima

Once the encoders are fixed, each of the four possible received messages has a distribution for every target bit. The optimal decoder predicts a most probable bit in each cell. Its number of mistakes, weighted by integer masses, is the sum of the smaller of the two masses in every cell. Ties give the same loss.

The joint law and Hamming distortion are invariant under common coordinate permutations and translations of X and Y, with the decoded bits transformed back. Each message bit can also be complemented independently. Use this to keep one representative for the first encoder and test every second encoder with output zero on the all-zero input. At n=4 this is 222 first-encoder orbits and 32,768 second encoders per orbit. Constant encoders are included.

* `channel_direct.cpp` constructs the first-encoder orbits by breadth-first search using coordinate flips and adjacent swaps. It counts posterior masses directly, updating sums over subsets of the second encoder's inputs.
* `channel_optimum.cpp` constructs the symmetry group explicitly. It computes posterior contrasts using three signed correlations and enumerates the second table in Gray-code order.
* `full_certificate.py` generates each integer channel from its interval endpoints. It compares the two exhaustive optima against the explicit reconstruction on all 21 component checks. The output table records weights, target values, and search sizes.
* `FiniteMixture.lean` proves the weighted minimum principle assuming the component bounds and any standard ordered scalar operations. `TwoBitChannels.lean` directly checks the two nonzero component bounds at n=2 over all 64 normalized encoder pairs in the Lean kernel. The n=3 and n=4 enumerations are checked by the two C++ implementations.

## Run locally

Use Python 3.10 or newer and a C++20 compiler named `c++`. From the directory containing the files, run

    python3 full_certificate.py ./reproduced
    diff compression_channels.csv reproduced/compression_channels.csv

The two Lean files can each be checked with Lean 4.36.0 and its standard library. A separate formalization of the full n=3 and n=4 enumerations would extend the formal coverage.

## Related work

The project brief asks a broader question and an earlier public audit identifies its missing source, rate and distortion assumptions. The model above specifies them explicitly. Courtade and Weissman characterize logarithmic loss and discuss bounds under Hamming distortion. Saxena, Nayak and Rose study joint distributed quantizer design. The present work gives an exhaustive finite benchmark for one specified source family. Publication priority has not been established.

[Problem brief](https://unsolvedscience.org/problems/#INFO-10008) · [Public specification audit](https://github.com/Okidoki9903/unsolved-science/pull/356) · [Courtade and Weissman](https://arxiv.org/abs/1110.3069) · [Saxena, Nayak and Rose](https://scl.ece.ucsb.edu/sites/default/files/publications/d06_1_0.pdf)
