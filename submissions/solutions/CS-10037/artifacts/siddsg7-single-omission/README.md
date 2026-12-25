# Exact shortest uncompletable length for a uniform code with one omitted word

Let `Sigma` have at least two letters, let `u` have length `k >= 1`, and take `M = Sigma^k \ {u}`. A word is uncompletable if **zero** extensions of it to a contiguous factor of a word in `M*` exist. Equivalently, it is outside `Fact(M*)`. This uses the standard definition from the cited work. The extension-count criterion proposed in the catalog's earlier audit would instead include words that are factors. [Fici, Pribavkina and Sakarovitch (2010), §1 and Proposition 2.3](https://arxiv.org/abs/1002.1928) · [Kiefer and Mascle (2019)](https://doi.org/10.4230/LIPIcs.STACS.2019.43)

The exact answer is given by the periods of `u`. A positive integer `g < k` is a period when `u[g:k] = u[0:k-g]`. Scan those periods in increasing order, followed by `k+1`, starting with `d_0 = k`. Keep gap `g_i` when it strictly decreases the current gcd, setting `d_i = gcd(d_{i-1},g_i)`. Then

```text
shortest length = k + sum_i (d_{i-1} - d_i) g_i.
```

The scan ends with gcd one. An empty step list at `k = 1` gives length one. The formula recovers the known `k^2+k-1` for an unbordered omission. For every bordered omission of length `k >= 2`, the length is at most `k^2-k+1`, with equality possible for each `k`. The general uniquely decipherable-code bound `4k^2-3k` is stated in the later Chandelkar–Chadha preprint. The result here gives an exact per-word answer and a shortest witness for the single-omission family. [Chandelkar and Chadha, v2, Theorem 1.1 and Proposition 5.1](https://arxiv.org/abs/2609.30817v2)

## Proof

**Block alignments.** An occurrence of a word `v` in `M*` fixes one residue class modulo `k` of block starts relative to `v`. A fully contained copy of `u` rules out the alignment at its starting residue. Conversely, for an alignment without such a copy, every contained block is allowed. Each partially covered end block has some free letter, which can be chosen to differ from the corresponding letter of `u`. The same argument handles two cuts within a single partial block. Thus `v` is uncompletable exactly when occurrence starts of `u` cover all residues modulo `k`.

**Allowed gaps.** List all starts of `u` in `v` in increasing order. A gap between consecutive starts is a period below `k` or an integer at least `k`. Conversely, any positive sequence of these gaps can be realized by the displayed copies. Start with `u`. For a gap below `k`, append the final `g` letters of `u`, which agrees with the required overlap because `g` is a period. For a gap at least `k`, insert arbitrary letters between copies. At every step the word has final suffix `u`, so the next overlap is consistent with the entire constructed word.

**Lower bound.** For each retained gap `g_i`, every allowed gap smaller than `g_i` is divisible by `d_{i-1}`. This holds for the periods already scanned and also for the gap `k` when it is smaller than `g_i`. Remove the gaps at least `g_i` from the walk of occurrence starts. Each remaining run stays in one residue class modulo `d_{i-1}`. Covering all residues modulo `k` entails visiting all `d_{i-1}` of those classes, so at least `d_{i-1}-1` gaps are at least `g_i`. Charge `g_1` to each gap of size at least `g_1` and then an additional `g_i-g_{i-1}` to each gap of size at least `g_i`. The charge on each gap is at most its length. The resulting lower bound on the span of the starts telescopes:

```text
g_1 (k-1) + sum_{i>=2} (g_i-g_{i-1})(d_{i-1}-1)
    = sum_i (d_{i-1}-d_i) g_i .
```

The word must also contain the last copy of `u` of length `k`.

**Path attaining the bound.** At level zero use the single start at residue zero. At level `i`, concatenate `d_{i-1}/d_i` translated copies of the preceding path with gap `g_i` between successive paths. By induction, the preceding path visits once each residue in the subgroup of multiples of `d_{i-1}` in the cyclic group modulo `k`. Its total displacement is a multiple of `d_{i-1}`. Thus the translation to the next copy changes its coset by `g_i` modulo `d_{i-1}`, whose order is `d_{i-1}/d_i`. The combined path visits once each residue of the subgroup of multiples of `d_i`. At the final level this is the full set of `k` residues. A level-`i` gap appears `d_{i-1}/d_i-1` times at its first level and is then replicated `d_i` times by subsequent levels. Its final multiplicity is `d_{i-1}-d_i`, exactly the lower-bound count. The allowed-gap construction gives the corresponding word of minimal length.

## Consequences

- An unbordered `u` has its first reducing gap at `k+1`. Every proper uniform code is contained in some single-omission code, so the known construction also gives the sharp `k^2+k-1` worst-case bound for uniform codes.
- For a bordered `u`, let `p` be its least period and `d = gcd(k,p)`. Then `p <= k-d`. Bounding every subsequent retained gap by `k+1` gives an upper bound `k+(k-d)p+(d-1)(k+1)` on its shortest length. This is at most `k^2-k+1` because the difference after substituting `p <= k-d` is `(d-1)(d+2-k)`, which is nonpositive for a proper divisor `d` of `k` when `k >= 2`. Equality is attained by `0 1^(k-2) 0`, whose only proper border has length one. A constant omission gives the minimum `2k-1`, since the `k` distinct start residues require at least `k` distinct starts.
- Several gcd changes can be necessary. For `u = 000100000100`, the reducing gaps are 6, 10, and 11, with gcds 12, 6, 2, and 1. The shortest length is 99. An infinite binary family has arbitrarily many reduction stages. Put `u_0 = 0` and `u_{r+1} = u_r 1^|u_r| u_r`. A positive period less than `2|u_r|` would compare an endpoint zero of the first copy against the interior run of ones. The period `2|u_r|` works, so the longest proper border is `u_r`, and the shorter borders are exactly its proper borders. For `k = 3^r` the gcds are `k, k/3, ..., 1` with gap `k-d_i` at each reduction. Summing the formula gives `(3k^2+1)/4`.
- A prefix-function scan yields all borders in linear time. The gcd is recomputed only at strict divisor reductions, of which there are at most `log_2(k)`. The algorithm works on the omitted word without listing the exponentially many codewords. A witness can be written in time proportional to its length plus the period scan.

## Exact controls

The replay starts a partial deterministic block automaton in all its states. Between block boundaries it remembers the position within the block and whether the prefix still agrees with `u`. Only completion of `u` is rejected. Every state is accessible and can reach the block boundary because the alphabet contains two or more letters. Hence an input is a factor of an accepted concatenation exactly when it labels at least one path. Breadth-first search for the empty subset independently determines the shortest rejected factor.

The replay checks 3,139 cases, covering all binary omissions through length 10, all ternary omissions through length 6, and the length-12 three-gap case. It also checks the explicit shortest construction through depth six in the recursive family. [Reference automaton for the unbordered case](https://arxiv.org/html/2609.30817v2#S5)

```sh
python3 verify.py
```
