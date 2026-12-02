# The square-root alphabet conjecture for linear network coding multicast is false

## Target

FORM-20161 is Fragouli and Soljanin, *(Secure) Linear network coding multicast: a theoretical minimum and
some open problems* (Des. Codes Cryptogr. 78 (2016), 269–310). The question addressed is the alphabet size:
how large must a finite field be so that a multicast network with `h` source symbols and `N` receivers,
all with min-cut at least `h`, has a scalar linear solution?

- Any field with at least `N` elements suffices (classical).
- For `h = 2`, about `√(2N)` elements suffice, and this is tight (Fragouli–Soljanin 2006).
- For general `h`, the same authors write (*Network Coding Fundamentals*, 2007, Section 7.1.2, after
  Theorem 7.4): "up to today, we do not have examples of networks where the alphabet size needs to be larger
  than O(√N). It has also been shown that this alphabet size is sufficient, under some regularity conditions
  or special network structure. The conjecture that this is indeed the sufficient alphabet size for all
  networks is as far as we know today open." The notes to that chapter add: "It is not known whether
  alphabet of size O(N) is necessary for general networks."
- Cai, Chrisnata, Etzion, Schwartz and Wachter-Zeh (arXiv:1901.01058, IEEE Trans. Inf. Theory 2020) cite the
  source paper of this problem for the conjecture: any field of size `q ≥ N` suffices, "but it is
  conjectured that the smallest field size allowing a linear solution is much smaller [10], [11]. This,
  however, was proved only for two messages [10]." Their [11] is the FORM-20161 paper.

## Results (all proved in `AlphabetSize.lean`)

`N` is the number of receivers; "solvable over F" means that a scalar linear code over `F` exists.

1. **The conjecture is false, in the weak reading.** For no constant `C` is every feasible multicast network
   with 4 source symbols and `N ≥ 1` receivers solvable over *some* field with at most `C√N` elements
   (`sqrt_conjecture_false`). It is also false in the strong reading, "over *every* field with at least
   `C√N` elements" (`sqrt_conjecture_false_all`).
2. **Trade-off.** For all `d ≥ 0` and `t ≥ 1` there is a feasible network with `2d+2` source symbols and
   `N ≤ 2(d+1)(12d+17) · t^(3d+4) · (⌊log₂ t⌋ + 1)` receivers that is not solvable over any field with at
   most `t^(2d+2)` elements (`hard_network`). For `d = 1`: 4 symbols and smallest field size at least
   `N^(4/7 − o(1))`. Hence for every exponent `α < 2/3` alphabets of size `O(N^α)` do not suffice
   (`two_thirds`).
3. **The threshold is linear.** For every `k` there is a feasible network with `k+2` source symbols and exactly
   `2^(k+1) + k` receivers that is not solvable over any field of characteristic 2 with at most `2^k`
   elements (`char_two_network`). So if `A(N)` is such that every network with `N` receivers is solvable over
   every field with at least `A(N)` elements, then `A(2^(k+1) + k) > 2^k` for `k ≥ 1` (`linear_threshold`). The classical
   sufficient condition "at least `N` elements" is therefore optimal up to a factor 2, in contrast to the
   case of two source symbols.

## Proof

*Two-layer networks.* The source sends symbol `i` to node `a_i`. A coding point `p` receives the symbols in
its support and emits one combination. A receiver has one slot per symbol `j` and sees in slot `j` either
symbol `j` itself or a coding point whose support contains `j`, with no point seen twice. Slot `j` is fed
by a path through `a_j`, so the `h` paths are edge-disjoint and the network is feasible. In a linear
solution every receiver's coefficient matrix is invertible.

*Result 3.* Symbols `e_0, …, e_D` with `D = k+1`; points `p_j` on `{e_j, e_0}` and `w` on `{e_1, …, e_D}`. For
each nonempty `S ⊆ [D]` one receiver sees `p_j (j ∈ S)`, `e_j (j ∉ S)`, `w`; its determinant is, up to nonzero
factors, `∑_{j∈S} y_j` for free coefficients `y_j`. Over a field of characteristic 2 with at most `2^k`
elements two of the `2^(k+1)` subset sums agree, so some nonempty subset sum is zero. `D` further receivers
make the pivot coefficients nonzero.

*Result 2.* Symbols `e_1, e_0` and `e_3^t, f^t` for `t ≤ d`. Points: `X_i^t` on `{e_3^t, f^t}`, `M_k^t` on
`{f^t, e_0}`, `Y_j` on `{e_1, e_0}` and `W_l` on all symbols but the `f^t`, each with index in `[n]`. The receiver
that sees one `X^t`, one `M^t` for each `t`, one `Y` and one `W` requires

    y_j ≠ z_l + ∑_t s_l^t x_i^t m_k^t ,

that is, a point of a grid of `n^(d+1)` points avoids a hyperplane of a family of `n^(d+1)` hyperplanes.
`O(n²)` auxiliary receivers force the `x`, `m`, `y`, `z` to be distinct and the `s` to be nonzero, so these
points and hyperplanes are distinct.

 - *Incidences.* Let `r(v)` be the number of hyperplanes through `v ∈ F_q^(d+1)`. Two distinct non-vertical
   hyperplanes share at most `q^(d−1)` points, so `∑_v (q r(v) − n^(d+1))² ≤ q^(d+2) n^(d+1)`. By Cauchy–Schwarz,
   if `n^(2d+2) ≥ 4 q^(d+2)` then at least a `1/(2q)` fraction of all `n^(2d+2)` tests fails, for *every* choice of
   the coefficients.
 - *Few receivers.* There are at most `(Q+1) Q^((3d+2)n)` choices over all fields with at most `Q` elements.
   Since each fails a `1/(2Q)` fraction of the tests, a greedy set of `2Q·⌈log₂(#choices)⌉ + O(Q)` tests hits
   every choice. With `Q = t^(2d+2)` and `n = 2t^(d+2)` this is `O_d(t^(3d+4) log t) = o(Q²)` receivers.

## Scope

- Scalar linear codes over finite fields. Vector linear and nonlinear codes are not addressed, and neither are
  the secure network coding and minimum-cost questions of the source paper.
- The exact growth of the smallest sufficient field size remains open between `N^(2/3 − o(1))` and `N`. Result 3
  is about a fixed field (characteristic 2); it does not say that the smallest alphabet is linear in `N`.
- The classical upper bound (`q ≥ N` suffices) is quoted, not formalized. It shows that the networks here, being
  feasible, are solvable over large fields.
- The full text of the FORM-20161 article is paywalled and was not read. The conjecture is quoted from the
  authors' monograph, and its attribution to the article from arXiv:1901.01058.
- Novelty was checked by literature search (November 2026): the known lower bounds for the smallest field size
  were of order `√N` (Rasala Lehman–Lehman 2004, Feder–Ron–Tavory 2003, Fragouli–Soljanin 2006, Sun et al.
  arXiv:1401.3075). No earlier refutation was found.

## Lean

Network model (`Network`, `Feasible`, `IsCode`, `Solvable`): a finite acyclic multigraph with one source; `Feasible`
asks for `h` edge-disjoint source–receiver paths; a code assigns a global coding vector to every edge, which
outside the source lies in the span of the vectors entering its tail. Check with
`python tools/lean_check.py <path>/AlphabetSize.lean`.
