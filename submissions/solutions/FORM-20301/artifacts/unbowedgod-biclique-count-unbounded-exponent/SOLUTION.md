# The number of (k,k)-bicliques in graphs without a (k,k+1)-biclique is not f(k) n^O(1) (FORM-20301)

Type: `reduction`. FORM-20301 is a list of fifteen separately posed problems. This answers the yes/no question of one of
them ("Combinatorics of Bicliques", posed by D. Marx). The other items are untouched, so this must not mark the ID solved.

## Source and verbatim question

E. D. Demaine, G. Gutin, D. Marx, U. Stege (eds.), *Open Problems from Dagstuhl Seminar 07281: Structure Theory and FPT Algorithmics
for Graphs, Digraphs and Hypergraphs* (2007), https://doi.org/10.4230/DagSemProc.07281.2, page 4, "Combinatorics of Bicliques", Daniel Marx:

> Let G be a graph on n vertices containing no (k, k+1)-biclique. What is the maximum number of (k, k)-bicliques in G? The
> trivial upper bound is n^{2k}. Is there an f(k) n^{O(1)} upper bound? This combinatorial question seems to be at the heart of
> the fixed-parameter tractability of the Biclique problem.

A biclique is defined one item earlier (page 4, "Directed Biclique"; the remark after it says the problem is interesting even in undirected bipartite
graphs): "a (k, k)-biclique, i.e., a set S of k vertices and another set T of k vertices in D such that (s, t) is an edge of D for all
s in S and t in T ... (The goal does not care about edges within S or within T.)"

## Answer

No. Lean theorem `no_fpt_bound`: there are no `f : Nat -> Nat` and `C : Nat` such that every n-vertex graph without a
(k,k+1)-biclique has at most `f k * n^C` pairs (S,T) spanning a (k,k)-biclique, for all `k >= 1` and all `n`.

It follows from the stronger `many_bicliques`: for every `m >= 2`, with `k = 2^(m^2 (m+1))`, there is a constant `c` such that for
infinitely many `n` some n-vertex graph has no (k,k+1)-biclique and satisfies `n^m <= c * (number of (k,k)-bicliques)`.
The exponent is unbounded, of order (log k)^(1/3) along these k. The graphs constructed are bipartite.

The easy upper bound `n choose k` is also proved (`bicliqueCount_le_choose`), so for each fixed k the count is polynomial in n. What fails
is an exponent independent of k. The first question, "What is the maximum number?", stays open: for k = 2^(m^2 (m+1)) the best
exponent lies between m, which is of order (log k)^(1/3), and k.

## Correspondence of definitions

| Source | Lean |
| --- | --- |
| graph on n vertices | `G : SimpleGraph (Fin n)` |
| S, T span a biclique | `IsBiclique G S T`: every `s` in `S` is adjacent to every `t` in `T`. `S`, `T` are disjoint automatically (no loops); edges inside `S` or `T` are allowed |
| contains no (k,k+1)-biclique | `BicliqueFree G k (k+1)`: no `S`, `T` with `#S = k`, `#T = k+1` (adjacency is symmetric, so this excludes both orientations) |
| number of (k,k)-bicliques | `bicliqueCount G k`: number of ordered pairs `(S,T)`, i.e. twice the number of bicliques; the factor 2 is absorbed by `f` or `c` |
| f(k) n^{O(1)} | `f k * n ^ C`, arbitrary `f` and `C` |

`k >= 1` is required on purpose: for `k = n = 0` the empty pair would make the statement false for a silly reason. Checks: `bicliqueCount_le_choose`,
and an `example` showing that the 4-cycle is `BicliqueFree _ 2 3` with at least 2 ordered (2,2)-bicliques.

## Proof

Fix `m >= 2`, `e = m(m+1)`, `k = 2^(em)`, `J = (m-1)e`, `D = m(e+1)`, `L = e+1`. Let `F` be a field with `q = 2^r` elements. All constants
depend on `m` only; `r` tends to infinity.

Objects. For `v` in `F^m` let `ev_n(v)` be the vector `(v_i^(2^j))`, `i < m`, `j < n`; it is additive in `v`. A *row* is
`A` in `F^(m x (e+1))`, with value `A(v) = <A, ev_{e+1}(v)>`: an additive (linearized) polynomial in m variables. An *affine row*
`(A,c)` stands for the set `{v : A(v) = c}`.

1. **Moore** (`moore`). If `v_1..v_N` are independent over F_2 and `N <= n`, then `ev_n(v_1)..ev_n(v_N)` are independent over `F`.
2. **Annihilators** (`finrank_ann`). `N` independent vectors of `F^w` are orthogonal to exactly `q^(w-N)` vectors.
3. **Zeros** (`finrank_ker_evLin`). A nonzero `c` in `F^(m x (n+1))` satisfies `<c, ev_{n+1}(u)> = 0` for at most `2^n q^(m-1)` vectors `u`.
4. **Relation** (`exists_relation`). Let `K` be the common zero set of rows `A_1..A_m`. If `|K| > 2^(em)`, some nonzero `c` in
   `F^(m x (J+1))` satisfies `sum c_ij T^j A_i = 0`, where `T^j A` is the row with `(T^j A)(v) = A(v)^(2^j)`. Reason: choose `em+1` F_2-independent
   vectors in `K`. By 1 their `ev_{em+1}` are independent, so the `m(J+1)` rows `T^j A_i` lie in a space of dimension
   `m(em+1) - (em+1) = m(J+1) - 1`.
5. **Dichotomy** (`dichotomy`). Then `|K| >= q/2^J`. The image of `v -> (A_i(v))_i` lies in `{u : sum c_ij u_i^(2^j) = 0}`, which by 3 has at
   most `2^J q^(m-1)` elements, and `|K|` times the size of the image is `q^m`.
6. **Bad m-tuples are rare** (`card_bad`). Let `N_bad` be the number of m-tuples of affine rows with more than `2^(em)` common points. By 5 the common
   kernel of each has at least `(q/2^(J+1))^L` ordered F_2-independent `L`-tuples. A fixed such `L`-tuple is killed by exactly `q^(D-L)` rows (by 1 and 2). Double
   counting gives `N_bad (q/2^(J+1))^L <= q^(mL) q^(m(D-L)+m)`, so a fraction at most `(2^(J+1)/q)^L` of all m-tuples is bad.
7. **Bad (m+1)-tuples are rare** (`card_bad'`). If m+1 affine rows have at least `2^(em)` common points, some point `x` and some F_2-independent `L`-tuple of the
   common kernel witness it. Double counting gives a fraction at most `q^(-(L+1))`.
8. **Good m-tuples are dense** (`card_good`). Choose `v_1..v_em` with `ev_e(v_i)` a basis of `F^(m x e)`, an `F`-basis `A_1..A_m` of the rows orthogonal to all
   `ev_{e+1}(v_i)` (that space has dimension `m`), a point `x`, and constants `c_i = A_i(x)`. If the top coefficient vectors of the `A_i` were dependent, a nontrivial
   combination would be a nonzero row without top level that kills all `ev_e(v_i)`, which is impossible. So they are independent, and then no relation
   as in 4 exists (look at its top level and take roots), so the common kernel has exactly `2^(em)` elements. Greedy choice and
   fibre counting give a fraction at least `2^(-c0)` of all m-tuples, `c0 = (em)^2 + 2em + m`.
9. **Selection** (`exists_selection`). Choose `q^m` affine rows uniformly at random. There are at most `q^(m^2)` m-tuples and `q^(m(m+1))` (m+1)-tuples of positions, and `L = m(m+1)+1`,
   so the expected number of bad ones tends to 0. Hence some choice has none, and a fraction at least `2^(-c0-1)` of its m-tuples is good.
10. **Graph** (`graph_free`, `hits_le_count`). One side: the `q^m` rows and `k - m` extra vertices; other side: `F^m`. Join a row to its points and each extra vertex to everything.
    If `k` vertices of the first side had `k+1` common neighbours, at least `m` of them would be rows: a bad m-tuple. If `k+1` had `k`
    common neighbours, at least `m+1` would be rows: a bad (m+1)-tuple. A good m-set together with the extra vertices and its `k` common points is a
    (k,k)-biclique. There are `2q^m + k - m <= 3 q^m` vertices and at least a constant times `q^(m^2)` such bicliques.

The new points are the padding by universal vertices (which turns the condition into "m rows have at most k common points, m+1 rows fewer than k") and the use of
linearized polynomials, for which the extreme stratum has positive density by plain linear algebra and everything above it is super-polynomially sparse by the dichotomy.

## Checks

* `lean_check.py`: no `sorry`, no extra axioms, no `native_decide`.
* Python, GF(2^r) arithmetic: dichotomy 5 tested on 28000+ tuples of rows, including degenerate and sparse ones, for (m,e) in {(2,1),(2,2),(3,1)}: no violation. For random (2,1)
  tuples the top stratum has frequency about 1/6 = 1/|GL_2(F_2)|.
* Python, end to end at toy size (m=2, e=1, k=4, q = 8, 16, 32; rows chosen greedily): the padded graph has no (4,5)- or (5,4)-biclique across the sides (counted directly, without reference to rows) and
  3, 24, 47 bicliques (4,4).

## Prior art and searches (2026-11-30)

* D. Gerbner, C. Palmer, *Survey of generalized Turan problems* (arXiv:2506.03418, June 2025), Section 4.3: for copies of K_{a,b} in K_{s,t}-free graphs with a = s (this case: a = b = s = k,
  t = k+1) "the asymptotics are known for s = 2, but for larger s, the order of magnitude is unknown. It is possible that the general upper bound
  O(n^s) ... is sharp in general here." For 1 < s < a <= b < t it says the known lower bounds are "each of order of magnitude at most n^{3/2}".
* Lower bounds that bear on the question, via K_{s,k+1}-free graphs with s <= k: exponent 2 (Pohoata, Tidor, Yu, arXiv:2605.25905; Taranchuk, arXiv:2606.02855), exponent 3
  (Janzer, Longbrake, Yepremyan, arXiv:2606.09801, for large t; Hou, Hu, Wang, arXiv:2606.19217, and Wang, Yang, Zhou, arXiv:2607.01680, for t = b+1). Each is a fixed exponent, so none
  answers Marx's question. Conjecture 6.1 of arXiv:2606.09801 (exponent s for every s, t large) is stated for all s; arXiv:2607.01680 says "the problem for s >= 4 remains open".
  Those papers forbid K_{s,t} with s < k, which is stronger than what is forbidden here. The present graphs are not K_{s,k+1}-free for small s (the padding vertices have
  large common neighbourhoods), so this does not prove that conjecture.
* B. Lin, *The parameterized complexity of k-Biclique* (arXiv:1406.3700; JACM 2018): per its abstract, proves W[1]-hardness of k-Biclique. Its text (searched) does not mention this counting question.
* Moore determinants, linearized polynomials and the alteration method are classical. The existence of K_{s,t}-free graphs with many copies by random algebraic constructions is due to Bukh and others.
* Searched: arXiv API (generalized Turan / complete bipartite / biclique / K_{a,b}, newest first, to November 2026), web searches for the exact problem, for "K_{s,s+1}", for proofs of the conjecture of Janzer, Longbrake
  and Yepremyan. No answer to Marx's question and no lower bound with unbounded exponent was found. Semantic Scholar has no citation record for the Dagstuhl list. Not checked: MathSciNet, theses, papers behind paywalls.

## Scope

Answers only "Is there an f(k) n^{O(1)} upper bound?". Open: the true maximum, the exponent for K_{k,k+1}-free graphs as a function of k, and the other fourteen problems of the list. It
has no direct consequence for the parameterized complexity of Biclique, which Lin settled in the hardness direction.
