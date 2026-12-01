# No family of graphs has the Narayana rows as matching numbers

Type: `reduction`. It answers one of the questions behind this entry, the second half of Shapiro's Q3.2, for finite
simple graphs. It is not a solution of the whole entry.

## The question

The catalog source is Zhou Hui-qian, *The Real Zeros of Certain Polynomials for Some Open Problems*, Luoyang Shifan
Xueyuan xuebao (2008), OpenAlex W2377017091. Its abstract, verbatim:

> In this paper,we give simpler proofs for the open problems about the limiting distribution for the rows of Narayana
> and Fibonacci matrices proposed by Shapiro.

The full text (in Chinese, CNKI) could not be read: the site asks for a captcha and the paper is not open access. The
open problems themselves are in L. Shapiro, *Some Open Questions about Random Walks, Involutions, Limiting
Distributions, and Generating Functions*, Adv. Appl. Math. 27 (2001), 585-596, doi 10.1006/aama.2001.0751, which was
read in full. The Fibonacci matrix is Q3 there, and Shapiro reports Schmidt's proof, which shows that "the matching
polynomial of the path with n edges corresponds to the nth row of F". The Narayana matrix is Q3.2:

> **Q3.2** The Narayana matrix has entries (1/n) C(n,k) C(n,k-1) [...] Do the rows of the Narayana matrix approach a
> normal distribution? If so, is there a family of graphs so that the coefficients of the kth row of N come from the
> matching polynomial of the kth member of this family of graphs?

The catalog abstract states that the paper proves the first half (normality). This file answers the second half.

## Result

For a finite simple graph G let m_k(G) be the number of k-edge matchings, so the matching polynomial is
sum (-1)^k m_k x^(N-2k), N the number of vertices.

1. `no_graph_has_row`: for every n >= 5, no finite simple graph on any vertex set satisfies m_k(G) = N(n,k+1) for all k.
2. `narayana_row_iff`: for n >= 1, some finite simple graph has row n as its matching numbers if and only if n <= 4.
3. `shapiro_Q3_2_second_part`: for every family G_1, G_2, ... and every k >= 5, the k-th member fails. So the answer to
   the question is no, and no re-indexing of the family or passing to large k helps, by 1.
4. `matchingPoly_ne`: the same for the matching polynomial: for n >= 5 and N >= 2(n-1) the absolute values of the
   coefficients of x^(N-2k), k <= N/2, are not the entries of row n. (If N < 2(n-1) the polynomial has fewer than n such
   coefficients and cannot hold the row; item 1 covers that case as well.)

Rows 1 to 4 are the matching numbers of the coronas of K_0, K_1, K_2, K_3 (a complete graph with one pendant edge at
each vertex). The pattern breaks at row 5: the corona of K_4 has matching numbers 1, 10, 21, 10, 1.

## Proof

Let n >= 5 and M = n - 1, and suppose m_k(G) = N(n,k+1) for all k. Since m_M = 1 and m_(M+1) = 0, the maximum matching
P is unique and has M edges. Let Q be the set of the other edges.

* Every e in Q meets exactly two edges of P: meeting none contradicts maximality, meeting one gives a second maximum
  matching (`touch_card`).
* Send e in P to P - e, and e in Q to P minus the two edges met by e plus e. This is an injection from the edges to the
  (M-1)-matchings. The row is palindromic, so m_(M-1) = m_1, and the injection is a bijection. Hence every
  (M-1)-matching has at most one edge outside P (`at_most_one`).
* So two edges of Q that meet a common edge of P share an endpoint (`star`): otherwise exchanging both would give an
  (M-1)-matching with two edges of Q, or a second maximum matching.
* Call an edge g of P split if both its endpoints lie on edges of Q. Then exactly two edges of Q meet g, and they end
  at a common vertex of a non-split edge of P (`split_spec`). Two edges of Q meeting the same two edges of P force a
  split edge (`exists_split`). With b split edges this gives C(M,2) = |Q| <= C(M-b,2) + 2b and b <= M-1
  (`edge_bound`, `split_lt`), so b = 0, or M = 4 and b = 3.
* If b = 0, Q corresponds to all pairs of edges of P, and counting ordered pairs of non-meeting edges gives
  2 m_2 = M(M-1) + M(M-1)(M-2) + M(M-1)(M-2)(M-3)/4. The required value of 2 m_2 is (M+1)M^2(M-1)/6. Equality means
  (M-2)(M-3) = 0, which is false for M >= 4. (This is also why rows 3 and 4 work.)
* If M = 4 and b = 3, all edges of Q meet one edge of P, so no two of them are disjoint, and m_2 = 18, not 20.

## Correspondence with the source

| Source | Lean |
|---|---|
| N(n,k) = (1/n) C(n,k) C(n,k-1) | `narayana n k`, a rational number, no truncated division |
| row n of N: N(n,1), ..., N(n,n) | `narayana n (k+1)` for k = 0, 1, ...; it is 0 for k >= n |
| graph | `SimpleGraph V` with `V` any finite type, isolated vertices allowed |
| k-matching | a set of k edges, no two with a common endpoint (`IsMatching`) |
| m_k(G) | `matchingCount G k`, the cardinality of the set of k-matchings |
| matching polynomial | `matchingPoly G` |
| "coefficients of the kth row come from the matching polynomial" | `HasNarayanaRow G n`: m_k(G) = N(n,k+1) for all k |

For the Fibonacci matrix Shapiro reads the row "in reverse order". The Narayana rows are palindromic
(`narayana_symm`), so the order does not matter. The hypothesis is not vacuous: rows 1 to 4 satisfy it
(`small_rows`).

## Prior art and searches (2026-11-30)

* First half of Q3.2. The catalog abstract says it gives simpler proofs for the problems on the limiting distribution of
  the rows of the Narayana and Fibonacci matrices. Chen, Mao and Wang (Proc. Edinburgh Math. Soc. 63 (2020), 1062-1070,
  doi 10.1017/S0013091520000334) state in the abstract that their result "gives an affirmative answer to Shapiro's
  question about the asymptotic normality of the Narayana numbers". Only abstracts were read. Nothing here concerns
  normality.
* Second half. The 61 works OpenAlex lists as citing Shapiro's paper and the 69 listed by Semantic Scholar were screened
  by title, abstract and citation context where available. None of them mentions the graph question. The contexts
  concern Riordan involutions (Q8, Q9), Q2, Q10, the Chung-Feller questions and normality. The arXiv text of Kim and
  Tsatsomeros, *Inverse relations in Shapiro's open questions* (1707.06590), answers Q2 and Q8 only. Liu and Wang,
  *A unified approach to polynomial sequences with only real zeros* (math/0509207), treats matching and Narayana
  polynomials in separate sections and does not connect them. The arXiv queries "matching polynomial" and Narayana,
  "matching numbers" and Narayana, "rook numbers" and Narayana, and several web searches gave no further hit. An answer
  in a text that could not be read, including the full texts of the two papers of the first item, cannot be excluded.
* Repository: no file under `submissions/` treats this. FORM-20119 concerns Q8 and Q9.1 of the same list.

## Scope and what stays open

* Simple graphs only. With parallel edges the row condition can hold: `check_rows.py` confirms multigraphs for rows 5, 6
  and 7. Whether every row is realized by a multigraph is not decided here. With arbitrary positive real edge weights a
  weighted path always works (standard fact on Jacobi matrices, since the row polynomials have simple real zeros; not
  formalized).
* Shapiro's other questions (Q1, Q2, Q3.1, Q4 to Q12) are not touched.

`check_rows.py` checks rows 1 to 4, searches row 5 exhaustively (no graph), and checks the multigraph examples. It is
independent of the Lean proof.
