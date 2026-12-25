# Complete Resolution of Conjecture `conj_itr_t3` and Formal Errata for ARXC-30163

*(Reference: J. Freixas, M. Freixas, and S. Kurz, "Characterization of threshold functions: state of the art, some new contributions and open problems", arXiv:1603.00329v2, 2017.)*

All theorems below are **machine-checked end-to-end in Lean 4** (`v4.36.0` + Mathlib `v4.36.0`) in `InvariantTradeRobustness.lean` with **complete kernel-checked proofs** and **only the three standard axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Complete Resolution of Conjecture `conj_itr_t3` (and Repair of Lemma `lemma_t2r4_itr` at $m = 3$)

**Source Conjecture (Section 6, `Conjecture \ref{conj_itr_t3}`, arXiv:1603.00329v2):**
> For each $r \ge 5$, i.e. at least $5$ coalitional types of shift-minimal winning coalitions, there exists a sequence $(G_m^r)_{m \ge 3}$ of complete simple games, such that $G_m^r$ is $m$-invariant trade robust but not $(m+1)$-invariant trade robust.

**Theorem (`ARXC30163.conjecture_conj_itr_t3_resolved`).**
For **every** $r \ge 4$ (covering all $r \ge 5$ of Conjecture `conj_itr_t3`, as well as repairing $r = 4$ at $m = 3$) and **every** $m \ge 3$, set $K = r - 2 \ge 2$, $n_3 = (K - 1) m + 2$, and define the finite simple game $G(K, m)$ on the player set
$$N = \mathrm{Fin}(K) \oplus \mathrm{Fin}(m) \oplus \mathrm{Fin}(n_3)$$
(so $\overline{n} = (K,\ m,\ (K - 1) m + 2)$) with winning coalitions generated under the partial-sum dominance order $\succeq$ by the $r = K + 2$ shift-minimal winning vectors:
- $w_1 = (K,\ 1,\ 0)$,
- $w_2 = (K,\ 0,\ 2)$,
- $u_j = (K - j,\ 0,\ j m + 1)$ for $j = 1, \dots, K - 1$,
- $w_{\mathrm{bot}} = (0,\ m,\ (K - 1) m + 1)$.

We prove **directly at the coalition level** $(N, \mathcal{W})$ (as well as on Carreras–Freixas invariants):
1. **Complete simple game with strictly $t = 3$ equivalence classes** (`game_isComplete`, `game_equiv_iff`, `game_class1_strictly_more_desirable`, `game_class2_strictly_more_desirable`): two voters are desirability-equivalent iff they belong to the same summand, with $\mathrm{Class}\ 1 \succ_D \mathrm{Class}\ 2 \succ_D \mathrm{Class}\ 3$.
2. **Strictly $r = K + 2$ distinct shift-minimal winning coalition types** (`game_shiftMinimal_iff`, `M_rows_injective`, `M_rows_cf96_valid`): a coalition $S \subseteq N$ is shift-minimal winning iff its type vector $\mathrm{ctype}(S)$ equals one of the $r$ pairwise $\succeq$-incomparable rows above.
3. **$G(K, m)$ is $m$-invariant trade robust** (`game_m_invariant_trade_robust`, via `vectorial_m_itr`):
   Consider the linear functional $h(x_1, x_2, x_3) = m x_1 + x_2 + x_3$ and threshold $Q = K m + 1$.
   - Every shift-minimal winning row satisfies $h(w) \ge Q$, with $h(w_2) = Q + 1$ and $h(w) = Q$ for all other rows.
   - Every losing vector $y \in \Lambda(\overline{n}) \setminus \mathcal{W}$ satisfies $h(y) \le Q$, with equality $h(y) = Q$ **if and only if** $y \in \{l_1, l_{\mathrm{bot}}\}$, where $l_1 = (K, 0, 1)$ and $l_{\mathrm{bot}} = (0, m - 1, n_3)$.
   - Consequently, in any invariant $k$-trade ($k \ge 1$) with $\sum_{i=1}^k x_i \le \sum_{i=1}^k y_i$, every $x_i$ has $h(x_i) = Q$ (excluding $w_2$), every $y_i \in \{l_1, l_{\mathrm{bot}}\}$, and equality holds in all three coordinates.
   - Letting $a_1, a_u, a_{\mathrm{bot}}$ count occurrences of $w_1$, $\{u_j\}$, $w_{\mathrm{bot}}$ on the LHS and $b_1, b_2$ count $l_1, l_{\mathrm{bot}}$ on the RHS (with $a_1 + a_u + a_{\mathrm{bot}} = b_1 + b_2 = k$):
     - Coord 2 gives $a_1 + m a_{\mathrm{bot}} = (m - 1) b_2$.
     - Coord 1 gives $K a_1 + \sum_{i \in S_u} (K - j_i) = K b_1$.
     - If $b_2 = 0$, then $a_1 = a_{\mathrm{bot}} = 0$ and $a_u = b_1 = k \ge 1$, giving $K k \le (K - 1) k$, impossible. Thus $b_2 \ge 1$.
     - From Coord 2, $m a_{\mathrm{bot}} \le (m - 1) b_2 < m b_2$, so $a_{\mathrm{bot}} \le b_2 - 1$, and hence $a_1 + a_{\mathrm{bot}} = (m - 1)(b_2 - a_{\mathrm{bot}}) \ge m - 1$.
     - From Coord 1, $a_u = 0$ forces $a_1 = b_1 \implies a_{\mathrm{bot}} = b_2$ (contradiction), and $a_u = 1$ forces $K b_1 = K a_1 + (K - j)$ with $1 \le K - j \le K - 1$ (impossible mod $K$). Thus $a_u \ge 2$.
     - Therefore $k = (a_1 + a_{\mathrm{bot}}) + a_u \ge (m - 1) + 2 = m + 1$.
4. **$G(K, m)$ is NOT $(m + 1)$-invariant trade robust** (`game_not_succ_invariant_trade_robust`):
   Witnessed by an explicit player-by-player coalition $(m + 1)$-trade realizing
   $$(m - 1) \cdot w_1 + 1 \cdot u_1 + 1 \cdot u_{K-1} = m \cdot l_1 + 1 \cdot l_{\mathrm{bot}},$$
   i.e. $(m - 1)(K, 1, 0) + (K - 1, 0, m + 1) + (1, 0, (K - 1) m + 1) = m(K, 0, 1) + (0, m - 1, (K - 1) m + 2)$.

---

## 2. Formal Errata for Two Subtle Bugs in arXiv:1603.00329v2

1. **Bug in Lemma `lemma_t2r4_itr` at $m = 3$ (`ARXC30163.lemma_t2r4_itr_m3_violation`):**
   In Lemma `lemma_t2r4_itr` of the paper ($\overline{n} = (2, m, m)$, rows $(2,1,0), (2,0,2), (1,0,m), (0,m,m-1)$), at $m = 3$ the second row $(2, 0, 2)$ shift-dominates the third row $(1, 0, 3)$ (partial sums $(2, 2, 4) \ge (1, 1, 4)$), violating Carreras–Freixas antichain condition (ii). Thus the paper's construction has only $r = 3$ shift-minimal winning types at $m = 3$. Our Theorem 1 with $K = 2, m = 3$ ($\overline{n} = (2, 3, 5)$) repairs $r = 4, m = 3$.

2. **Counterexample to Lemma `lemma_itr_increase_t`'s Construction (`ARXC30163.lemma_itr_increase_t_counterexample`):**
   In Lemma `lemma_itr_increase_t` of the paper, the authors propose lifting a null-free complete simple game $G$ from $t$ to $t + 1$ voter types by appending a column with $\widehat{n}_{t+1} = 2$ and $\widehat{m}^i_{t+1} = 1$, asserting that every losing vector $(l_1, \dots, l_{t+1})$ in $G'$ projects to a losing vector $(l_1, \dots, l_t)$ in $G$. That claim is false whenever $y$ is a winning vector of $G$ with $\sum y = \sum m^i$, because $(y, 0)$ becomes losing in $G'$. Applying the construction to the paper's own null-free $3$-ITR game from Lemma `lemma_t2r2_itr` ($m = 4$: $\overline{n} = (2, 4, 4)$, $w_1 = (2, 0, 1)$, $w_2 = (1, 1, 3)$) yields a game $G'$ that is **not even $2$-invariant trade robust**, via the exact $2$-trade:
   $$2 \cdot (1, 1, 3, 1) = (1, 0, 4, 2) + (1, 2, 2, 0),$$
   where $(1, 2, 2)$ is winning in $G$ ($\succeq (1, 1, 3)$) while both $(1, 0, 4, 2)$ and $(1, 2, 2, 0)$ are losing in $G'$.

---

## 3. Sound Voter-Type Lifting Theorems (`null_lifting_preserves_itr`, `veto_lifting_preserves_itr`)

To provide sound replacements for lifting voter types without breaking invariant trade robustness, we prove at the coalition level for arbitrary finite simple games $G$:
- **Null-voter lifting (`addNull`):** Adding a single null voter preserves $m$-invariant trade robustness and non-$m$-invariant trade robustness for all $m \in \mathbb{N}$ (and strictly increases $t \to t + 1$ on null-free games).
- **Veto-voter lifting (`addVeto`):** Adding a single veto voter preserves $m$-invariant trade robustness and non-$m$-invariant trade robustness for all $m \in \mathbb{N}$ (since every shift-minimal winning coalition must include the veto voter, forcing it into all $k$ post-trade coalitions as well; strictly increases $t \to t + 1$ on veto-free games).

Applied to our null-free, veto-free family $G(K, m)$ ($t = 3$), this yields machine-verified families for all $r \ge 4$, $m \ge 3$, and $t \in \{3, 4, 5\}$.
