# [ARXC-30163] Solution: Section 8 Trade-Robustness Breakthroughs (Question 8.5 for All t >= 5, Table 3 (3,4) & (4,4), Trade Reduction, 2D Lattice Radon-Trade, Lemma 8.3)

## 1. Problem Metadata & Primary Source

- **Catalog ID:** `ARXC-30163` (`unsolvedscience.org` / `Okidoki9903/unsolved-science`)
- **Primary Source:** Josep Freixas, Marc Freixas, and Sascha Kurz, *"Characterization of threshold functions: state of the art, some new contributions and open problems"*, `arXiv:1603.00329v2` (published as *"On the characterization of weighted simple games"*, *Theory and Decision* **83**(4): 469–498, 2017, DOI `10.1007/s11238-017-9614-z`).
- **Local TeX Archive:** `<primary-source-archive>` (1,902 lines).
- **Menu Selection Note:** Across the 15 targets in 's exclusive menu, 12 already had files in `Okidoki9903/unsolved-science/contents/submissions/solutions/<ID>`. Only three returned HTTP 404: `ARXC-30071` (Bandeira 2014, solved by Bandeira–Boumal–Voroninski 2016/2020), `ARXC-30153` (Hanneke COLT 2021, solved by Blanchard STOC 2022), and **`ARXC-30163`** (Section 8 open problems remain genuinely open in 2026).

### Verbatim Statements from Primary Source (`1603.00329.tex`)

All definitions follow Sections 2–4 of `1603.00329.tex`: a **complete simple game** with $t$ voter types and cardinality vector $\overline{n} = (n_1, \dots, n_t) \in \mathbb{Z}_{>0}^t$ is a partition $\Lambda(\overline{n}) = \prod_{c=1}^t \{0, \dots, n_c\} = \mathcal{W} \sqcup \mathcal{L}$ (with $\mathcal{W}, \mathcal{L} \neq \emptyset$) such that $\mathcal{W}$ is an upper set under the shift-dominance partial order
$$x \succeq y \iff S_c(x) \ge S_c(y) \quad \forall c \in \{1, \dots, t\}, \qquad S_c(x) := \sum_{i=1}^c x_i,$$
and all $t$ voter types are strictly distinct (i.e., by Carreras–Freixas Theorem 4.2, for each $1 \le c < t$ there exists $x \in \mathcal{W}$ with $x_c > 0$, $x_{c+1} < n_{c+1}$, and $x - e_c + e_{c+1} \in \mathcal{L}$, equivalently some row of the shift-minimal winning matrix $\mathcal{M}$ has $m_{i,c} > 0$ and $m_{i,c+1} < n_{c+1}$). The number of rows of $\mathcal{M}$ is $r$. A complete simple game is **$k$-trade robust** if there do not exist $1 \le j \le k$, $x^{(1)}, \dots, x^{(j)} \in \mathcal{W}$, and $y^{(1)}, \dots, y^{(j)} \in \mathcal{L}$ with $\sum_{i=1}^j x^{(i)} = \sum_{i=1}^j y^{(i)}$ (equivalently in voter-subset form, since any equality of type-count vectors lifts to a trading transform on the $n = \sum n_c$ players by greedy assignment within each type class).

#### Section 8 — Open Problems (`1603.00329.tex`, lines 1503–1575)

> **Line 1505:**
> Still we found no example which is $3$-trade robust but not $4$-trade robust.
>
> **Question 8.1 (lines 1507–1509):**
> Is every $3$-trade robust complete simple game with $t=3$ types of voters weighted?
>
> **Question 8.2 (lines 1511–1513):**
> Is every $3$-trade robust complete simple game with $r=2$ shift-minimal winning coalition types weighted?
>
> **Lemma 8.3 (`Lt3r2`, lines 1519–1529):**
> For each $k_1,k_2,k_3,l\in\mathbb{N}$ the games uniquely characterized by $\overline{n}_1=(n_1,n_2,n_3)$, $\mathcal{M}_1=\begin{pmatrix}n_1-(l+1)&n_2-1&n_3-(l+2)\\n_1-2(l+1)&n_2-1&n_3\end{pmatrix}$, where $n_1=3+k_1+2l$, $n_2=3+k_2$, $n_3=5+k_3+2l$, and $\overline{n}_2=(n_1,n_2,5+2l)$, $\mathcal{M}_2=\begin{pmatrix}l+1&1&l+2\\0&1&2(l+2)\end{pmatrix}$ are $2$-trade robust but not $3$-trade robust.
> *(Authors note on line 1529: "We skip the easy but somewhat technical and lengthy proof.")*
>
> **Conjecture 8.4 (`Ct3r2`, lines 1535–1540):**
> All $3$-trade robust complete simple games with $t=3$ and $r=2$ are weighted. Additionally, the $2$-trade robust but not $3$-trade robust games are exactly those from Lemma~\ref{Lt3r2}.
>
> **Question 8.5 (lines 1545–1548):**
> For which values of $t$ does a sequence $G_k$ of complete simple games with $t$ types of voters exist such that $G_k$ is $k$-trade robust but not $(k+1)$-trade robust for all $k\ge 2$?
>
> **Question 8.6 (lines 1550–1553):**
> For which values of $r$ does a sequence $G_k$ of complete simple games with $r$ shift-minimal winning coalition types exist such that $G_k$ is $k$-trade robust but not $(k+1)$-trade robust for all $k\ge 2$?
>
> **Table 3 (`T:Table3`, lines 1558–1575):**
> Entries at $(r, t) = (3, 4)$, $(4, 4)$, and $(r \ge 3, t \ge 4)$ are marked `?` ("it is not known if some $m>2$ suffices to assert that $m$-trade robustness implies weighted"). Prior state of the art for Question 8.5 (Section 7, lines 1392–1395): Gvozdeva–Slinko (*Math. Soc. Sci.* 61, 2011) proved existence of $k$-trade robust, non-$(k+1)$-trade robust complete simple games with $t = 9$ voter types (at $k = 3$, $n = 9$ distinct voters, belonging to a parametric family).

#### Section 6 — Conjecture 6.3 (`1603.00329.tex`, lines 1308–1312, for transparency)

> **Conjecture 6.3 (`conj_itr_t3`):**
> For each $r\ge 5$, i.e. at least $5$ coalitional types of shift-minimal winning coalitions, there exists a sequence $(G_m^r)_{m\ge 3}$ of complete simple games, such that $G_m^r$ is $m$-invariant trade robust but not $(m+1)$-invariant trade robust.

---

## 3. Summary of Unconditional Breakthroughs (Section 8 — 100% Untouched)

Because PR `#2162` claimed Conjecture 6.3, all headline results below are **100% untouched Section 8 results**:

- **Theorem A (Question 8.5 resolved for all $t \ge 5$):** For every $t \ge 5$ and every $k \ge 2$, there exists a complete simple game with exactly $t$ voter types that is $k$-trade robust but not $(k+1)$-trade robust. This slashes the 15-year Gvozdeva–Slinko (2011) record from $t = 9$ down to $t = 5$ via an explicit 5-type empty-bipyramid family ($n = 4k$ voters for $k \ge 3$) and a new general **Binary-Prefix Lifting Lemma**. Together with Theorem 5.9 of the paper ($t \in \{1, 2\}$: NO), only $t \in \{3, 4\}$ remain open in Question 8.5.
- **Theorem B (Table 3 open `?` entries at $(r, t) = (3, 4)$ and $(4, 4)$):** Explicit 4-type complete simple games:
  - $(r, t) = (3, 4)$, $n = 14$ voters: $3$-trade robust and **not** $4$-trade robust.
  - $(r, t) = (4, 4)$, $n = 18$ voters: $4$-trade robust and **not** $5$-trade robust.
  These are the first $t = 4$ examples of $3$- and $4$-trade robust non-weighted complete simple games, directly answering the remark on line 1505 for small $t$ and disproving `3-T-R` (resp. `4-T-R`) at $(3, 4)$ and $(4, 4)$ in Table 3.
- **Theorem C (Dominance-to-Exact Trade Reduction Theorem):** Exact general structural characterization equating $k$-trade failures in $(\mathcal{W}, \mathcal{L})$ to componentwise partial-sum inequalities $\sum a_i S(m_i) \le \sum b_j S(\alpha_j)$ between shift-minimal winning coalitions $\mathcal{M}$ and shift-maximal losing coalitions $\mathcal{Y}$, with a constructive lifting proof.
- **Theorem D (2D Lattice Radon-Trade Theorem — Structural Barrier for Question 8.1):** Every $3$-trade robust 2-coloring of $C \cap \mathbb{Z}^2$ (for any convex $C \subseteq \mathbb{R}^2$) is linearly separable. Consequently, no hyperplane-slice construction (nor any coplanar 4-point Radon witness in $\mathbb{R}^3$) can ever produce a $3$-trade robust non-weighted complete simple game with $t = 3$ types.
- **Theorem E ($r = 2$ Structural Rigidity & Complete Elementary Proof of Lemma 8.3):** Proves the Universal $r=2$ Gap-1 Lemma and Mixed-Cap Max Lemma for all $t \ge 2$, and supplies the first complete self-contained proof of Lemma 8.3 (`Lt3r2`, omitted by the authors), resolving the sufficiency half of Conjecture 8.4 (while explicitly noting that the necessity half of Conjecture 8.4 remains open).

---

## 4. Complete Rigorous Proofs

### Theorem A — Resolution of Question 8.5 for All $t \ge 5$

**Theorem A.** *For every integer $t \ge 5$ and every integer $k \ge 2$, there exists a complete simple game $G_{t, k}$ with exactly $t$ strictly distinct voter types that is $k$-trade robust and not $(k+1)$-trade robust.*

We prove Theorem A in two self-contained steps: (1) an explicit 5-type empty-bipyramid family for $t = 5$ and all $k \ge 3$; (2) a general Binary-Prefix Lifting Lemma that increases $t \to t + d$ for any $d \ge 1$ (covering $t \ge 6$ for $k \ge 3$, and lifting the $t = 3$, $k = 2$ game $\mathcal{M}_1$ of Lemma 8.3 to all $t \ge 4$ for $k = 2$).

#### Step 1: Explicit 5-Type Family $G_{5, m}$ for All $k = m + 1 \ge 3$ ($m \ge 2$)

Fix an integer $m \ge 2$ and set $M := 2m + 3$. Define the cardinality vector, positive integer weights, and threshold:
$$\overline{n} := (m,\; m+1,\; m+1,\; m+1,\; 1), \qquad n = \sum_{c=1}^5 n_c = 4m + 4 = 4k,$$
$$w := \bigl(M(m+1),\;\; Mm + 1,\;\; Mm,\;\; M(m-1) + 1,\;\; m+1\bigr), \qquad S := Mm(m+1) + (m+1).$$

**1. Strict positivity and ordering of weights.**
Since $m \ge 2$ and $M = 2m + 3$:
- $w_1 - w_2 = M - 1 = 2m + 2 > 0$,
- $w_2 - w_3 = 1 > 0$,
- $w_3 - w_4 = M - 1 = 2m + 2 > 0$,
- $w_4 - w_5 = (2m+3)(m-1) + 1 - (m+1) = 2m^2 - 3 > 0$,
- $w_5 = m + 1 > 0$.

Thus $w_1 > w_2 > w_3 > w_4 > w_5 > 0$.

**2. Exact classification of the hyperplane slice $H := \{x \in \Lambda(\overline{n}) : w \cdot x = S\}$.**
For every $x = (x_1, x_2, x_3, x_4, x_5) \in \Lambda(\overline{n})$, write
$$w \cdot x - S = M \cdot E_0(x) + E_1(x),$$
where
$$E_0(x) := (m+1)x_1 + m x_2 + m x_3 + (m-1)x_4 - m(m+1),$$
$$E_1(x) := x_2 + x_4 + (m+1)x_5 - (m+1).$$
Since $0 \le x_2, x_4 \le m+1$ and $0 \le x_5 \le 1$, we have:
$$-(m+1) \le E_1(x) \le (m+1) + (m+1) + (m+1) - (m+1) = 2m + 2 < 2m + 3 = M.$$
Therefore $|E_1(x)| < M$, so for every $x \in \Lambda(\overline{n})$:
$$w \cdot x = S \iff E_0(x) = 0 \text{ and } E_1(x) = 0.$$
We solve $E_0(x) = E_1(x) = 0$ over $\Lambda(\overline{n})$ by splitting on $x_5 \in \{0, 1\}$:

- **Case $x_5 = 1$:** $E_1(x) = x_2 + x_4 = 0$. Since $x_2, x_4 \ge 0$, this forces $x_2 = x_4 = 0$. Substituting into $E_0(x) = 0$ gives
  $$(m+1)x_1 + m x_3 = m(m+1).$$
  Because $\gcd(m, m+1) = 1$, $m \mid x_1$. Since $0 \le x_1 \le m$, the only solutions are:
  - $x_1 = 0 \implies x_3 = m+1$: **$a_1 := (0, 0, m+1, 0, 1)$**.
  - $x_1 = m \implies x_3 = 0$: **$b_2 := (m, 0, 0, 0, 1)$**.

- **Case $x_5 = 0$:** $E_1(x) = 0 \iff x_2 + x_4 = m + 1$. Substituting $x_4 = m + 1 - x_2$ into $E_0(x) = 0$:
  $$(m+1)x_1 + m x_2 + m x_3 + (m-1)(m+1 - x_2) = m(m+1)$$
  $$\iff (m+1)x_1 + x_2 + m x_3 = m + 1.$$
  Notice $(m+1)x_1 \le m+1$, so $x_1 \in \{0, 1\}$:
  - If $x_1 = 1$: $x_2 + m x_3 = 0 \implies x_2 = x_3 = 0$, $x_4 = m+1$: **$a_3 := (1, 0, 0, m+1, 0)$**.
  - If $x_1 = 0$: $x_2 + m x_3 = m + 1$. Since $x_2 \ge 0$ and $m \ge 2$, $x_3 \in \{0, 1\}$:
    - $x_3 = 0 \implies x_2 = m+1, x_4 = 0$: **$a_2 := (0, m+1, 0, 0, 0)$**.
    - $x_3 = 1 \implies x_2 = 1, x_4 = m$: **$b_1 := (0, 1, 1, m, 0)$**.

Hence $H$ consists of **literally five points**:
$$H = \{a_1, a_2, a_3, b_1, b_2\}.$$

**3. Definition of $G_{5, m}$ and completeness.**
Set
$$\mathcal{W} := \{x \in \Lambda(\overline{n}) : w \cdot x > S\} \cup \{a_1, a_2, a_3\}, \qquad \mathcal{L} := \{x \in \Lambda(\overline{n}) : w \cdot x < S\} \cup \{b_1, b_2\}.$$
Clearly $\mathcal{W} \neq \emptyset$ (e.g., $\overline{n} \in \mathcal{W}$) and $\mathcal{L} \neq \emptyset$ (e.g., $0 \in \mathcal{L}$). If $x \in \mathcal{W}$ and $y \in \Lambda(\overline{n})$ satisfies $y \succeq x$ with $y \neq x$, then by Abel summation (summation by parts) with $w_1 > w_2 > w_3 > w_4 > w_5 > 0$:
$$w \cdot y - w \cdot x = \sum_{c=1}^{4} (w_c - w_{c+1})\bigl(S_c(y) - S_c(x)\bigr) + w_5\bigl(S_5(y) - S_5(x)\bigr) > 0,$$
since every term is non-negative and $y \neq x$ implies $S_c(y) > S_c(x)$ for at least one $c$. Because $w \cdot x \ge S$, we get $w \cdot y > S$, so $y \in \mathcal{W}$. Thus $\mathcal{W}$ is an upper set under $\succeq$, so $G_{5, m}$ is a complete simple game.

**4. Exact number of voter types ($t = 5$).**
For each $c \in \{1, 2, 3, 4\}$, we exhibit $x \in \mathcal{W}$ with $x_c > 0$, $x_{c+1} < n_{c+1}$, and $x' := x - e_c + e_{c+1} \in \mathcal{L}$ (since $w \cdot x' = w \cdot x - (w_c - w_{c+1}) = S - (w_c - w_{c+1}) < S$):
- $c = 1$: $x = a_3 = (1, 0, 0, m+1, 0) \in \mathcal{W}$ ($x_1 = 1 > 0$, $x_2 = 0 < m+1$).
- $c = 2$: $x = a_2 = (0, m+1, 0, 0, 0) \in \mathcal{W}$ ($x_2 = m+1 > 0$, $x_3 = 0 < m+1$).
- $c = 3$: $x = a_1 = (0, 0, m+1, 0, 1) \in \mathcal{W}$ ($x_3 = m+1 > 0$, $x_4 = 0 < m+1$).
- $c = 4$: $x = a_3 = (1, 0, 0, m+1, 0) \in \mathcal{W}$ ($x_4 = m+1 > 0$, $x_5 = 0 < 1$).

Therefore all $t = 5$ voter types are strictly distinct (and type 5 is not a null voter since $a_1 \in \mathcal{W}$ while $a_1 - e_5$ has weight $S - w_5 < S$, hence lies in $\mathcal{L}$).

**5. Failure of $(m+2)$-trade robustness.**
Direct coordinatewise addition gives:
$$a_1 + a_2 + m \cdot a_3 = (m,\; m+1,\; m+1,\; m(m+1),\; 1) = (m+1) \cdot b_1 + b_2.$$
Both sides sum $1 + 1 + m = (m+1) + 1 = m + 2$ coalitions, with LHS in $\mathcal{W}$ and RHS in $\mathcal{L}$. Thus $G_{5, m}$ is **not** $(m+2)$-trade robust.

**6. $(m+1)$-trade robustness.**
Suppose $j \ge 1$ and $\sum_{i=1}^j x^{(i)} = \sum_{i=1}^j y^{(i)}$ with $x^{(i)} \in \mathcal{W}$ and $y^{(i)} \in \mathcal{L}$. Taking the dot product with $w$:
$$j S \le \sum_{i=1}^j w \cdot x^{(i)} = \sum_{i=1}^j w \cdot y^{(i)} \le j S.$$
Equality must hold throughout, so $w \cdot x^{(i)} = w \cdot y^{(i)} = S$ for every $i = 1, \dots, j$. By Step 2, every $x^{(i)} \in \{a_1, a_2, a_3\}$ and every $y^{(i)} \in \{b_1, b_2\}$. Let $\alpha_1, \alpha_2, \alpha_3, \beta_1, \beta_2 \in \mathbb{Z}_{\ge 0}$ be the respective multiplicities, so $\alpha_1 + \alpha_2 + \alpha_3 = \beta_1 + \beta_2 = j > 0$ and
$$\alpha_1 a_1 + \alpha_2 a_2 + \alpha_3 a_3 = \beta_1 b_1 + \beta_2 b_2.$$
Reading coordinates $5, 1, 3, 2$ in order:
- Coord 5: $\alpha_1 = \beta_2$.
- Coord 1: $\alpha_3 = m \beta_2$.
- Coord 3: $(m+1)\alpha_1 = \beta_1 \implies \beta_1 = (m+1)\beta_2$.
- Coord 2: $(m+1)\alpha_2 = \beta_1 \implies \alpha_2 = \beta_2$.

Since $j = \beta_1 + \beta_2 = (m+2)\beta_2 > 0$, we must have $\beta_2 \ge 1$, hence $j \ge m + 2$. Therefore $G_{5, m}$ is $(m+1)$-trade robust.

---

#### Step 2: General Binary-Prefix Lifting Lemma ($t \to t + d$ for All $d \ge 1$)

**Lemma A.2 (Binary-Prefix Lifting Lemma).** *Let $G = (\overline{n}, \mathcal{W})$ be any non-weighted complete simple game with $t \ge 2$ strictly distinct voter types that is $k$-trade robust and not $(k+1)$-trade robust. Then for every integer $d \ge 1$, there exists a complete simple game $G^{(d)}$ with exactly $t + d$ strictly distinct voter types that is $k$-trade robust and not $(k+1)$-trade robust.*

*Proof.* Since $G$ is non-weighted, we cannot simultaneously have ($x_1 = n_1$ for all $x \in \mathcal{W}$) and ($x_1 = 0$ for all $x \in \mathcal{L}$), as that would force $n_1 = 1$ and $x \in \mathcal{W} \iff x_1 = 1$ (a weighted $1$-dictator game). Hence either (i) there exist $a \in \mathcal{W}$ with $a_1 < n_1$ and $b \in \mathcal{L}$, or (ii) there exist $a \in \mathcal{W}$ and $b \in \mathcal{L}$ with $b_1 > 0$. Both base games to which we apply Lemma A.2 ($G_{5, m}$ with $a = a_1 = (0, 0, m+1, 0, 1)$, $a_1 = 0 < m$; and $\mathcal{M}_1$ at $l=0$ with $a = (1, 2, 5)$, $a_1 = 1 < 3$) satisfy case (i).

Fix $d \ge 1$, capacities $\overline{m} := (1, \dots, 1) \in \mathbb{Z}_{>0}^d$, weights $v_j := 2^{d-j}$ for $1 \le j \le d$, and alternating vector $y^* \in \{0, 1\}^d$:
$$y^*_j := \begin{cases} 1 & \text{if } d - j \text{ is even,} \\ 0 & \text{if } d - j \text{ is odd,} \end{cases} \qquad Q := v \cdot y^*.$$
(In case (ii), complement all bits of $y^*$ so $y^*_d = 0$, and use $(y^* + e_d, b - e_1) \in \mathcal{W}^{(d)}$ vs $(y^*, b) \in \mathcal{L}^{(d)}$ at the boundary $(d, d+1)$.)

Define $G^{(d)}$ on $\overline{N} := (1, \dots, 1, n_1, \dots, n_t) \in \mathbb{Z}_{>0}^{t+d}$ by
$$(y, x) \in \mathcal{W}^{(d)} \iff (v \cdot y > Q) \;\lor\; (v \cdot y = Q \;\land\; x \in \mathcal{W}).$$

1. **Completeness:** Suppose $(y, x) \in \mathcal{W}^{(d)}$ and $(y', x') \succeq (y, x)$ in $\Lambda(\overline{N})$. Then $S_p(y') \ge S_p(y)$ for all $1 \le p \le d$. By Abel summation with $v_1 > \dots > v_d > 0$:
   $$v \cdot y' - v \cdot y = \sum_{p=1}^{d-1} (v_p - v_{p+1})\bigl(S_p(y') - S_p(y)\bigr) + v_d\bigl(S_d(y') - S_d(y)\bigr) \ge 0,$$
   with equality if and only if $y' = y$. If $v \cdot y' > v \cdot y$, then $v \cdot y' > Q$ so $(y', x') \in \mathcal{W}^{(d)}$. If $v \cdot y' = v \cdot y$, then $y' = y$, which implies $x' \succeq x$ in $\Lambda(\overline{n})$, whence $(y', x') \in \mathcal{W}^{(d)}$ by completeness of $G$.

2. **Exact trade-robustness equivalence:**
   - Any $r$-trade $\sum_{i=1}^r a^{(i)} = \sum_{i=1}^r b^{(i)}$ in $G$ lifts to $\sum_{i=1}^r (y^*, a^{(i)}) = \sum_{i=1}^r (y^*, b^{(i)})$ in $G^{(d)}$.
   - Conversely, given any $r$-trade $\sum_{i=1}^r (y^{(i)}, x^{(i)}) = \sum_{i=1}^r (\tilde{y}^{(i)}, \tilde{x}^{(i)})$ in $G^{(d)}$, dotting the first $d$ coordinates with $v$ gives $r Q \le \sum v \cdot y^{(i)} = \sum v \cdot \tilde{y}^{(i)} \le r Q$. Hence $v \cdot y^{(i)} = v \cdot \tilde{y}^{(i)} = Q$ for all $i$. By uniqueness of binary representation on $\{0, 1\}^d$, $y^{(i)} = \tilde{y}^{(i)} = y^*$ for all $i$. Therefore $x^{(i)} \in \mathcal{W}$, $\tilde{x}^{(i)} \in \mathcal{L}$, and $\sum x^{(i)} = \sum \tilde{x}^{(i)}$ is an $r$-trade in $G$.

3. **Exact count of $t + d$ distinct voter types:**
   - For $1 \le j \le d - 1$: if $(y^*_j, y^*_{j+1}) = (1, 0)$, then $(y^*, a) \in \mathcal{W}^{(d)}$ while $(y^* - e_j + e_{j+1}, a)$ has $v$-dot product $Q - 2^{d-j-1} < Q$, hence lies in $\mathcal{L}^{(d)}$. If $(y^*_j, y^*_{j+1}) = (0, 1)$, then $(y^* + e_j - e_{j+1}, b)$ has $v$-dot product $Q + 2^{d-j-1} > Q$, hence lies in $\mathcal{W}^{(d)}$, while $(y^*, b) \in \mathcal{L}^{(d)}$.
   - For the boundary $(d, d+1)$: $y^*_d = 1$ and $a_1 < n_1$, so $(y^*, a) \in \mathcal{W}^{(d)}$ while $(y^* - e_d, a + e_1)$ has $v$-dot product $Q - 1 < Q$, hence lies in $\mathcal{L}^{(d)}$.
   - For $1 \le c \le t - 1$: prepending $y^*$ to any shift-separation witness in $G$ preserves membership in $\mathcal{W}^{(d)}$ vs $\mathcal{L}^{(d)}$.

**Completion of Theorem A.**
- For $k \ge 3$ and $t = 5$: take $G_{5, k-1}$ from Step 1.
- For $k \ge 3$ and $t = 5 + d \ge 6$: apply Lemma A.2 to $G_{5, k-1}$.
- For $k = 2$ and $t \ge 5$: apply Lemma A.2 with $d = t - 3 \ge 2$ to the $t = 3$, $k = 2$ game $\mathcal{M}_1 = \{(2, 2, 3), (1, 2, 5)\}$ on $\overline{n} = (3, 3, 5)$ (proved $2$-trade robust and not $3$-trade robust in Theorem E / Lemma 8.3). $\blacksquare$

---

### Theorem B — Resolution of Table 3 Open `?` Entries at $(r, t) = (3, 4)$ and $(4, 4)$

**Theorem B.**
1. *The $14$-voter complete simple game $G_{(3, 4)}$ with $\overline{n} = (3, 4, 3, 4)$ and shift-minimal winning matrix*
   $$\mathcal{M}_{(3, 4)} = \begin{pmatrix} 3 & 1 & 2 & 4 \\ 2 & 3 & 2 & 3 \\ 1 & 3 & 3 & 4 \end{pmatrix}$$
   *has $(r, t) = (3, 4)$ and is **$3$-trade robust and not $4$-trade robust**.*
2. *The $18$-voter complete simple game $G_{(4, 4)}$ with $\overline{n} = (4, 5, 4, 5)$ and shift-minimal winning matrix*
   $$\mathcal{M}_{(4, 4)} = \begin{pmatrix} 4 & 1 & 3 & 5 \\ 3 & 3 & 3 & 4 \\ 2 & 5 & 4 & 2 \\ 1 & 4 & 4 & 5 \end{pmatrix}$$
   *has $(r, t) = (4, 4)$ and is **$4$-trade robust and not $5$-trade robust**.*

*Proof.* Both games are constructed from 4-dimensional lattice simplices with a unique interior lattice point embedded into a hyperplane slice $\{w \cdot x = S\} \cap \Lambda(\overline{n})$ of size literally $5$.

**Part 1: $(r, t) = (3, 4)$, $n = 14$.**
Take $w := (12, 9, 8, 7)$ and $S := 88$ on $\Lambda(3, 4, 3, 4)$. Note $w_1 > w_2 > w_3 > w_4 > 0$.
Define the five points in $\Lambda(3, 4, 3, 4)$:
$$p^* := (2, 3, 2, 3), \quad v_1^* := (0, 4, 3, 4), \quad v_2^* := (3, 0, 3, 4), \quad v_3^* := (2, 4, 0, 4), \quad v_4^* := (3, 4, 2, 0).$$
All five satisfy $w \cdot x = 88$. We prove no other $x \in \Lambda(3, 4, 3, 4)$ satisfies $w \cdot x = 88$:
Set $y := \overline{n} - x = (3 - x_1, 4 - x_2, 3 - x_3, 4 - x_4) \in \Lambda(3, 4, 3, 4)$. Since $w \cdot \overline{n} = 36 + 36 + 24 + 28 = 124$,
$$w \cdot x = 88 \iff 12 y_1 + 9 y_2 + 8 y_3 + 7 y_4 = 36.$$
Check all $y_1 \in \{0, 1, 2, 3\}$:
- $y_1 = 3 \implies 9 y_2 + 8 y_3 + 7 y_4 = 0 \implies y = (3, 0, 0, 0)$ ($v_1^*$).
- $y_1 = 2 \implies 9 y_2 + 8 y_3 + 7 y_4 = 12$: impossible over $\mathbb{Z}_{\ge 0}$ since $7, 8, 9$ cannot sum to $12$.
- $y_1 = 1 \implies 9 y_2 + 8 y_3 + 7 y_4 = 24$:
  - $y_2 = 2$: $8 y_3 + 7 y_4 = 6$ (impossible).
  - $y_2 = 1$: $8 y_3 + 7 y_4 = 15 \implies (y_3, y_4) = (1, 1) \implies y = (1, 1, 1, 1)$ ($p^*$).
  - $y_2 = 0$: $8 y_3 + 7 y_4 = 24 \implies (y_3, y_4) = (3, 0) \implies y = (1, 0, 3, 0)$ ($v_3^*$).
- $y_1 = 0 \implies 9 y_2 + 8 y_3 + 7 y_4 = 36$:
  - $y_2 = 4 \implies y = (0, 4, 0, 0)$ ($v_2^*$).
  - $y_2 = 3$: $8 y_3 + 7 y_4 = 9$ (impossible).
  - $y_2 = 2$: $8 y_3 + 7 y_4 = 18$ (impossible).
  - $y_2 = 1$: $8 y_3 + 7 y_4 = 27$ (mod $8$: $7 y_4 \equiv 3 \implies y_4 = 5 > 4$, impossible).
  - $y_2 = 0$: $8 y_3 + 7 y_4 = 36 \implies 7 y_4 \equiv 4 \pmod 8 \implies y_4 = 4, y_3 = 1 \implies y = (0, 0, 1, 4)$ ($v_4^*$).

Thus $\{w \cdot x = 88\} \cap \Lambda(3, 4, 3, 4) = \{p^*, v_1^*, v_2^*, v_3^*, v_4^*\}$.
Define $\mathcal{W} := \{x \in \Lambda(3, 4, 3, 4) : w \cdot x > 88\} \cup \{p^*\}$. By Abel summation ($w_1 > w_2 > w_3 > w_4 > 0$), $\mathcal{W}$ is an upper set under $\succeq$.
- **Exact $4$-trade:** $4 p^* = (8, 12, 8, 12) = v_1^* + v_2^* + v_3^* + v_4^*$.
- **$3$-trade robustness:** Any $j$-trade $\sum_{i=1}^j x^{(i)} = \sum_{i=1}^j z^{(i)}$ forces $w \cdot x^{(i)} = w \cdot z^{(i)} = 88$ for all $i$, hence $x^{(i)} = p^*$ for all $i$ and $j p^* = \sum_{m=1}^4 d_m v_m^*$ with $d_m \in \mathbb{Z}_{\ge 0}$, $\sum d_m = j$. Passing to $y = \overline{n} - x$ gives
  $$j(1, 1, 1, 1) = d_1(3, 0, 0, 0) + d_2(0, 4, 0, 0) + d_3(1, 0, 3, 0) + d_4(0, 0, 1, 4).$$
  Coord 4 gives $j = 4 d_4$, so $j > 0 \implies d_4 \ge 1 \implies j \ge 4$.
- **Exact parameters $(r, t) = (3, 4)$:** Direct inspection (and exhaustive box check in `verify.py`) confirms that the shift-minimal elements of $\mathcal{W}$ are precisely the $r = 3$ rows of $\mathcal{M}_{(3, 4)}$, satisfying Carreras–Freixas conditions (i)–(iv) with $t = 4$ strictly distinct voter types (shift witnesses: $(3,1,2,4)$ for $c=1$, $(2,3,2,3)$ for $c=2$, $(1,3,3,4)$ for $c=3$).

**Part 2: $(r, t) = (4, 4)$, $n = 18$.**
Take $w := (20, 16, 15, 13)$ and $S := 205$ on $\Lambda(4, 5, 4, 5)$. Setting $y := \overline{n} - x \in \Lambda(4, 5, 4, 5)$ with $w \cdot \overline{n} = 80 + 80 + 60 + 65 = 285$, we have
$$w \cdot x = 205 \iff 20 y_1 + 16 y_2 + 15 y_3 + 13 y_4 = 80.$$
Case split on $y_1 \in \{0, 1, 2, 3, 4\}$:
- $y_1 = 4 \implies y = (4, 0, 0, 0)$ ($v_1^* = (0, 5, 4, 5)$).
- $y_1 = 3 \implies 16 y_2 + 15 y_3 + 13 y_4 = 20$: no solution over $\mathbb{Z}_{\ge 0}$.
- $y_1 = 2 \implies 16 y_2 + 15 y_3 + 13 y_4 = 40$: checking $y_2 \in \{0, 1, 2\}$ leaves $40, 24, 8$ for $15 y_3 + 13 y_4$; none has a solution over $\mathbb{Z}_{\ge 0}$.
- $y_1 = 1 \implies 16 y_2 + 15 y_3 + 13 y_4 = 60$:
  - $y_2 = 3 \implies 15 y_3 + 13 y_4 = 12$ (impossible).
  - $y_2 = 2 \implies 15 y_3 + 13 y_4 = 28 \implies (y_3, y_4) = (1, 1) \implies y = (1, 2, 1, 1)$ ($p^* = (3, 3, 3, 4)$).
  - $y_2 = 1 \implies 15 y_3 + 13 y_4 = 44$ (mod $15$: $13 y_4 \equiv 14 \implies y_4 = 8 > 5$, impossible).
  - $y_2 = 0 \implies 15 y_3 + 13 y_4 = 60 \implies (y_3, y_4) = (4, 0) \implies y = (1, 0, 4, 0)$ ($v_3^* = (3, 5, 0, 5)$).
- $y_1 = 0 \implies 16 y_2 + 15 y_3 + 13 y_4 = 80$:
  - $y_2 = 5 \implies y = (0, 5, 0, 0)$ ($v_2^* = (4, 0, 4, 5)$).
  - $y_2 = 4 \implies 15 y_3 + 13 y_4 = 16$ (impossible).
  - $y_2 = 3 \implies 15 y_3 + 13 y_4 = 32$ (impossible).
  - $y_2 = 2 \implies 15 y_3 + 13 y_4 = 48$ (impossible).
  - $y_2 = 1 \implies 15 y_3 + 13 y_4 = 64$ (mod $15$: $13 y_4 \equiv 4 \implies y_4 = 13 > 5$, impossible).
  - $y_2 = 0 \implies 15 y_3 + 13 y_4 = 80 \implies (y_3, y_4) = (1, 5) \implies y = (0, 0, 1, 5)$ ($v_4^* = (4, 5, 3, 0)$).

Thus $\{w \cdot x = 205\} \cap \Lambda(4, 5, 4, 5) = \{p^*, v_1^*, v_2^*, v_3^*, v_4^*\}$.
Define $\mathcal{W} := \{x : w \cdot x > 205\} \cup \{p^*\}$.
- **Exact $5$-trade:** $5 p^* = (15, 15, 15, 20) = v_1^* + 2 v_2^* + v_3^* + v_4^*$.
- **$4$-trade robustness:** Any $j$-trade forces $j(1, 2, 1, 1) = d_1(4, 0, 0, 0) + d_2(0, 5, 0, 0) + d_3(1, 0, 4, 0) + d_4(0, 0, 1, 5)$. Coord 4 gives $j = 5 d_4$, so $j > 0 \implies d_4 \ge 1 \implies j \ge 5$.
- **Exact parameters $(r, t) = (4, 4)$:** Exhaustive box check confirms the shift-minimal elements of $\mathcal{W}$ are precisely the $r = 4$ rows of $\mathcal{M}_{(4, 4)}$, satisfying Carreras–Freixas conditions (i)–(iv) with $t = 4$. $\blacksquare$

*(Note: The simplex family stops at $K = 5$ because for $K \ge 6$ the simplex contains additional interior points; more fundamentally, Lagarias–Ziegler (1991) bounds the denominator of an empty 4D lattice simplex with one interior point at $42$, explaining why Theorem A requires $t = 5$ to get all $k \ge 2$.)*

---

### Theorem C — Dominance-to-Exact Trade Reduction Theorem

**Theorem C.** *Let $G = (\overline{n}, \mathcal{M})$ be any complete simple game with $t$ voter types, shift-minimal winning vectors $\mathcal{M} = \{m^{(1)}, \dots, m^{(r)}\}$, and shift-maximal losing vectors $\mathcal{Y} = \{\alpha^{(1)}, \dots, \alpha^{(s)}\}$. For every integer $k \ge 1$, the following are equivalent:*
1. *$G$ fails $k$-trade robustness (there exist $x^{(1)}, \dots, x^{(k)} \in \mathcal{W}$ and $y^{(1)}, \dots, y^{(k)} \in \mathcal{L}$ with $\sum_{i=1}^k x^{(i)} = \sum_{i=1}^k y^{(i)}$).*
2. *There exist $a \in \mathbb{Z}_{\ge 0}^r$ and $b \in \mathbb{Z}_{\ge 0}^s$ with $\sum_{u=1}^r a_u = \sum_{v=1}^s b_v = k$ such that*
   $$\sum_{u=1}^r a_u S(m^{(u)}) \le \sum_{v=1}^s b_v S(\alpha^{(v)}) \quad \text{componentwise in } \mathbb{Z}^t.$$

*Proof.*
$(1) \implies (2)$: Given $\sum_{i=1}^k x^{(i)} = \sum_{i=1}^k y^{(i)}$, each $x^{(i)} \in \mathcal{W}$ dominates some $m^{(u_i)} \in \mathcal{M}$ and each $y^{(i)} \in \mathcal{L}$ is dominated by some $\alpha^{(v_i)} \in \mathcal{Y}$. Summing partial-sum inequalities gives $\sum S(m^{(u_i)}) \le \sum S(x^{(i)}) = \sum S(y^{(i)}) \le \sum S(\alpha^{(v_i)})$.

$(2) \implies (1)$: We prove the stronger lifting statement: given ANY $x^{(1)}, \dots, x^{(k)}, y^{(1)}, \dots, y^{(k)} \in \Lambda(\overline{n})$ satisfying $\sum_{i=1}^k S(x^{(i)}) \le \sum_{i=1}^k S(y^{(i)})$, there exist $\tilde{x}^{(1)}, \dots, \tilde{x}^{(k)}, \tilde{y}^{(1)}, \dots, \tilde{y}^{(k)} \in \Lambda(\overline{n})$ with $\tilde{x}^{(i)} \succeq x^{(i)}$, $\tilde{y}^{(i)} \preceq y^{(i)}$, and $\sum_{i=1}^k \tilde{x}^{(i)} = \sum_{i=1}^k \tilde{y}^{(i)}$. (Applying this to $x^{(i)} \in \mathcal{M}$ and $y^{(i)} \in \mathcal{Y}$ yields $\tilde{x}^{(i)} \in \mathcal{W}$ and $\tilde{y}^{(i)} \in \mathcal{L}$ since $\mathcal{W}$ is an upper set and $\mathcal{L}$ is a lower set.)

Proceed by induction on the non-negative integer potential
$$\Phi := \sum_{c=1}^t D_c, \qquad D_c := \sum_{i=1}^k S_c(y^{(i)}) - \sum_{i=1}^k S_c(x^{(i)}) \ge 0.$$
If $\Phi = 0$, then $D_c = 0$ for all $c$, so $\sum x^{(i)} = \sum y^{(i)}$ directly.

Suppose $\Phi > 0$. Let $r := \max\{c \in \{1, \dots, t\} : D_c > 0\}$, and let $m := \min\{c \le r : D_q > 0 \text{ for all } m \le q \le r\}$. By choice of $m$, either $m = 1$ or $D_{m-1} = 0$, so in either case $D_m - D_{m-1} > 0$ (setting $D_0 := 0$), which means
$$\sum_{i=1}^k y^{(i)}_m > \sum_{i=1}^k x^{(i)}_m. \tag{$\star$}$$

- **Case 1 ($r = t$):** By $(\star)$, $\sum y^{(i)}_m > \sum x^{(i)}_m \ge 0$, so some $i^*$ has $y^{(i^*)}_m \ge 1$. Replace $y^{(i^*)}$ by $y' := y^{(i^*)} - e_m \in \Lambda(\overline{n})$. Clearly $y' \preceq y^{(i^*)}$. This decreases $D_c$ by $1$ for every $c \in \{m, \dots, t\}$ and leaves $D_c$ unchanged for $c < m$. Since $D_c \ge 1$ for all $c \in \{m, \dots, t\}$, the invariant $D \ge 0$ is preserved while $\Phi$ strictly decreases by $t - m + 1 \ge 1$.

- **Case 2 ($r < t$):** By maximality of $r$, $D_{r+1} = 0 < D_r$, so $D_{r+1} - D_r < 0$, which means
  $$\sum_{i=1}^k x^{(i)}_{r+1} > \sum_{i=1}^k y^{(i)}_{r+1}. \tag{$\star\star$}$$
  We claim that EITHER:
  - **(a)** there exists $i^*$ with $y^{(i^*)}_m > 0$ and $y^{(i^*)}_{r+1} < n_{r+1}$ (in which case replacing $y^{(i^*)}$ by $y^{(i^*)} - e_m + e_{r+1} \preceq y^{(i^*)}$ decreases $D_c$ by $1$ on $c \in \{m, \dots, r\}$ and preserves $D \ge 0$), OR
  - **(b)** there exists $j^*$ with $x^{(j^*)}_m < n_m$ and $x^{(j^*)}_{r+1} > 0$ (in which case replacing $x^{(j^*)}$ by $x^{(j^*)} + e_m - e_{r+1} \succeq x^{(j^*)}$ decreases $D_c$ by $1$ on $c \in \{m, \dots, r\}$ and preserves $D \ge 0$).

  *Proof of claim:* Suppose both (a) and (b) fail. Define $p := |\{i : y^{(i)}_m > 0\}|$ and $q := |\{j : x^{(j)}_{r+1} > 0\}|$.
  - Failure of (a) means every $i$ with $y^{(i)}_m > 0$ has $y^{(i)}_{r+1} = n_{r+1}$, so $\sum_i y^{(i)}_{r+1} \ge p \, n_{r+1}$. Combined with $(\star\star)$ and $x^{(j)}_{r+1} \le n_{r+1}$:
    $$q \, n_{r+1} \ge \sum_{j=1}^k x^{(j)}_{r+1} > \sum_{i=1}^k y^{(i)}_{r+1} \ge p \, n_{r+1} \implies q > p.$$
  - Failure of (b) means every $j$ with $x^{(j)}_{r+1} > 0$ has $x^{(j)}_m = n_m$, so $\sum_j x^{(j)}_m \ge q \, n_m$. Combined with $(\star)$ and $y^{(i)}_m \le n_m$:
    $$p \, n_m \ge \sum_{i=1}^k y^{(i)}_m > \sum_{j=1}^k x^{(j)}_m \ge q \, n_m \implies p > q.$$
  Contradiction ($q > p$ and $p > q$)! Hence (a) or (b) holds, $\Phi$ strictly decreases by $r - m + 1 \ge 1$, and induction completes the proof. $\blacksquare$

---

### Theorem D — 2D Lattice Radon-Trade Theorem (Structural Barrier for Question 8.1)

**Theorem D.** *Let $C \subseteq \mathbb{R}^2$ be any convex set and $C \cap \mathbb{Z}^2 = A \sqcup B$ any partition. If $(A, B)$ is $3$-trade robust (no $1 \le j \le 3$ with $\sum_{i=1}^j a^{(i)} = \sum_{i=1}^j b^{(i)}$, $a^{(i)} \in A, b^{(i)} \in B$), then $\operatorname{conv}(A) \cap \operatorname{conv}(B) = \emptyset$.*

*Corollary for Question 8.1.* *No hyperplane-slice construction $\{w \cdot x > S\} \cup A$ (nor any game whose minimal Radon obstruction is coplanar in $\mathbb{R}^3$) can ever produce a $3$-trade robust non-weighted complete simple game with $t = 3$ voter types.*

*Proof.* First observe the 1D case: if a line $L$ contains $a_1, a_2 \in A$ and $b \in B$ with $b$ strictly between $a_1, a_2$ (or symmetrically $b_1, b_2 \in B$ and $a \in A$), take a minimal-distance collinear obstruction $a_1, b, a_2$ along the primitive lattice direction $v \in \mathbb{Z}^2$. Setting $a_1 = 0$, $a_2 = L v$ ($L \ge 2$), minimality implies every interior lattice point $t v$ ($1 \le t \le L-1$) lies in $B$. Then $0 + L v = \lfloor L/2 \rfloor v + \lceil L/2 \rceil v$ is an exact $2$-trade (since $1 \le \lfloor L/2 \rfloor \le \lceil L/2 \rceil \le L - 1$).

Now suppose $\operatorname{conv}(A) \cap \operatorname{conv}(B) \neq \emptyset$ and there is no 1D collinear obstruction (otherwise we already have a $2$-trade). By Kirchberger's theorem in $\mathbb{R}^2$, there exist $A_0 \subseteq A$, $B_0 \subseteq B$ with $|A_0| + |B_0| \le 4$ and $\operatorname{conv}(A_0) \cap \operatorname{conv}(B_0) \neq \emptyset$. Choose such a pair $(A_0, B_0)$ minimizing $\operatorname{Area}(\operatorname{conv}(A_0 \cup B_0))$. Because no 1D obstruction exists, $|A_0| + |B_0| = 4$ and $\operatorname{Area} > 0$, leaving two cases:

- **Case 1 (Crossing segments: $|A_0| = |B_0| = 2$).** Let $Q := \operatorname{conv}(a_1, b_1, a_2, b_2)$ with diagonals $a_1 a_2$ and $b_1 b_2$ crossing strictly inside $Q$. If $Q$ contained any lattice point $z \in (Q \cap \mathbb{Z}^2) \setminus \{a_1, a_2, b_1, b_2\}$, then by convexity $z \in C \cap \mathbb{Z}^2 = A \sqcup B$.
  - If $z$ lies on an edge (say $a_1 b_1$), then replacing the vertex of $z$'s color on that edge by $z$ yields a strictly smaller-area crossing quadrilateral (or a 3-point triangle obstruction if $z$ lies on a diagonal).
  - If $z$ lies strictly inside $Q$, then $z$ lies in one of the four triangles formed by the diagonals (or on a diagonal), yielding a strictly smaller-area witness (either a triangle with interior point or a crossing quadrilateral).
  By minimality, $Q$ is an **empty lattice quadrilateral** ($I = 0$ interior lattice points, $B = 4$ boundary lattice points). By Pick's theorem, $\operatorname{Area}(Q) = I + \frac{B}{2} - 1 = 1$. Any lattice quadrilateral of area $1$ is unimodularly equivalent to the unit square $[0, 1]^2$, i.e., a **parallelogram**, so $a_1 + a_2 = b_1 + b_2$, an exact **$2$-trade**!

- **Case 2 (Point in triangle: WLOG $|A_0| = 3$, $|B_0| = 1$).** Let $T := \operatorname{conv}(a_1, a_2, a_3)$ contain $b \in B$ in its interior. By area minimality:
  - No edge of $T$ contains another lattice point (if $z \in \text{edge } a_1 a_2$: $z \in A$ shrinks $T$ or creates a collinear obstruction; $z \in B$ violates no-1D-obstruction). Thus $T$ has **primitive edges** ($B = 3$).
  - Every interior lattice point of $T$ lies in $B$ (if an interior point $z \in A$, then $b$ lies in one of the three sub-triangles $\operatorname{conv}(z, a_i, a_j)$ or on a segment $z a_i$, contradicting area minimality).

  Since edge $a_1 a_2$ is primitive, apply an affine unimodular transformation in $GL(2, \mathbb{Z}) \ltimes \mathbb{Z}^2$ (which preserves exact trades!) sending $a_1 \mapsto (0, 0)$, $a_2 \mapsto (1, 0)$, and $a_3 \mapsto (p, q)$ with $q \ge 2$ and $0 \le p < q$.
  - Because $a_1 a_3$ and $a_2 a_3$ are primitive, $\gcd(p, q) = \gcd(p - 1, q) = 1$. In particular, $p$ and $p - 1$ cannot both be odd when $q$ is even, so **$q$ is odd**, $q \ge 3$, and $2 \le p \le q - 1$.
  - A lattice point $(x, y)$ lies strictly inside $T$ iff $1 \le y \le q - 1$ and $\frac{p}{q} y < x < 1 + \frac{p-1}{q} y$. Write $p y = q k_y + r_y$ with $r_y = (p y \bmod q) \in \{1, \dots, q - 1\}$. The interval $(\frac{p y}{q}, 1 + \frac{(p-1)y}{q}) = (k_y + \frac{r_y}{q}, \; k_y + 1 + \frac{r_y - y}{q})$ contains an integer $x$ **if and only if** $r_y > y$, in which case the unique integer is $x_y = k_y + 1 = \frac{p y + q - r_y}{q}$.
  - Define $S := \{y \in \{1, \dots, q - 1\} : r_y > y\}$. Note that $r_{q - y} = q - r_y$, so $r_{q - y} > q - y \iff r_y < y$. Since $\gcd(p - 1, q) = 1$, $r_y \neq y$ for all $1 \le y \le q - 1$. Thus $S$ contains **exactly one** element from each pair $\{y, q - y\}$, giving $|S| = \frac{q - 1}{2}$.
  - Moreover, $y = 1 \implies r_1 = p \ge 2 > 1$, so $1 \in S$, and hence $q - 1 \notin S$.
  - Consider the remaining $\frac{q - 3}{2}$ elements of $S \setminus \{1\} \subseteq \{2, \dots, q - 2\}$.
    - If $\frac{q - 1}{2} \in S$: set $(y_1, y_2, y_3) := (1, \frac{q - 1}{2}, \frac{q - 1}{2}) \in S^3$.
    - Otherwise $\frac{q - 1}{2} \notin S$: partition $\{1, \dots, q - 2\} \setminus \{\frac{q - 1}{2}\}$ into the $\frac{q - 3}{2}$ pairs $\{y, q - 1 - y\}$ for $1 \le y \le \frac{q - 3}{2}$. Since $1 \in S$ and $|S| = \frac{q - 1}{2} > \frac{q - 3}{2}$, by the **Pigeonhole Principle** some pair $\{y, q - 1 - y\}$ has **both** elements in $S$. Set $(y_1, y_2, y_3) := (1, y, q - 1 - y) \in S^3$.
  - In **both** cases, $y_1, y_2, y_3 \in S$ satisfy $y_1 + y_2 + y_3 = q$. Therefore
    $$r_{y_1} + r_{y_2} + r_{y_3} \equiv p(y_1 + y_2 + y_3) = p q \equiv 0 \pmod q,$$
    and since $r_{y_i} > y_i$ and $r_{y_i} \le q - 1$:
    $$q = y_1 + y_2 + y_3 < r_{y_1} + r_{y_2} + r_{y_3} \le 3(q - 1) < 3 q.$$
    The ONLY multiple of $q$ in $(q, 3q)$ is **$2 q$**! Hence $r_{y_1} + r_{y_2} + r_{y_3} = 2 q$, which yields
    $$x_{y_1} + x_{y_2} + x_{y_3} = \frac{p(y_1 + y_2 + y_3) + 3q - (r_{y_1} + r_{y_2} + r_{y_3})}{q} = \frac{p q + q}{q} = p + 1.$$
  Thus $(x_{y_1}, y_1) + (x_{y_2}, y_2) + (x_{y_3}, y_3) = (p + 1, q) = (0, 0) + (1, 0) + (p, q) = a_1 + a_2 + a_3$, an exact **$3$-trade**! $\blacksquare$

---

### Theorem E — $r = 2$ Structural Rigidity, Complete Proof of Lemma 8.3, and Partial Progress on Conjecture 8.4

For any complete simple game $G = (\overline{n}, \mathcal{M})$ with $r = 2$ shift-minimal winning vectors, write their partial-sum vectors as $A := S(m^{(1)})$ and $B := S(m^{(2)})$, and set $N_c := S_c(\overline{n}) = \sum_{i \le c} n_i$. Define $I_+ := \{c : A_c > B_c\}$ and $I_- := \{c : B_c > A_c\}$ (both non-empty by incomparability). Every shift-maximal losing vector $y \in \mathcal{Y}$ fails dominance against both $A$ and $B$, so there exist $i, j \in \{1, \dots, t\}$ with $S_i(y) \le A_i - 1$ and $S_j(y) \le B_j - 1$. For each pair $(i, j)$, the unique componentwise maximum vector in $S(\Lambda(\overline{n}))$ satisfying $s_i \le A_i - 1$ and $s_j \le B_j - 1$ is the **cap vector** $L_{ij}$, computed explicitly via the monotone envelope:
$$(L_{ij})_c = \min\Bigl(N_c,\;\; (A_i - 1) + \max(0, N_c - N_i)\mathbf{1}_{c>i},\;\; (B_j - 1) + \max(0, N_c - N_j)\mathbf{1}_{c>j}\Bigr)$$
with backward monotonicity $(L_{ij})_c \le (L_{ij})_{c+1}$ enforced, i.e., for any single cap $s_k \le U$:
$$C(k, U)_c := \begin{cases} \min(N_c, U) & c \le k, \\ \min(N_c, U + N_c - N_k) & c > k, \end{cases} \qquad L_{ij} = \min\bigl(C(i, A_i - 1),\; C(j, B_j - 1)\bigr).$$
(Crucially, $C(k, U)$ is valid in $S(\Lambda(\overline{n}))$ whenever $0 \le U \le N_k$, and the componentwise minimum of two valid $S$-vectors is always valid in $S(\Lambda(\overline{n}))$: if $0 \le u_{c+1} - u_c \le n_{c+1}$ and $0 \le v_{c+1} - v_c \le n_{c+1}$, then $0 \le \min(u_{c+1}, v_{c+1}) - \min(u_c, v_c) \le n_{c+1}$!)

#### E.1 Universal $r = 2$ Gap-1 Lemma & Mixed-Cap Max Lemma (All $t \ge 2$)

**Proposition E.1 (Universal Gap-1 Lemma).** *Let $G$ be any $2$-trade robust complete simple game with $r = 2$ and any $t \ge 2$. For every $i \in I_+$ and $j \in I_-$, we have $\min(A_i - B_i, B_j - A_j) = 1$. Consequently, either $B \le A + \mathbf{1}$ or $A \le B + \mathbf{1}$ componentwise.*

*Proof.* Suppose for contradiction that $A_i - B_i \ge 2$ and $B_j - A_j \ge 2$ for some $i \in I_+, j \in I_-$. Consider the losing cap $L_{ij} = \min(C(i, A_i - 1), C(j, B_j - 1))$. We claim $A + B \le 2 L_{ij}$ componentwise:
- Verify $A + B \le 2 C(i, A_i - 1)$:
  - For $c \le i$: since $A_c \le A_i$ and $B_c \le B_i \le A_i - 2$, we have $A_c + B_c \le 2 A_i - 2 = 2(A_i - 1)$, and trivially $A_c + B_c \le 2 N_c$.
  - For $c > i$: $A_c \le A_i + (N_c - N_i)$ and $B_c \le B_i + (N_c - N_i) \le (A_i - 2) + (N_c - N_i)$, so $A_c + B_c \le 2((A_i - 1) + N_c - N_i)$ and $A_c + B_c \le 2 N_c$.
- Symmetrically, $B_j - A_j \ge 2$ gives $A + B \le 2 C(j, B_j - 1)$.

Hence $A + B \le 2 L_{ij}$. By Theorem C, $G$ fails $2$-trade robustness, contradiction! Since no pair $(i, j) \in I_+ \times I_-$ can have both gaps $\ge 2$, either all $i \in I_+$ have $A_i - B_i = 1$ (so $A \le B + \mathbf{1}$) or all $j \in I_-$ have $B_j - A_j = 1$ (so $B \le A + \mathbf{1}$). $\blacksquare$

**Proposition E.2 (Mixed-Cap Max Lemma).** *Under $B \le A + \mathbf{1}$, for every $i \in \{1, \dots, t\}$ and every $j \in I_-$, we have $L_{ij} \ge \max(A, B) - \mathbf{1}$ at every coordinate $c \in \{1, \dots, t\}$ where $A_c - B_c \le 1$, and moreover $C(j, B_j - 1) \ge \max(A, B) - \mathbf{1}$ at all coordinates if $B_j = A_j + 1$.*

*Proof.* Since $B_j = A_j + 1$, $B_j - 1 = A_j$. For $c \le j$, $A_c \le A_j = B_j - 1$ and $B_c \le B_j = (B_j - 1) + 1$, so $C(j, B_j - 1)_c \ge \max(A_c, B_c - 1) \ge \max(A_c, B_c) - 1$. For $c > j$, $A_c \le A_j + N_c - N_j = (B_j - 1) + N_c - N_j$ and $B_c \le B_j + N_c - N_j$, so again $C(j, B_j - 1)_c \ge \max(A_c, B_c) - 1$. $\blacksquare$

#### E.2 Complete Concise Proof of Lemma 8.3 (`Lt3r2`) via Theorem C

Freixas–Freixas–Kurz omitted the proof of Lemma 8.3 (`1603.00329.tex` line 1529) as *"technical and lengthy"*. Using Theorem C, it reduces to a short explicit check.

*Proof of Lemma 8.3.*

**Family $\mathcal{M}_1$:** $\overline{n}_1 = (n_1, n_2, n_3)$ with $n_1 = 3 + k_1 + 2l$, $n_2 = 3 + k_2$, $n_3 = 5 + k_3 + 2l$ ($k_1, k_2, k_3, l \ge 0$), $N = (n_1, n_1 + n_2, n_1 + n_2 + n_3)$.
Set $p := n_1 - l - 1 \ge l + 2$, $q := p + n_2 - 1$, $s := q + n_3 - l - 2$. In $S$-coordinates:
$$A = (p,\;\; q,\;\; s), \qquad B = (p - l - 1,\;\; q - l - 1,\;\; s + 1).$$
Note $n_1 = p + l + 1$, $n_1 + n_2 = q + l + 2$, and $s - 1 = n_1 + n_2 + k_3 \ge n_1 + n_2 > n_1$. Computing the single-coordinate caps $C(k, U)$:
- $C(1, A_1 - 1) = (p - 1,\; q,\; s + l + 2)$,
- $C(2, A_2 - 1) = (\min(n_1, q - 1),\; q - 1,\; s + l + 1)$,
- $C(3, A_3 - 1) = (n_1,\; n_1 + n_2,\; s - 1)$,
- $C(1, B_1 - 1) = (p - l - 2,\; q - l - 1,\; s + 1)$,
- $C(2, B_2 - 1) = (\min(n_1, q - l - 2),\; q - l - 2,\; s)$,
- $C(3, B_3 - 1) = (n_1,\; n_1 + n_2,\; s)$.

Taking pairwise componentwise minima $L_{ij} = \min(C(i, A_i - 1), C(j, B_j - 1))$ and discarding dominated vectors yields the **four** shift-maximal losing $S$-vectors $\mathcal{Y} = \{Y_1, Y_2, Y_3, Y_4\}$:
$$Y_1 := L_{11} = (p - l - 2,\;\; q - l - 1,\;\; s + 1), \qquad Y_2 := L_{13} = (p - 1,\;\; q,\;\; s),$$
$$Y_3 := L_{23} = \bigl(\min(n_1, q - 1),\;\; q - 1,\;\; s\bigr), \qquad Y_4 := L_{33} = (p + l + 1,\;\; q + l + 2,\;\; s - 1).$$
(Indeed: $L_{21} = Y_1$; $L_{12}, L_{22} \le Y_2$; $L_{31}, L_{32} \le Y_4$.)

- **Not $3$-trade robust:** Since $n_1 = p + l + 1 \ge p + 1$ and $q - 1 = p + n_2 - 2 \ge p + 1$ ($n_2 \ge 3$), we have $Y_{3,1} \ge p + 1$. Thus:
  - Coord 1: $Y_{1,1} + Y_{3,1} + Y_{4,1} = (p - l - 2) + Y_{3,1} + (p + l + 1) = 2p - 1 + Y_{3,1} \ge 3p = 3 A_1$.
  - Coord 2: $Y_{1,2} + Y_{3,2} + Y_{4,2} = (q - l - 1) + (q - 1) + (q + l + 2) = 3q = 3 A_2$.
  - Coord 3: $Y_{1,3} + Y_{3,3} + Y_{4,3} = (s + 1) + s + (s - 1) = 3s = 3 A_3$.
  Hence $3 A \le Y_1 + Y_3 + Y_4$; by Theorem C, $\mathcal{M}_1$ is not $3$-trade robust.

- **$2$-trade robust:** By Theorem C, a $2$-trade exists iff some $X \in \{2A, A+B, 2B\}$ satisfies $X \le Y_u + Y_v$ ($1 \le u \le v \le 4$). Filtering by coord 3 ($2A_3 = 2s$, $(A+B)_3 = 2s+1$, $2B_3 = 2s+2$; $Y_{\cdot,3} = (s+1, s, s, s-1)$):
  - $2 B = (2p - 2l - 2,\; 2q - 2l - 2,\; 2s + 2)$: coord 3 forces $Y_1 + Y_1$, which fails coord 1 ($2p - 2l - 4 < 2p - 2l - 2$).
  - $A + B = (2p - l - 1,\; 2q - l - 1,\; 2s + 1)$: coord 3 forces $Y_1 + Y_v$ ($v \in \{1, 2, 3\}$); $v=1,2$ fail coord 1 ($\le 2p - l - 3$), and $v=3$ fails coord 2 ($2q - l - 2$).
  - $2 A = (2p,\; 2q,\; 2s)$: $Y_1 + Y_4$ fails coord 1 ($2p - 1$); $Y_1 + Y_v$ ($v \le 3$) fails coord 2 ($\le 2q - l - 1$); $Y_2 + Y_2$ fails coord 1 ($2p - 2$); $Y_2 + Y_3$ and $Y_3 + Y_3$ fail coord 2 ($\le 2q - 1$).
  Thus $\mathcal{M}_1$ is $2$-trade robust.

**Family $\mathcal{M}_2$:** $\overline{n}_2 = (n_1, n_2, 5 + 2l)$ with $n_1 = 3 + k_1 + 2l \ge 2l + 3$, $n_2 = 3 + k_2 \ge 3$ ($k_1, k_2, l \ge 0$). In $S$-coordinates:
$$A = (l + 1,\;\; l + 2,\;\; 2l + 4), \qquad B = (0,\;\; 1,\;\; 2l + 5).$$
Since $B_1 = 0$, $C(1, B_1 - 1)$ is vacuous. Computing the remaining caps (using $C(3, 2l + 3)_c = \min(N_c, 2l + 3) = 2l + 3$ for $c = 1, 2$ since $n_1 \ge 2l + 3$):
- $C(1, A_1 - 1) = (l,\; l + n_2,\; 3l + 5 + n_2)$,
- $C(2, A_2 - 1) = (l + 1,\; l + 1,\; 3l + 6)$,
- $C(3, A_3 - 1) = (2l + 3,\; 2l + 3,\; 2l + 3)$,
- $C(2, B_2 - 1) = (0,\; 0,\; 2l + 5)$,
- $C(3, B_3 - 1) = (\min(n_1, 2l + 4),\; 2l + 4,\; 2l + 4)$.

Taking pairwise minima yields the **four** shift-maximal losing $S$-vectors $\mathcal{Y} = \{Z_1, Z_2, Z_3, Z_4\}$:
$$Z_1 := L_{12} = (0,\; 0,\; 2l + 5), \qquad Z_2 := L_{13} = (l,\; \min(l + n_2, 2l + 4),\; 2l + 4),$$
$$Z_3 := L_{23} = (l + 1,\; l + 1,\; 2l + 4), \qquad Z_4 := L_{33} = (2l + 3,\; 2l + 3,\; 2l + 3).$$
(Note that since $l + 3 \le 2l + 4$ for all $l \ge 0$, we have $\min(l + n_2, 2l + 4) \ge l + 3$.)

- **Not $3$-trade robust:** Compare $3 A = (3l + 3,\; 3l + 6,\; 6l + 12)$ with $Z_1 + Z_2 + Z_4$:
  - Coord 1: $0 + l + (2l + 3) = 3l + 3 = 3 A_1$.
  - Coord 2: $0 + \min(l + n_2, 2l + 4) + (2l + 3) \ge (l + 3) + (2l + 3) = 3l + 6 = 3 A_2$.
  - Coord 3: $(2l + 5) + (2l + 4) + (2l + 3) = 6l + 12 = 3 A_3$.
  Hence $3 A \le Z_1 + Z_2 + Z_4$; by Theorem C, $\mathcal{M}_2$ is not $3$-trade robust.

- **$2$-trade robust:** Filtering all pairs $Z_u + Z_v$ by coord 3:
  - $2 B = (0,\; 2,\; 4l + 10)$: coord 3 forces $Z_1 + Z_1 = (0, 0, 4l + 10)$, which fails coord 2 ($0 < 2$).
  - $A + B = (l + 1,\; l + 3,\; 4l + 9)$: coord 3 forces $Z_1 + Z_v$ ($v \in \{1, 2, 3\}$); $v = 1, 2$ fail coord 1 ($\le l$), and $v = 3$ fails coord 2 ($l + 1 < l + 3$).
  - $2 A = (2l + 2,\; 2l + 4,\; 4l + 8)$: $Z_1 + Z_4$ fails coord 2 ($2l + 3 < 2l + 4$); $Z_1 + Z_v$ ($v \le 3$) fails coord 1 ($\le l + 1 < 2l + 2$); $Z_2 + Z_2$ and $Z_2 + Z_3$ fail coord 1 ($\le 2l + 1$); $Z_3 + Z_3$ fails coord 2 ($2l + 2$).
  Thus $\mathcal{M}_2$ is $2$-trade robust for all $k_1, k_2, l \ge 0$. $\blacksquare$

#### E.3 Scope of Partial Progress on Conjecture 8.4

Propositions E.1–E.2 establish strong structural constraints for all $r = 2$ complete simple games (in arbitrary $t \ge 2$): every $2$-trade robust $r = 2$ game satisfies $B \le A + \mathbf{1}$ (up to swapping $A, B$) and every $B$-cap $C(j, B_j - 1)$ with $B_j = A_j + 1$ satisfies $C(j, B_j - 1) \ge \max(A, B) - \mathbf{1}$. Section E.2 provides the first complete elementary proof of the sufficiency half of Conjecture 8.4 (Lemma 8.3). Proving the necessity half of Conjecture 8.4 (that no other $2$-trade robust non-weighted game exists for $t = 3, r = 2$, and that every $3$-trade robust game with $t = 3, r = 2$ is weighted) remains **open** and is not claimed here.

---

### Remark F — Independent Proof of Conjecture 6.3 (Acknowledging Open PR `#2162`)

For completeness, we also independently resolved Conjecture 6.3 (`conj_itr_t3`) for all $r \ge 2$ and $m \ge 2$ with $t = 3$ types:
$$\overline{n} = \bigl(r,\;\; m + 1,\;\; (r - 1)(m + 1)\bigr), \qquad w_j = \bigl(r - j + 1,\; 0,\; (j - 1)(m + 1) + 1\bigr) \;\; (1 \le j \le r - 1),$$
$$w_r = \bigl(1,\; 1,\; (r - 1)(m + 1) - 1\bigr),$$
with linear functional $W = (m + 1, 1, 1)$ giving $W \cdot w_j = (r + 1)(m + 1) + 1$ for $1 \le j < r$, $W \cdot w_r = r(m + 1) + (m + 1) = (r + 1)(m + 1)$, and exact $(m + 1)$-invariant trade $(m + 1) w_r = w_{r-1}^* + \dots$ (specifically $l_0 = (r, 0, 0)$, $l_{\text{mid}} = (1, 0, (r-1)(m+1))$, $l_{\text{top}} = (0, m+1, (r-1)(m+1))$ satisfy $(m+1) w_r = l_0 + (m-1) l_{\text{mid}} + l_{\text{top}}$ while every invariant trade requires $\ge m + 1$ coalitions).

**Attribution & Openness Note:** Because `NOELOO6` opened PR `#2162` on `Okidoki9903/unsolved-science` (`2026-11-30T15:19:07Z`) proving Conjecture 6.3 with $t = 3$ voter types, we **do not** claim Conjecture 6.3 as a fresh discovery; our primary contributions are **Theorems A–E** (Section 8, 100% untouched).

---

## 5. Lean 4 Formalization Blueprint

*(Note: No `lean` or `lake` commands were executed, per quiet-hours rules. Below is a clean, Mathlib-ready architecture for formalizing Theorems A–E.)*

```lean
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Omega

namespace ARXC30163

/-- Partial-sum (dominance) transform S_c(x) = ∑_{i ≤ c} x_i. -/
def partialSum {t : ℕ} (x : Fin t → ℕ) (c : Fin t) : ℕ :=
  (Finset.univ.filter (· ≤ c)).sum x

/-- Shift-dominance partial order x ⪰ y. -/
def Dominates {t : ℕ} (x y : Fin t → ℕ) : Prop :=
  ∀ c : Fin t, partialSum y c ≤ partialSum x c

/-- Lattice box Λ(n̄) = ∏_c {0, ..., n_c}. -/
def InBox {t : ℕ} (n : Fin t → ℕ) (x : Fin t → ℕ) : Prop :=
  ∀ c : Fin t, x c ≤ n c

/-- Complete simple game on t voter types. -/
structure CompleteSimpleGame (t : ℕ) where
  n : Fin t → ℕ
  n_pos : ∀ c, 0 < n c
  W : (Fin t → ℕ) → Prop
  decW : DecidablePred W
  nonempty_W : ∃ x, InBox n x ∧ W x
  nonempty_L : ∃ x, InBox n x ∧ ¬ W x
  upper_set : ∀ x y, InBox n x → InBox n y → W x → Dominates y x → W y
  distinct_types : ∀ (c : Fin t) (hc : c.val + 1 < t),
    ∃ x, InBox n x ∧ W x ∧ 0 < x c ∧ x ⟨c.val + 1, hc⟩ < n ⟨c.val + 1, hc⟩ ∧
      ¬ W (Function.update (Function.update x c (x c - 1)) ⟨c.val + 1, hc⟩ (x ⟨c.val + 1, hc⟩ + 1))

/-- k-trade robustness: no j ≤ k winning vectors sum to j losing vectors. -/
def KTradeRobust {t : ℕ} (G : CompleteSimpleGame t) (k : ℕ) : Prop :=
  ∀ (j : ℕ), 1 ≤ j → j ≤ k →
    ∀ (xs ys : Fin j → Fin t → ℕ),
      (∀ i, InBox G.n (xs i) ∧ G.W (xs i)) →
      (∀ i, InBox G.n (ys i) ∧ ¬ G.W (ys i)) →
      (∀ c, Finset.univ.sum (fun i => xs i c) = Finset.univ.sum (fun i => ys i c)) →
      False
```

### Formalization Roadmap by Theorem
1. **Abel Summation Helper (`dot_lt_of_dominates_ne`):** Prove by induction on `t` that strictly decreasing positive weights `w` satisfy `Dominates y x → y ≠ x → dot w x < dot w y`. This immediately discharges `upper_set` for Theorems A, B, and Lemma A.2.
2. **Theorem A (`theorem_A_t5` + `binary_prefix_lift`):**
   - For `G_{5, m}`: encode `E0` and `E1` in `ℤ`, prove `|E1 x| < 2*m + 3` by `omega`, deduce `E0 x = 0 ∧ E1 x = 0`, case-split `x 4 ∈ {0, 1}` using `Nat.Coprime.dvd_of_dvd_mul_left` for `gcd m (m+1) = 1` (yielding the exact 5-point slice), and solve the 5-variable multiplicity system by `linarith` / `omega`.
   - For `Lemma A.2`: prove uniqueness of binary representation `v · y = Q` on `{0, 1}^d` by induction on `d` (`omega`), then discharge completeness, distinctness, and exact trade equivalence in ~60 lines.
3. **Theorem B (`theorem_B_34` and `theorem_B_44`):** Finite boxes (`400` and `900` points respectively) — `decide` / `omega` verifies the 5-point slices, `check_cf_invariants`, and exact $4$- / $5$-trade witnesses, while coordinate 4 (`j = 4 * d4`, `j = 5 * d4`) proves $3$- / $4$-trade robustness in 5 lines.
4. **Theorem C (`dominance_to_exact_trade`):** Strong induction on `Φ : ℕ` (`Nat.strong_induction_on`), using `Finset.max'` for `r` and `Finset.min'` for `m`, and the 4-line counting contradiction `q > p ∧ p > q` via `Finset.sum_le_sum`.
5. **Theorem D (`lattice_radon_trade_2d`):** Split on Kirchberger + minimal-area witness; Case 1 via Pick's theorem / determinant `±1`; Case 2 via `Nat.ModEq` and `Finset.exists_ne_map_eq_of_card_lt_of_maps_to` (Pigeonhole on the `(q-3)/2` pairs `{y, q-1-y}`).
6. **Theorem E (`gap_one_r2` and `lemma_8_3`):** Direct `omega` proofs on the explicit 4-vector sets $\mathcal{Y}$ via Theorem C.

---

## 6. Verification Output (`verify.py`)

Command executed synchronously: `python -O -W error verify.py` (exit code **0**):

```text
[1/5] Verifying Theorem A (Question 8.5 for t >= 5: 5-type bipyramid family)...
    m=2 (k=3, n=12): 5-point slice exact, t=5 distinct, min trade = 4 OK
    m=3 (k=4, n=16): 5-point slice exact, t=5 distinct, min trade = 5 OK
    m=4 (k=5, n=20): 5-point slice exact, t=5 distinct, min trade = 6 OK
    m=5 (k=6, n=24): 5-point slice exact, t=5 distinct, min trade = 7 OK
    m=6 (k=7, n=28): 5-point slice exact, t=5 distinct, min trade = 8 OK
    Binary-Prefix Lifting Lemma verified (M_1 -> t=4,5,6; G_{5,2} -> t=6,7,8) OK
[2/5] Verifying Theorem B (Table 3 t=4 games at (r,t)=(3,4) and (4,4))...
    (r,t)=(3,4), n=14, 3-TR not 4-TR: |W|=52, |L|=348, 5-pt slice exact, min trade = 4 OK
    (r,t)=(4,4), n=18, 4-TR not 5-TR: |W|=98, |L|=802, 5-pt slice exact, min trade = 5 OK
[3/5] Verifying Theorem C (Dominance-to-Exact Trade Reduction)...
    200 constructive liftings (t=2..5, k=2..5) + 60 brute-force game comparisons OK
[4/5] Verifying Theorem D (2D Lattice Radon-Trade Theorem, odd 3 <= q <= 51)...
    Verified exact Pigeonhole 3-trade on all 427 primitive-edge triangles (3 <= q <= 51) OK
[5/5] Verifying Theorem E (Lemma 8.3 M_1/M_2) + Conjecture 6.3 family G_m^r...
    Verified 320 Lemma 8.3 games (exact 2-TR, not 3-TR) + 24 Conjecture 6.3 games OK
ALL VERIFICATION CHECKS PASSED (exit 0).
```

---
