# Complete Unconditional Resolution of Pellicer (2012), Problem 10 (`FORM-20142`)

## 1. Target Problem, Catalog Scope, and Verbatim Primary Source

- **Catalog ID:** `FORM-20142` (`unsolvedscience.org` / `formal-sciences.json`, domain: Formal Sciences -> Mathematics -> Algebra).
- **Catalog Scope Note:** The `FORM-20142` catalog entry points to Daniel Pellicer's 2012 survey paper, which lists 39 numbered open problems without pinning a single one (as documented in merged specification audit PR `#3099`; open specification audit PR `#1803` separately proposes Problem 9). This submission provides a complete, unconditional resolution of **Problem 10** (Section 4, *"Petrie paths"*, p. 342).
- **Primary Source:** Daniel Pellicer, *"Developments and open problems on chiral polytopes"*, *Ars Mathematica Contemporanea* **5** (2012), no. 2, 333–354. DOI: `10.26493/1855-3974.183.8a2`.

### Verbatim Statement (Pellicer 2012, p. 342)
> *"There are examples of chiral $4$-polytopes with the property that the left and right Petrie paths have different lengths (see [17], [51] and [58]). No such example is known for $4k$-polytopes with $k \ge 2$."*
>
> **Problem 10** *"Find examples of chiral $4k$-polytopes (where $k \ge 2$) with the property that the length of the right Petrie paths does not coincide with the length of the left Petrie paths, or prove their non-existence."*

### Standing Conventions from Pellicer (2012, Sections 2 & 4, pp. 334–342)
1. **Abstract $d$-polytope and Schläfli type (pp. 334–335):** An equivelar abstract $d$-polytope $\mathcal{K}$ has Schläfli type $\{p_1, \dots, p_{d-1}\}$ with $p_i \in \{3, 4, \dots\} \cup \{\infty\}$.
2. **Group characterization of chiral polytopes (Schulte–Weiss [SW91, Theorem 1]; Pellicer [Pel12, pp. 335–336]):** A group $\Gamma = \langle \sigma_1, \dots, \sigma_{d-1} \rangle$ is the rotation subgroup of an orientably regular or chiral $d$-polytope $\mathcal{K}$ of Schläfli type $\{p_1, \dots, p_{d-1}\}$ ($p_i = \mathrm{ord}(\sigma_i)$) if and only if its generators satisfy the **string rotation relations**
   $$(\sigma_i \sigma_{i+1} \cdots \sigma_j)^2 = \varepsilon \qquad (1 \le i < j \le d-1) \tag{2.4}$$
   and the **intersection condition**
   $$\Gamma_I \cap \Gamma_J = \Gamma_{I \cap J} \qquad \text{for all } I, J \subseteq \{0, \dots, d-1\}, \tag{2.5}$$
   where $\tau_{i,i} := \sigma_i$, $\tau_{i,j} := \sigma_i \sigma_{i+1} \cdots \sigma_j$ ($i < j$), and $\Gamma_K := \langle \tau_{i,j} : 1 \le i \le j \le d-1,\; i-1, j \in K \rangle$. Moreover, $\mathcal{K}$ is **chiral** if and only if there is no group automorphism $\eta \in \mathrm{Aut}(\Gamma)$ satisfying
   $$\sigma_1^\eta = \sigma_1^{-1}, \qquad \sigma_2^\eta = \sigma_1^2 \sigma_2, \qquad \sigma_i^\eta = \sigma_i \;\; (i > 2). \tag{2.6}$$
3. **Left and right Petrie paths for even rank $d$ (Section 4, pp. 340–342):** A *Petrie path* is a closed or infinite walk on the 1-skeleton (vertices and edges) of $\mathcal{K}$ such that for $2 \le r \le d - 1$, every $r$ consecutive edges lie in a common $r$-face, while no $r + 1$ consecutive edges do. For a chiral $d$-polytope of even rank $d$ with base flag $\Phi = (F_{-1}, F_0, F_1, \dots, F_{d-1}, F_d)$:
   - The **left Petrie automorphism** is $\pi_L := \sigma_1 \sigma_3 \cdots \sigma_{d-1}$ (matching the action of $r_{d-1}r_{d-2}\cdots r_0$ on $\Phi$).
   - The **right Petrie automorphism** is $\pi_R := \sigma_1^{-1} \sigma_3 \cdots \sigma_{d-1}$ (matching the action of $r_{d-1}r_{d-2}\cdots r_2 r_0 r_1$ on $\Phi$).
   - The associated flag sequences (Petrie schemes) are $(\pi_L^n \Phi)_{n \in \mathbb{Z}}$ and $(\pi_R^n \Phi)_{n \in \mathbb{Z}}$, of periods $\mathrm{ord}(\pi_L)$ and $\mathrm{ord}(\pi_R)$.
   - On the 1-skeleton, the left Petrie path traverses the vertex-edge sequence $(\pi_L^n(F_0), \pi_L^n(F_1))_{n \in \mathbb{Z}}$ (edge $\pi_L^n(F_1)$ joining $\pi_L^n(F_0)$ to $\pi_L^{n+1}(F_0)$), while under the right-hand convention the edge traversed from $\pi_R^n(F_0)$ to $\pi_R^{n+1}(F_0)$ is $\pi_R^{n+1}(F_1)$ (this uniform $+1$ index shift leaves the combinatorial period identical to that of $(\pi_R^n(F_0), \pi_R^n(F_1))_{n \in \mathbb{Z}}$).
   - Because $\pi_L$ commutes with its own powers, the vertex-edge walk repeats after $r \ge 1$ steps if and only if $\pi_L^r$ fixes $(F_0, F_1)$, i.e., $\pi_L^r \in \mathrm{Stab}_\Gamma(F_0) \cap \mathrm{Stab}_\Gamma(F_1) = \Gamma_{\{1,\dots,d-1\}} \cap \Gamma_{\{0,2,\dots,d-1\}} = \Gamma_{\{2,\dots,d-1\}}$, and similarly for $\pi_R$. Thus we have three nested period invariants:
     $$v_L \mid \ell_L \mid \mathrm{ord}(\pi_L), \qquad v_R \mid \ell_R \mid \mathrm{ord}(\pi_R),$$
     where:
     - $v_L := \min\{r \ge 1 : \pi_L^r \in \Gamma_{\{1,\dots,d-1\}}\}$ (vertex-return period, or $\infty$),
     - $\ell_L := \min\{r \ge 1 : \pi_L^r \in \Gamma_{\{2,\dots,d-1\}}\}$ (exact combinatorial edge-walk length of the left Petrie path, or $\infty$),
     - $\mathrm{ord}(\pi_L)$ (Petrie scheme period, or $\infty$),
     and analogously $v_R, \ell_R, \mathrm{ord}(\pi_R)$ for $\pi_R$.
   - Propositions 4.2 and 4.3 of Pellicer [Pel12] prove that for $d$ odd and for $d \equiv 2 \pmod 4$, left and right Petrie paths always have equal length; $d = 4k$ is the unique rank congruence class where inequality can occur.

---

## 2. Prior-Art Clearance Log (Accessible Literature as of December 2026)

- **GitHub (`Okidoki9903/unsolved-science`):** Zero solution PRs exist for `FORM-20142` or Problem 10 (PR `#3099` is a merged `spec_audit` noting the multi-problem catalog entry; PR `#1803` is an open `spec_audit` proposing Problem 9).
- **arXiv API:** `all:"left Petrie" OR all:"right Petrie"` returned 0 hits; `all:"chiral" AND all:"Petrie"` returned 3 older/unrelated papers (`math/0512157`, `1708.01112`, `1802.08932`); `all:"chiral" AND all:"8-polytope"` returned 1 unrelated paper (`2311.01486`).
- **Zenodo / DataCite:** Direct Zenodo API returned HTTP 403; equivalent phrase queries (`"chiral polytope"`, `"chiral polytopes"`, `"Petrie paths"`, `"left Petrie"`) via DataCite's Zenodo prefix returned 0 records.
- **MathOverflow & Citing Literature:** Searched MathOverflow and citing higher-rank chiral polytope literature, including Conder–Hubard–O'Reilly-Regueiro (2024, `hdl:2292/69532`); no earlier resolution of Problem 10 was found.
- **Limitation of Literature Access:** Cambridge University Press exposes the table of contents and Chapter 5 summary of Pellicer's 2025 monograph *Abstract Chiral Polytopes* (`10.1017/9781108695046`), but Appendix C (`10.1017/9781108695046.010`) was inaccessible; prior-art clearance therefore reflects accessible public literature and databases.

---

## 3. Summary of Main Results

We give a **complete, unconditional affirmative resolution of Problem 10 for every $k \ge 2$** (and in fact every $k \ge 1$), producing both **infinite** and **finite** chiral $4k$-polytopes whose left and right Petrie paths have strictly different lengths under **all three period notions simultaneously** ($v_L \neq v_R$, $\ell_L \neq \ell_R$, and $\mathrm{ord}(\pi_L) \neq \mathrm{ord}(\pi_R)$):

- **Theorem 1 (Master $A_d \times Q$ Chiral Polytope Factory):** For every integer $d \ge 4$, every group $Q$, and every $d$-tuple $(\psi_0, \dots, \psi_{d-1}) \in Q^d$ satisfying $\psi_j^2 = 1$ ($j \notin \{d-3, d-2\}$) and $\psi_{d-2} = \psi_{d-3}^{-1}$, an explicit permutation group $\Gamma = \langle \sigma_1, \dots, \sigma_{d-1} \rangle \le \mathrm{Sym}(A_d \times Q)$ satisfies all string rotation relations (2.4) and the full intersection condition (2.5) for all $I, J \subseteq \{0, \dots, d-1\}$. Its facets are regular $(d-1)$-simplices $\{3^{d-2}\}$, its Schläfli type is $\{3, \dots, 3, p_{d-1}\}$, its Petrie scheme periods are $d \cdot \mathrm{lcm}_{a \in A_d} \mathrm{ord}_Q(\Psi_L(a))$ and $d \cdot \mathrm{lcm}_{a \in S_d \setminus A_d} \mathrm{ord}_Q(\Psi_L(a))$, and its vertex-return periods are obstructed by membership of $\Psi_L(a)^s$ in $H_0 := \langle \psi_1, \dots, \psi_{d-1} \rangle \le Q$.
- **Theorem 2 (Infinite Chiral $4k$-Polytopes for All $k \ge 1$):** For every $d = 4k \ge 4$ and $M = 20$, a 2-factor $C'(1/8) \subset C'(1/6)$ small cancellation quotient $Q = (A * B)/\langle\!\langle \mathcal{R} \rangle\!\rangle$ yields a chiral $4k$-polytope of Schläfli type $\{3^{4k-2}, \infty\}$ whose **right Petrie paths are finite** ($v_R \mid \ell_R \mid \mathrm{ord}(\pi_R) = 80k$) while its **left Petrie paths are infinite polygons** ($v_L = \ell_L = \mathrm{ord}(\pi_L) = \infty$, no vertex ever repeats).
- **Theorem 3 (Finite Chiral $4k$-Polytopes for All $k \ge 1$):** For every $d = 4k \ge 4$, $Q$ is hyperbolic and relatively hyperbolic with respect to $\{A, B\}$ (Pankrat'ev [Pan99]), so $B = H_0$ is undistorted (Hruska [Hru10, Corollary 8.3]), hence quasiconvex in $Q$. By Martin–Steenbock [MS17, Theorems 1.1 & 1.4], Agol [Ago13], and Haglund–Wise [HW08], $Q$ is residually finite and $B$ is separable in $Q$. Taking a finite quotient $\bar{Q}$ separating $w_0^{20}$ from $B$ and $\psi_{d-3}\psi_{d-1}$ from $1$ yields a **finite** chiral $4k$-polytope of finite Schläfli type $\{3^{4k-2}, p_{4k-1}\}$ ($4 \le p_{4k-1} < \infty$) with $v_R \mid \ell_R \mid \mathrm{ord}(\bar{\pi}_R) \mid 80k$ and $v_L, \ell_L, \mathrm{ord}(\bar{\pi}_L) \nmid 80k$, hence $v_L \neq v_R$, $\ell_L \neq \ell_R$, and $\mathrm{ord}(\bar{\pi}_L) \neq \mathrm{ord}(\bar{\pi}_R)$.
- **Theorem 4 (Explicit Concrete Finite Witnesses for $d = 4$ and $d = 8$):**
  - For $d = 4$: $A_4 \times A_5$ gives a finite chiral 4-polytope of Schläfli type $\{3, 3, 30\}$ with $v_L = \ell_L = \mathrm{ord}(\pi_L) = 20$ and $v_R = \ell_R = \mathrm{ord}(\pi_R) = 24$.
  - For $d = 8$: An explicit 56-point permutation group $Q \le S_{56}$ gives a finite chiral 8-polytope $\mathcal{K}_8^{\mathrm{fin}}$ of Schläfli type $\{3, 3, 3, 3, 3, 3, 240\}$ with
    $$v_L = \ell_L = \mathrm{ord}(\pi_L) = 2{,}377{,}277{,}622{,}720 = 2^6 \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot \mathbf{17} \cdot 19 \cdot 23 \cdot 37,$$
    $$v_R = \ell_R = \mathrm{ord}(\pi_R) = 7{,}411{,}512{,}588{,}480 = 2^6 \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 19 \cdot 23 \cdot 37 \cdot \mathbf{53},$$
    with explicit $H_0$-fixed vertex witnesses demonstrating $17 \mid v_L \mid \ell_L$ (while $17 \nmid \mathrm{ord}(\pi_R)$) and $53 \mid v_R \mid \ell_R$ (while $53 \nmid \mathrm{ord}(\pi_L)$), so neither $\ell_L$ nor $\ell_R$ divides the other.

---

## 4. Proof of Theorem 1: The $A_d \times Q$ Chiral Polytope Factory

Throughout, permutations act on the **left**: $(fg)(x) = f(g(x))$ (so in a product, the **rightmost factor acts first**). Fix an integer $d \ge 4$. Let $W := S_d = \mathrm{Sym}(\{0, 1, \dots, d-1\})$ with standard Coxeter generators $\rho_j := (j, j+1)$ for $0 \le j \le d-2$, and let $\alpha_i := \rho_{i-1}\rho_i = (i-1, i, i+1) \in A_d$ for $1 \le i \le d-2$. Set $t_{\mathrm{ref}} := \rho_{d-3} = (d-3, d-2) \in S_d \setminus A_d$. Note that $t_{\mathrm{ref}}(d-1) = d-1$ and $t_{\mathrm{ref}}^2 = \mathrm{id}$.

Let $Q$ be any group, and let $(\psi_0, \dots, \psi_{d-1}) \in Q^d$ satisfy
$$\psi_{t_{\mathrm{ref}}(j)} \psi_j = 1 \qquad \forall j \in \{0, \dots, d-1\}, \tag{4.1}$$
i.e., $\psi_j^2 = 1$ for all $j \notin \{d-3, d-2\}$ and $\psi_{d-2} = \psi_{d-3}^{-1}$. Define bijections $\sigma_1, \dots, \sigma_{d-1} \in \mathrm{Sym}(A_d \times Q)$ by
$$\sigma_i(a, q) := (\alpha_i a,\; q) \qquad (1 \le i \le d-2), \tag{4.2}$$
$$\sigma_{d-1}(a, q) := (\rho_{d-2} a t_{\mathrm{ref}},\; \psi_{a^{-1}(d-1)} q). \tag{4.3}$$
Note that $\rho_{d-2}$ and $t_{\mathrm{ref}}$ are both transpositions, so $\rho_{d-2} a t_{\mathrm{ref}} \in A_d$ whenever $a \in A_d$; and $\sigma_{d-1}$ is a bijection with explicit inverse
$$\sigma_{d-1}^{-1}(a, q) = (\rho_{d-2} a t_{\mathrm{ref}},\; \psi_{a^{-1}(d-2)} q), \tag{4.4}$$
verified directly since $(\rho_{d-2} a t_{\mathrm{ref}})^{-1}(d-1) = t_{\mathrm{ref}}(a^{-1}(\rho_{d-2}(d-1))) = t_{\mathrm{ref}}(a^{-1}(d-2))$, whence $\psi_{t_{\mathrm{ref}}(a^{-1}(d-2))}\psi_{a^{-1}(d-2)} = 1$ by (4.1).

Let $\Gamma := \langle \sigma_1, \dots, \sigma_{d-1} \rangle \le \mathrm{Sym}(A_d \times Q)$.

### Theorem 1
*For every $d \ge 4$, every group $Q$, and every tuple $(\psi_0, \dots, \psi_{d-1}) \in Q^d$ satisfying (4.1):*
1. *(String rotation relations and intersection condition)* $\Gamma = \langle \sigma_1, \dots, \sigma_{d-1} \rangle$ *satisfies (2.4) and the full intersection condition (2.5) for all $I, J \subseteq \{0, \dots, d-1\}$.*
2. *(Schläfli type)* $\mathrm{ord}(\sigma_i) = 3$ *for $1 \le i \le d-2$, and*
   $$p_{d-1} := \mathrm{ord}(\sigma_{d-1}) = 2 \cdot \mathrm{lcm}_{\substack{0 \le u, v \le d-1 \\ u \neq v}} \mathrm{ord}_Q\!\big(\psi_{t_{\mathrm{ref}}(u)}\psi_v\big).$$
   *In particular, if $\psi_{d-3}\psi_{d-1} \neq 1$ in $Q$, then $p_{d-1} \ge 4$ and $\Gamma$ is the rotation subgroup of a non-degenerate abstract $d$-polytope $\mathcal{K}$ of Schläfli type $\{3, \dots, 3, p_{d-1}\}$.*
3. *(Petrie scheme formulas)* *When $d$ is even, for every $a \in S_d$ define*
   $$\Psi_L(a) := \psi_{j_{d-1}} \cdots \psi_{j_1} \psi_{j_0} \in Q, \qquad j_s := t_{\mathrm{ref}}^s\!\big(a^{-1}(d-1-s)\big). \tag{4.5}$$
   *Then for every $a \in A_d$ and $q \in Q$,*
   $$\pi_L^d(a, q) = (a,\; \Psi_L(a) q), \qquad \pi_R^d(a, q) = (a,\; \Psi_L(\rho_0 a) q), \tag{4.6}$$
   *and consequently*
   $$\mathrm{ord}(\pi_L) = d \cdot \mathrm{lcm}_{a \in A_d} \mathrm{ord}_Q(\Psi_L(a)), \qquad \mathrm{ord}(\pi_R) = d \cdot \mathrm{lcm}_{a \in S_d \setminus A_d} \mathrm{ord}_Q(\Psi_L(a)). \tag{4.7}$$
4. *($H_0$-Obstruction to Vertex-Return and Edge-Walk Periods)* *Let $H_0 := \langle \psi_1, \psi_2, \dots, \psi_{d-1} \rangle \le Q$. For even $d$ and any $r \ge 1$:*
   - *If $\pi_L^r \in \Gamma_{\{1, \dots, d-1\}}$, then $d \mid r$ and $\Psi_L(a)^{r/d} \in H_0$ for every $a \in A_d$ with $a(0) = 0$.*
   - *If $\pi_R^r \in \Gamma_{\{1, \dots, d-1\}}$, then $d \mid r$ and $\Psi_L(\rho_0 a)^{r/d} \in H_0$ for every $a \in A_d$ with $a(0) = 0$.*

### Proof of Theorem 1

**Part 1(a): String rotation relations (2.4).**
For $1 \le i < j \le d-2$, $\tau_{i,j} = \sigma_i \cdots \sigma_j$ acts on $A_d \times Q$ as $(a, q) \mapsto (\alpha_i \cdots \alpha_j a, q) = (\rho_{i-1}\rho_j a, q)$. Since $j - (i-1) \ge 2$, $\rho_{i-1}$ and $\rho_j$ are disjoint transpositions, so $\tau_{i,j}^2 = \mathrm{id}$.

For $1 \le i \le d-2$ and $j = d-1$, we have $\alpha_i \cdots \alpha_{d-2} = \rho_{i-1}\rho_{d-2}$, so
$$\tau_{i, d-1}(a, q) = (\rho_{i-1}\rho_{d-2} \cdot \rho_{d-2} a t_{\mathrm{ref}},\; \psi_{a^{-1}(d-1)} q) = (\rho_{i-1} a t_{\mathrm{ref}},\; \psi_{a^{-1}(d-1)} q). \tag{4.8}$$
Since $i - 1 \le d-3$, the transposition $\rho_{i-1} = (i-1, i)$ fixes $d-1$. Therefore $(\rho_{i-1} a t_{\mathrm{ref}})^{-1}(d-1) = t_{\mathrm{ref}}(a^{-1}(\rho_{i-1}(d-1))) = t_{\mathrm{ref}}(a^{-1}(d-1))$, and applying (4.8) twice gives
$$\tau_{i, d-1}^2(a, q) = (\rho_{i-1}^2 a t_{\mathrm{ref}}^2,\; \psi_{t_{\mathrm{ref}}(a^{-1}(d-1))}\psi_{a^{-1}(d-1)} q) = (a, q)$$
by (4.1). Thus (2.4) holds for all $1 \le i < j \le d-1$.

**Part 1(b): Equivariant projection $L : \Gamma \to S_d$ and cocycle formula.**
Consider the surjection $\Phi : A_d \times Q \to \{0, \dots, d-1\}$ defined by $\Phi(a, q) := a(d-1)$. For $1 \le i \le d-2$, $\Phi(\sigma_i(a, q)) = \alpha_i(a(d-1)) = \alpha_i(\Phi(a, q))$. Since $t_{\mathrm{ref}}(d-1) = d-1$, we also have
$$\Phi(\sigma_{d-1}(a, q)) = (\rho_{d-2} a t_{\mathrm{ref}})(d-1) = \rho_{d-2}(a(d-1)) = \rho_{d-2}(\Phi(a, q)).$$
Hence $\Gamma$ preserves the fibers of $\Phi$, inducing a well-defined group homomorphism $L : \Gamma \to S_d$ with $L(\sigma_i) = \alpha_i = \rho_{i-1}\rho_i$ ($1 \le i \le d-2$) and $L(\sigma_{d-1}) = \rho_{d-2}$. Writing $\mathrm{sgn}(w) \in \{0, 1\}$ for the parity of $w \in S_d$, induction on word length yields the cocycle formula
$$g(a, q) = \big(L(g) \cdot a \cdot t_{\mathrm{ref}}^{\mathrm{sgn}(L(g))},\; \chi_g(a) \cdot q\big) \qquad \forall g \in \Gamma,\; (a, q) \in A_d \times Q, \tag{4.9}$$
for uniquely determined maps $\chi_g : A_d \to Q$.

For any $S \subseteq \{0, \dots, d-2\}$, denote by $W_S := \langle \rho_k : k \in S \rangle \le S_d$ the standard parabolic subgroup of the Coxeter group $W = S_d$, and $W_S^+ := W_S \cap A_d$. Because $(W, \{\rho_0, \dots, \rho_{d-2}\})$ is a string C-group (the regular $(d-1)$-simplex), $W_{S_1} \cap W_{S_2} = W_{S_1 \cap S_2}$ for all $S_1, S_2 \subseteq \{0, \dots, d-2\}$.

Now compute $L(\Gamma_K)$ for any $K \subseteq \{0, \dots, d-1\}$:
- If $d-1 \notin K$, every generator $\tau_{i,j}$ of $\Gamma_K$ has $j \le d-2$, so $\chi_{\tau_{i,j}} \equiv 1$ and $L(\tau_{i,j}) = \rho_{i-1}\rho_j \in W_K^+$. Thus $L|_{\Gamma_{\{0,\dots,d-2\}}} : \Gamma_{\{0,\dots,d-2\}} \xrightarrow{\sim} A_d$ is an isomorphism and $L(\Gamma_K) = W_K^+$.
- If $d-1 \in K$, put $K' := K \setminus \{d-1\} \subseteq \{0, \dots, d-2\}$. Every $k \in K'$ yields $\tau_{k+1, d-1} \in \Gamma_K$ with $L(\tau_{k+1, d-1}) = \rho_k$ (for $k = d-2$, $\tau_{d-1, d-1} = \sigma_{d-1}$), while generators with $j \le d-2$ satisfy $L(\tau_{i,j}) = \rho_{i-1}\rho_j \in W_{K'}^+$. Hence $L(\Gamma_K) = W_{K'}$.

Moreover, on $\Gamma_{\{0,\dots,d-3,d-1\}}$, every generator has $L(g) \in W_{\{0,\dots,d-3\}} = \mathrm{Sym}(\{0,\dots,d-2\})$, which fixes $d-1$. Since $\tau_{i,j}$ ($j \le d-3$) leaves $a^{-1}(d-1)$ fixed and has $\chi \equiv 1$, while $\tau_{i, d-1}$ ($i-1 \le d-3$) maps $a^{-1}(d-1) \mapsto t_{\mathrm{ref}}(a^{-1}(d-1))$ and multiplies $q$ by $\psi_{a^{-1}(d-1)}$, relation (4.1) gives by induction on word length
$$g(a, q) = \big(L(g) \cdot a \cdot t_{\mathrm{ref}}^{\mathrm{sgn}(L(g))},\; \psi_{a^{-1}(d-1)}^{\mathrm{sgn}(L(g))} \cdot q\big) \qquad \forall g \in \Gamma_{\{0,\dots,d-3,d-1\}}. \tag{4.10}$$
In particular, $L(g) = \mathrm{id} \implies \mathrm{sgn}(L(g)) = 0 \implies g = \mathrm{id}$, so $L|_{\Gamma_{\{0,\dots,d-3,d-1\}}} : \Gamma_{\{0,\dots,d-3,d-1\}} \xrightarrow{\sim} W_{\{0,\dots,d-3\}}$ is an isomorphism.

**Part 1(c): Proof of the full intersection condition (2.5).**
Let $I, J \subseteq \{0, \dots, d-1\}$. Clearly $\Gamma_{I \cap J} \subseteq \Gamma_I \cap \Gamma_J$; we prove the reverse inclusion for any $g \in \Gamma_I \cap \Gamma_J$.

- **Case 1 ($d-1 \notin I$, or symmetrically $d-1 \notin J$):** Then $g \in \Gamma_I \subseteq \Gamma_{\{0,\dots,d-2\}}$, where $L$ is injective. Also $L(g) \in L(\Gamma_I) \cap L(\Gamma_J) = W_I^+ \cap W_{J \setminus \{d-1\}} = W_{I \cap J}^+ = L(\Gamma_{I \cap J})$. Since $\Gamma_{I \cap J} \subseteq \Gamma_{\{0,\dots,d-2\}}$ and $L$ is injective there, $g \in \Gamma_{I \cap J}$.
- **Case 2 ($d-1 \in I \cap J$ and $d-2 \notin I$, or symmetrically $d-2 \notin J$):** Then $g \in \Gamma_I \subseteq \Gamma_{\{0,\dots,d-3,d-1\}}$, where $L$ is injective. Since $d-1 \in I \cap J$, we have $L(g) \in W_{I \setminus \{d-1\}} \cap W_{J \setminus \{d-1\}} = W_{(I \cap J) \setminus \{d-1\}} = L(\Gamma_{I \cap J})$. Because $\Gamma_{I \cap J} \subseteq \Gamma_I \subseteq \Gamma_{\{0,\dots,d-3,d-1\}}$, injectivity of $L$ gives $g \in \Gamma_{I \cap J}$.
- **Case 3 ($\{d-2, d-1\} \subseteq I \cap J$):** If $I = \{0,\dots,d-1\}$ or $J = \{0,\dots,d-1\}$, the equality is immediate. Otherwise, both $I$ and $J$ are proper subsets of $\{0,\dots,d-1\}$ containing $\{d-2, d-1\}$. Let $m_I, m_J \in \{0,\dots,d-3\}$ be the largest indices absent from $I$ and $J$, respectively; without loss of generality assume $m_I \le m_J$. Split $J = J_- \sqcup J_+$ with $J_- := J \cap \{0,\dots,m_J - 1\}$ and $J_+ := \{m_J + 1, \dots, d-1\}$. Since $m_I \le m_J$, we have $J_+ \subseteq \{m_I + 1, \dots, d-1\} \subseteq I$, so
  $$I \cap J = (I \cap J_-) \sqcup J_+. \tag{4.11}$$
  We determine $\Gamma_J$ explicitly:
  - Every $h_- \in \Gamma_{J_-}$ acts as $(a, q) \mapsto (w_- a, q)$ with $w_- \in W_{J_-}^+ \le \mathrm{Alt}(\{0,\dots,m_J\})$, while every generator of $\Gamma_{J_+}$ acts on the left inside $\{m_J + 1, \dots, d-1\}$ and evaluates $\psi$ only at $a^{-1}(d-1)$. Since $w_-$ commutes with $\mathrm{Sym}(\{m_J+1,\dots,d-1\})$ and fixes $d-1$, $\Gamma_{J_-}$ and $\Gamma_{J_+}$ commute elementwise. Moreover $\Gamma_{J_-} \cap \Gamma_{J_+} = \{1\}$, because $L(\Gamma_{J_-}) \cap L(\Gamma_{J_+}) \le \mathrm{Sym}(\{0,\dots,m_J\}) \cap \mathrm{Sym}(\{m_J+1,\dots,d-1\}) = \{1\}$ and $L$ is injective on $\Gamma_{J_-}$.
  - If $J_- = \emptyset$, then $\Gamma_J = \Gamma_{J_+} \subseteq \Gamma_{I \cap J}$ by (4.11) and we are done.
  - If $J_- \neq \emptyset$, fix any $x_0 \in J_-$ and set $\eta_J := \tau_{x_0 + 1, d-2} \in \Gamma_J$. Then $\eta_J(a, q) = (\rho_{x_0}\rho_{d-2} a, q)$ is an involution. Conjugating by $\eta_J$ preserves $\Gamma_{J_-}$ (since $\rho_{x_0}$ normalizes $W_{J_-}^+$ and $\rho_{d-2}$ commutes with it) and preserves $\Gamma_{J_+}$: for $m_J + 2 \le i \le d-2$, $\eta_J \sigma_i \eta_J = \rho_{d-2}\alpha_i\rho_{d-2} \in W_{J_+ \setminus \{d-1\}}^+ \le \Gamma_{J_+}$, while for $\sigma_{d-1}$, direct evaluation using (4.4) gives
    $$\eta_J \sigma_{d-1} \eta_J (a, q) = \eta_J(\rho_{x_0} a t_{\mathrm{ref}},\; \psi_{a^{-1}(d-2)} q) = (\rho_{d-2} a t_{\mathrm{ref}},\; \psi_{a^{-1}(d-2)} q) = \sigma_{d-1}^{-1}(a, q) \in \Gamma_{J_+}.$$
    Every cross-generator $\tau_{x+1, y}$ ($x \in J_-$, $y \in J_+$) lies in $\langle \Gamma_{J_-}, \Gamma_{J_+}, \eta_J \rangle$: for $y \le d-2$, $\tau_{x+1, y} = (\rho_x\rho_{x_0})\cdot\eta_J\cdot(\rho_{d-2}\rho_y) \in \Gamma_{J_-}\eta_J\Gamma_{J_+}$, and for $y = d-1$, $\tau_{x+1, d-1} = \tau_{x+1, d-2}\sigma_{d-1} \in \Gamma_{J_-}\eta_J\Gamma_{J_+}$. Since $L(\eta_J)|_{\{0,\dots,m_J\}} = \rho_{x_0}$ is odd whereas every element of $\Gamma_{J_-} \times \Gamma_{J_+}$ has even restriction to $\{0,\dots,m_J\}$, we obtain the exact index-2 semidirect product
    $$\Gamma_J = (\Gamma_{J_-} \times \Gamma_{J_+}) \rtimes \langle \eta_J \rangle. \tag{4.12}$$
  Now let $g \in \Gamma_I \cap \Gamma_J$:
  - If $g \in \Gamma_{J_-} \times \Gamma_{J_+}$, write $g = h_- h_+$ with $h_- \in \Gamma_{J_-}$, $h_+ \in \Gamma_{J_+}$. Since $J_+ \subseteq I$, $h_+ \in \Gamma_I$, so $h_- = g h_+^{-1} \in \Gamma_I \cap \Gamma_{J_-} = \Gamma_{I \cap J_-}$ by Case 1 (as $d-1 \notin J_-$). Hence $g = h_- h_+ \in \Gamma_{I \cap J_-}\Gamma_{J_+} \subseteq \Gamma_{I \cap J}$.
  - If $g \notin \Gamma_{J_-} \times \Gamma_{J_+}$, then $L(g)|_{\{0,\dots,m_J\}}$ is odd. Since $L(g) \in W_{I \setminus \{d-1\}} \cap W_{J \setminus \{d-1\}} = W_{(I \cap J) \setminus \{d-1\}} = W_{I \cap J_-} \times W_{J_+ \setminus \{d-1\}}$, the group $W_{I \cap J_-}$ contains an odd permutation, so $I \cap J_- \neq \emptyset$. Pick $x_* \in I \cap J_-$ and set $\eta_* := \tau_{x_* + 1, d-2} \in \Gamma_{I \cap J} \subseteq \Gamma_I \cap \Gamma_J$. Then $g \eta_* \in \Gamma_I \cap \Gamma_J$ has even restriction to $\{0,\dots,m_J\}$, so $g \eta_* \in \Gamma_{J_-} \times \Gamma_{J_+}$, giving $g \eta_* \in \Gamma_{I \cap J}$ by the preceding subcase and therefore $g = (g\eta_*)\eta_* \in \Gamma_{I \cap J}$.

This completes the proof of Part 1.

**Part 2: Schläfli type.**
For $1 \le i \le d-2$, $L|_{\Gamma_{\{0,\dots,d-2\}}}$ is injective and $L(\sigma_i) = \alpha_i$ is a 3-cycle, so $\mathrm{ord}(\sigma_i) = 3$. For $\sigma_{d-1}$, computing $\sigma_{d-1}^2(a, q)$ from (4.3) gives
$$\sigma_{d-1}^2(a, q) = \big(a,\; \psi_{t_{\mathrm{ref}}(a^{-1}(d-2))} \psi_{a^{-1}(d-1)} q\big).$$
Since $L(\sigma_{d-1}) = \rho_{d-2}$ has order $2$ and $A_d$ ($d \ge 4$) acts 2-transitively on $\{0, \dots, d-1\}$, the ordered pairs $(u, v) = (a^{-1}(d-2), a^{-1}(d-1))$ exhaust all pairs of distinct elements of $\{0, \dots, d-1\}$, giving the formula for $p_{d-1}$. Taking $a = \mathrm{id}$ yields $(u, v) = (d-2, d-1)$ and $t_{\mathrm{ref}}(d-2) = d-3$, so $\psi_{d-3}\psi_{d-1} \neq 1 \implies \sigma_{d-1}^2 \neq \mathrm{id} \implies p_{d-1} \ge 4$.

**Part 3: Petrie scheme formulas.**
Assume $d \ge 4$ is even. Recall $\pi_L = \sigma_1 \sigma_3 \cdots \sigma_{d-1}$ and $\pi_R = \sigma_1^{-1} \sigma_3 \cdots \sigma_{d-1}$. We compute $c_L := L(\pi_L) = \alpha_1 \alpha_3 \cdots \alpha_{d-3}\rho_{d-2}$ directly, applying the **rightmost factor first** under $(fg)(x) = f(g(x))$ using $\alpha_{2j+1} = (2j, 2j+1, 2j+2)$ and $\rho_{d-2} = (d-2, d-1)$:
- $c_L(d-1) = (\alpha_1\cdots\alpha_{d-3})(d-2) = (\alpha_1\cdots\alpha_{d-5})(d-4) = \cdots = \alpha_1(2) = 0$;
- $c_L(d-2) = (\alpha_1\cdots\alpha_{d-3})(d-1) = d-1$;
- for $2j \le d-4$: $\rho_{d-2}$ and $\alpha_{2j+3}, \dots, \alpha_{d-3}$ fix $2j$, $\alpha_{2j+1}(2j) = 2j+1$, and $\alpha_1, \dots, \alpha_{2j-1}$ fix $2j+1$, so $c_L(2j) = 2j+1$;
- for $2j+1 \le d-3$: $\rho_{d-2}$ and $\alpha_{2j+3}, \dots, \alpha_{d-3}$ fix $2j+1$, $\alpha_{2j+1}(2j+1) = 2j+2$, and $\alpha_1, \dots, \alpha_{2j-1}$ fix $2j+2$, so $c_L(2j+1) = 2j+2$.

Thus $c_L = (0, 1, 2, \dots, d-1)$ is the standard $d$-cycle $x \mapsto x + 1 \pmod d$.

Next, $\rho_0 \alpha_1 \rho_0 = \rho_0(\rho_0\rho_1)\rho_0 = \rho_1\rho_0 = \alpha_1^{-1}$, while $\rho_0 = (0,1)$ commutes with $\alpha_3, \alpha_5, \dots, \alpha_{d-3}$ and with $\rho_{d-2}$ (since $d \ge 4$). Hence
$$c_R := L(\pi_R) = \alpha_1^{-1}\alpha_3\cdots\alpha_{d-3}\rho_{d-2} = \rho_0 c_L \rho_0, \qquad \text{with } \rho_0(d-1) = d-1,\; \mathrm{sgn}(\rho_0) = 1. \tag{4.13}$$

Because $\sigma_1^{\pm 1}\sigma_3\cdots\sigma_{d-3}$ acts trivially on $Q$, we have $\pi_L(a, q) = (c_L a t_{\mathrm{ref}}, \psi_{a^{-1}(d-1)} q)$ and $\pi_R(a, q) = (c_R a t_{\mathrm{ref}}, \psi_{a^{-1}(d-1)} q)$. Iterating $s$ times gives
$$\pi_L^s(a, q) = \big(c_L^s a t_{\mathrm{ref}}^s,\; \psi_{j_{s-1}}\cdots\psi_{j_0} q\big), \qquad j_r = (c_L^r a t_{\mathrm{ref}}^r)^{-1}(d-1) = t_{\mathrm{ref}}^r\!\big(a^{-1}(c_L^{-r}(d-1))\big).$$
Since $c_L^{-r}(d-1) = d - 1 - r$ for $0 \le r \le d-1$, $c_L^d = \mathrm{id}$, and $t_{\mathrm{ref}}^d = \mathrm{id}$ ($d$ is even), setting $s = d$ yields $\pi_L^d(a, q) = (a, \Psi_L(a) q)$. Similarly, for $\pi_R$, since $\rho_0(d-1) = d-1$ and $c_R^{-r} = \rho_0 c_L^{-r} \rho_0$, we get
$$(c_R^r a t_{\mathrm{ref}}^r)^{-1}(d-1) = t_{\mathrm{ref}}^r\!\big(a^{-1}(\rho_0 c_L^{-r}(d-1))\big) = t_{\mathrm{ref}}^r\!\big((\rho_0 a)^{-1}(d-1-r)\big),$$
so $\pi_R^d(a, q) = (a, \Psi_L(\rho_0 a) q)$. Since $L(\pi_L) = c_L$ and $L(\pi_R) = c_R$ have order $d$, any power $\pi_L^r = \mathrm{id}$ (resp. $\pi_R^r = \mathrm{id}$) has $d \mid r$, and as $a$ ranges over $A_d$, $\rho_0 a$ ranges over $S_d \setminus A_d$, establishing (4.6) and (4.7).

**Part 4: The $H_0$-Obstruction Lemma.**
Consider the base vertex stabilizer $\Gamma_{\{1,\dots,d-1\}} = \langle \sigma_2, \sigma_3, \dots, \sigma_{d-1} \rangle$. Every generator $h \in \{\sigma_2, \dots, \sigma_{d-1}\}$ has $L(h) \in \mathrm{Sym}(\{1, \dots, d-1\})$, which fixes $0$. Suppose $a \in A_d$ satisfies $a(0) = 0$ (equivalently $a^{-1}(0) = 0$). Because $t_{\mathrm{ref}} = (d-3, d-2)$ fixes $0$ (as $d \ge 4$), every generator $h \in \{\sigma_2, \dots, \sigma_{d-1}\}$ maps any $a'$ with $a'(0) = 0$ to $a'' := L(h) a' t_{\mathrm{ref}}^{\mathrm{sgn}(L(h))}$, which again satisfies $a''(0) = L(h)(a'(t_{\mathrm{ref}}^{\mathrm{sgn}(L(h))}(0))) = L(h)(0) = 0$. Therefore, along any word in $\{\sigma_2^{\pm 1}, \dots, \sigma_{d-1}^{\pm 1}\}$ applied to $(a, 1)$ with $a(0) = 0$, the intermediate permutations $a'$ always satisfy $a'^{-1}(0) = 0$, so $a'^{-1}(d-1) \neq 0$ and $a'^{-1}(d-2) \neq 0$. Consequently, the generator $\psi_0$ is never multiplied into the $Q$-coordinate:
$$g \in \Gamma_{\{1,\dots,d-1\}} \text{ and } a(0) = 0 \implies \chi_g(a) \in H_0 := \langle \psi_1, \psi_2, \dots, \psi_{d-1} \rangle \le Q. \tag{4.14}$$
Now suppose $\pi_L^r \in \Gamma_{\{1,\dots,d-1\}}$. Applying $L$ gives $c_L^r \in \mathrm{Sym}(\{1,\dots,d-1\})$, so $c_L^r(0) = 0$, which forces $d \mid r$ because $c_L$ is a $d$-cycle. Writing $r = ds$, (4.6) gives $\chi_{\pi_L^{ds}}(a) = \Psi_L(a)^s$, so (4.14) yields $\Psi_L(a)^s \in H_0$ for every $a \in A_d$ with $a(0) = 0$. The identical argument applies to $\pi_R^r$, since $c_R = \rho_0 c_L \rho_0$ is also a $d$-cycle and $\chi_{\pi_R^{ds}}(a) = \Psi_L(\rho_0 a)^s$. $\blacksquare$

---

## 5. The Parity Separation Lemma and 2-Factor Small Cancellation

Fix $d = 4k \ge 4$. Define the universal group for (4.1):
$$Q_0 := \big\langle \psi_0, \dots, \psi_{d-4}, \psi_{d-1}, z \;\big|\; \psi_j^2 = 1 \;\; (j \in \{0, \dots, d-4, d-1\}) \big\rangle \cong C_2^{*(d-2)} * \mathbb{Z}, \tag{5.1}$$
with $\psi_{d-3} := z$ and $\psi_{d-2} := z^{-1}$. We also view $Q_0$ as the **2-factor free product**
$$Q_0 = A * B, \qquad A := \langle \psi_0 \rangle \cong C_2, \qquad B := H_0 = \langle \psi_1, \dots, \psi_{d-4}, z, \psi_{d-1} \rangle \cong C_2^{*(d-3)} * \mathbb{Z}. \tag{5.2}$$
Set
$$w_0 := \Psi_L(\mathrm{id}) = \psi_0 \psi_1 \cdots \psi_{d-4} z^2 \psi_{d-1} = \psi_0 b_0 \in Q_0, \qquad b_0 := \psi_1 \cdots \psi_{d-4} z^2 \psi_{d-1} \in B. \tag{5.3}$$
(For $d = 4$, $w_0 = \psi_0 z^2 \psi_3$ and $b_0 = z^2 \psi_3$.)

### Lemma 5.1 (No-Cancellation and Parity Separation Lemma)
*Let $d = 4k \ge 4$.*
1. *For every $a \in S_d$, no cancellation ever occurs in $\Psi_L(a)$ in $Q_0$ (even after cyclic reduction). Its strongly cyclically reduced conjugate $u_a$ in $Q_0$ has syllable length $d-1$ (with a single $\mathbb{Z}$-syllable $z^{\pm 2}$) if the two positions of $\{d-3, d-2\}$ in $(a^{-1}(0), \dots, a^{-1}(d-1))$ are cyclically adjacent in $\mathbb{Z}/d\mathbb{Z}$, and length $d$ (with two $\mathbb{Z}$-syllables $z^{\pm 1}$) otherwise. In every case, each involution $\psi_j$ ($j \in \{0, \dots, d-4, d-1\}$) occurs **exactly once** in $u_a$.*
2. *In the 2-factor free product $Q_0 = A * B$, every $\Psi_L(a)$ ($a \in S_d$) is conjugate to a **unique** strongly cyclically reduced element of length $2$ of the form $\psi_0 b_a$ with $b_a \in B \setminus \{1\}$ (and $\|b_a\|_{S_B} = d - 1$ in the standard generating set $S_B = \{\psi_1, \dots, \psi_{d-4}, z^{\pm 1}, \psi_{d-1}\}$ of $B$).*
3. *(Parity Separation)* *An element $a \in S_d$ has $\Psi_L(a)$ conjugate in $Q_0$ to $w_0$ or $w_0^{-1}$ if and only if $a$ is one of $2d$ **even** permutations in $A_d$. In particular, for every odd permutation $a \in S_d \setminus A_d$,*
   $$b_0 \neq b_a \qquad \text{and} \qquad b_0 \neq b_a^{-1} \qquad \text{in } B. \tag{5.4}$$

### Proof of Lemma 5.1
Write $r = d - 1 - s \in \{0, 1, \dots, d-1\}$ in (4.5). As $s$ descends from $d-1$ to $0$, $r$ ascends from $0$ to $d-1$, and since $d$ is even, $s \equiv r + 1 \pmod 2$. Hence
$$\Psi_L(a) = \prod_{r=0}^{d-1} \psi_{t_{\mathrm{ref}}^{r+1}(a^{-1}(r))}. \tag{5.5}$$

1. Because $t_{\mathrm{ref}} = (d-3, d-2)$ fixes every $j \notin \{d-3, d-2\}$ and $r \mapsto a^{-1}(r)$ is a bijection, each involution $\psi_j$ ($j \notin \{d-3, d-2\}$) appears once in (5.5), in its own $C_2$ free factor. The remaining two indices $r_1, r_2 \in \mathbb{Z}/d\mathbb{Z}$ satisfy $\{a^{-1}(r_1), a^{-1}(r_2)\} = \{d-3, d-2\}$. If $r_1, r_2$ are not cyclically adjacent in $\mathbb{Z}/d\mathbb{Z}$, no two cyclically adjacent letters lie in the same factor, so (5.5) is already strongly cyclically reduced of length $d$. If $r_1, r_2$ are cyclically adjacent ($r_2 \equiv r_1 \pm 1 \pmod d$), then because $d$ is even, $r_1$ and $r_2$ have **opposite parities**; hence $t_{\mathrm{ref}}^{r+1}$ swaps exactly one of $\{d-3, d-2\}$ and fixes the other, making both letters equal to $z$ (consolidating to $z^2$) or both equal to $z^{-1}$ (consolidating to $z^{-2}$). If $\{r_1, r_2\} = \{0, d-1\}$ (straddling the ends of (5.5)), this consolidation occurs after a cyclic shift; in all cases no cancellation occurs, and the resulting strongly cyclically reduced conjugate $u_a$ has length $d-1$.

2. Since $\psi_0$ occurs exactly once in $u_a$, cyclically permuting $u_a$ so that $\psi_0$ comes first writes it as $\psi_0 b_a$, where $b_a$ is a reduced word in $B$ containing every $\psi_j$ ($j \in \{1, \dots, d-4, d-1\}$) once and two $z^{\pm 1}$ letters, so $b_a \neq 1$ in $B$ and $\|b_a\|_{S_B} = d - 1$. By the Conjugacy Theorem for free products (Lyndon–Schupp [LS77, Chapter IV, Theorem 1.4]) applied to $Q_0 = A * B$, two strongly cyclically reduced elements of length $2$ are conjugate in $A * B$ if and only if they are cyclic permutations of one another; since $A = \{1, \psi_0\}$, the unique strongly cyclically reduced conjugate of $\Psi_L(a)$ starting in $A$ is $\psi_0 b_a$.

3. Check $a = \mathrm{id}$: in (5.5), $r = d-3$ (odd, so $r+1$ even, no flip) gives $z$; $r = d-2$ (even, flipped) maps $d-2 \mapsto d-3$, giving $z$; hence $\Psi_L(\mathrm{id}) = \psi_0 \psi_1 \cdots \psi_{d-4} z^2 \psi_{d-1} = w_0$.
   Now suppose $\Psi_L(a)$ is conjugate in $Q_0$ to $w_0^{\pm 1}$. By the Conjugacy Theorem for free products [LS77, Chapter IV, Theorem 1.4] applied to the free product decomposition (5.1), $u_a$ must be a cyclic permutation of $w_0$ or $w_0^{-1}$, so $|u_a|_{Q_0} = d-1$.
   - **Case A ($u_a$ is a cyclic permutation of $w_0$):** The $d-2$ distinct involutions $\{0, \dots, d-4, d-1\}$ must appear in the same cyclic order on $\mathbb{Z}/d\mathbb{Z}$ as in $\mathrm{id}$, so there is a unique cyclic shift $t \in \{0, \dots, d-1\}$ such that $a^{-1}(r + t \bmod d) = r$ for all $r \notin \{d-3, d-2\}$. The remaining two cyclically adjacent positions $r_1 := (d-3+t) \bmod d$ and $r_2 := (d-2+t) \bmod d$ must produce $z^{+2}$ (not $z^{-2}$). In (5.5), a position $r$ produces $z^{+1}$ iff ($r$ is odd and $a^{-1}(r) = d-3$) or ($r$ is even and $a^{-1}(r) = d-2$).
     - If $t$ is even, $r_1$ is odd and $r_2$ is even, so $a^{-1}(r_1) = d-3$, $a^{-1}(r_2) = d-2$, i.e., $a^{-1} = c_L^{-t}$, which has parity $(-1)^t = +1$ (even).
     - If $t$ is odd, $r_1$ is even and $r_2$ is odd, so we must swap $d-3$ and $d-2$: $a^{-1} = t_{\mathrm{ref}} c_L^{-t}$, which has parity $(-1)(-1)^t = +1$ (even).
   - **Case B ($u_a$ is a cyclic permutation of $w_0^{-1} = \psi_{d-1} z^{-2} \psi_{d-4} \cdots \psi_1 \psi_0$):** Consider the reversal permutation $\mathrm{rev}(r) := d - 1 - r$. Direct substitution into (5.5) gives $\Psi_L(\mathrm{rev}) = \psi_{d-1} z^{-2} \psi_{d-4} \cdots \psi_0 = w_0^{-1}$ (at $r=1$, odd, $d-2 \mapsto z^{-1}$; at $r=2$, even, $d-3 \mapsto d-2 \mapsto z^{-1}$). Since $\mathrm{rev}$ is the product of $d/2$ disjoint transpositions $(0, d-1)(1, d-2)\cdots(\frac{d}{2}-1, \frac{d}{2})$, its sign is $(-1)^{d/2}$. Any solution $a$ in Case B differs from $\mathrm{rev}$ by a cyclic shift $t \in \{0, \dots, d-1\}$ composed with $t_{\mathrm{ref}}$ iff $t$ is odd (by the same sign rule for $z^{-2}$), so
     $$\text{parity of } a = (-1)^{d/2} \cdot (-1)^t \cdot (-1)^t = (-1)^{d/2}.$$
   Since $d = 4k$, $(-1)^{d/2} = (-1)^{2k} = +1$, so **every** solution in both Case A and Case B is even ($a \in A_d$). (By contrast, when $d = 4k+2$, $(-1)^{d/2} = -1$, reflecting Pellicer's Proposition 4.3.)

   Finally, if $b_0 = b_a$ then $w_0 = \psi_0 b_0 = \psi_0 b_a$ is conjugate in $Q_0$ to $\Psi_L(a)$; if $b_0 = b_a^{-1}$ then $w_0 = \psi_0 b_a^{-1} = \psi_0 (b_a^{-1}\psi_0)\psi_0$ is conjugate in $Q_0$ to $(\psi_0 b_a)^{-1}$, hence to $\Psi_L(a)^{-1}$. Both are impossible for $a \in S_d \setminus A_d$, proving (5.4). $\blacksquare$

---

## 6. Proof of Theorem 2: Infinite Chiral $4k$-Polytopes for All $k \ge 1$

Fix $d = 4k \ge 4$ and $M := 20$. Let $\mathcal{S} \subset B \setminus \{1\}$ be a finite set of representatives for $\{b_a : a \in S_d \setminus A_d\}$ modulo inversion $b \sim b^{-1}$ (so $b_1 \neq b_2^{\pm 1}$ for distinct $b_1, b_2 \in \mathcal{S}$). Consider the quotient of the 2-factor free product $Q_0 = A * B$:
$$Q := (A * B) / \langle\!\langle \{ (\psi_0 b)^M : b \in \mathcal{S} \} \rangle\!\rangle. \tag{6.1}$$
Let $\mathcal{R} \subset A * B$ be the **symmetrized** closure of $\{(\psi_0 b)^M : b \in \mathcal{S}\}$ over $A * B$ in the sense of Lyndon–Schupp [LS77, Chapter V, §9] and Steenbock [Ste15, §1.1]: $\mathcal{R}$ consists of all weakly cyclically reduced conjugates in $A * B$ of $(\psi_0 b)^{\pm M}$ ($b \in \mathcal{S}$).

Let us classify every element $r \in \mathcal{R}$ explicitly. Every strongly cyclically reduced conjugate of $(\psi_0 b)^{\pm M}$ ($b \in \mathcal{S}$) in $A * B$ is a cyclic permutation of $(\psi_0 b^\epsilon)^M$ ($\epsilon \in \{\pm 1\}$), i.e., $u^M$ where $u = \psi_0 b^\epsilon$ or $u = b^\epsilon \psi_0$ (of free-product length $|u^M|_{A*B} = 2M = 40$). Any weakly cyclically reduced conjugate $r$ of $u^M$ is obtained by conjugating a strongly cyclically reduced conjugate $u^M$ by a single factor element $c$ that consolidates at both ends without cancelling:
- Since $A = \{1, \psi_0\}$ has order $2$, conjugating by $c = \psi_0$ only cancels $\psi_0$ at one end and produces the cyclic permutation $(b^\epsilon \psi_0)^M$ (length $40$).
- Conjugating $u^M = (b^\epsilon \psi_0)^M$ by $c \in B \setminus \{1\}$ with $c b^\epsilon \neq 1$ yields the length-$41$ normal form $r = (c b^\epsilon) \psi_0 (b^\epsilon \psi_0)^{M-1} c^{-1}$, whose cyclic reduction in $A * B$ restores the length-$40$ alternating word $(b^\epsilon \psi_0)^M$.
- Conjugating $u^M = (\psi_0 b^\epsilon)^M$ by $c \in B \setminus \{1\}$ with $b^\epsilon c^{-1} \neq 1$ yields the length-$41$ normal form $r = c (\psi_0 b^\epsilon)^{M-1} \psi_0 (b^\epsilon c^{-1})$, whose cyclic reduction restores $(\psi_0 b^\epsilon)^M$.

Thus every $r \in \mathcal{R}$ has $|r|_{A*B} \in \{40, 41\}$ and equals $c u^M c^{-1}$ in $A * B$ for some $c \in B$ and $u \in \{\psi_0 b^\epsilon, b^\epsilon \psi_0\}$.

### Lemma 6.1 (Strict $C'(1/8) \subset C'(1/6)$ Condition over $A * B$)
*Under the classical distinct-element piece convention of Lyndon–Schupp [LS77, Chapter V, §9] and Steenbock [Ste15, §1.1], every piece $p \in A * B$ of $\mathcal{R}$ satisfies $|p|_{A*B} \le 3$ (a fortiori $\le 4$). Since every $r \in \mathcal{R}$ satisfies $|r|_{A*B} \ge 2M = 40$, $\mathcal{R}$ satisfies the classical $C'(\lambda)$-condition over $A * B$ with $\lambda = 1/8 < 1/6$ (as $3 \le 4 < 40/8 = 5 < 40/6$).*

### Proof of Lemma 6.1
Let $p = s_1 s_2 \cdots s_k$ (normal form in $A * B$) be a piece: there exist **distinct** elements $r_1, r_2 \in \mathcal{R}$ ($r_1 \neq r_2$ in $A * B$) with $r_1 = p v_1$ and $r_2 = p v_2$ weakly reduced in $A * B$. (Note that the 38-syllable periodic overlap within a single relator $u^M$ compares two positions of the *same* element $r \in \mathcal{R}$ and is not a piece.) Because consolidation in a weakly reduced product $p v_i$ can affect only the last syllable $s_k$ of $p$, the normal forms of $r_1$ and $r_2$ must agree **identically** on their first $k - 1$ syllables $s_1, \dots, s_{k-1}$.

Suppose for contradiction that $k \ge 4$, so $r_1$ and $r_2$ agree identically on their first three syllables $(s_1, s_2, s_3)$. For any $r = c u^M c^{-1} \in \mathcal{R}$ (with $u \in \{\psi_0 b^\epsilon, b^\epsilon \psi_0\}$ and $c \in B$):
- If $c = 1$, $r = u^M$ has first three syllables $(h_1, h_2, h_1)$, so $s_2 s_3 = h_2 h_1 = h_1^{-1} u h_1$ and $r = s_1 (s_2 s_3)^M s_1^{-1}$ in $A * B$.
- If $c \in B \setminus \{1\}$ and $u = b^\epsilon \psi_0$ (with $c b^\epsilon \neq 1$), the normal form of $r$ starts $(c b^\epsilon, \psi_0, b^\epsilon, \psi_0, \dots)$, so $s_1 = c b^\epsilon$, $s_2 s_3 = \psi_0 b^\epsilon = (b^\epsilon)^{-1} u b^\epsilon$, and $s_1 (s_2 s_3)^M s_1^{-1} = c b^\epsilon ((b^\epsilon)^{-1} u^M b^\epsilon) (b^\epsilon)^{-1} c^{-1} = c u^M c^{-1} = r$.
- If $c \in B \setminus \{1\}$ and $u = \psi_0 b^\epsilon$ (with $b^\epsilon c^{-1} \neq 1$), the normal form of $r$ starts $(c, \psi_0, b^\epsilon, \psi_0, \dots)$, so $s_1 = c$, $s_2 s_3 = \psi_0 b^\epsilon = u$, and $s_1 (s_2 s_3)^M s_1^{-1} = c u^M c^{-1} = r$.

In every case, $r = s_1 (s_2 s_3)^M s_1^{-1}$ in $A * B$. Since $r_1$ and $r_2$ agree identically on $(s_1, s_2, s_3)$, we obtain $r_1 = s_1 (s_2 s_3)^M s_1^{-1} = r_2$, contradicting $r_1 \neq r_2$. Hence $|p|_{A*B} \le 3$. $\blacksquare$

### Lemma 6.2 ($w_0$ Has Infinite Order Modulo $B = H_0$ in $Q$)
*For every integer $s \ge 1$, the image of $w_0^s = (\psi_0 b_0)^s$ in $Q$ does **not** lie in the subgroup $B = H_0 \hookrightarrow Q$.*

### Proof of Lemma 6.2
By Lemma 6.1, $Q = (A * B)/\langle\!\langle \mathcal{R} \rangle\!\rangle$ is a $C'(1/8)$ (hence $C'(1/6)$) small cancellation quotient over $A * B$. By Lyndon–Schupp [LS77, Chapter V, Corollary 9.4], the natural maps $A \to Q$ and $B \to Q$ are injective.

Suppose for contradiction that $w_0^s = h$ in $Q$ for some $s \ge 1$ and $h \in B$, so $W := (\psi_0 b_0)^s h^{-1} \in \langle\!\langle \mathcal{R} \rangle\!\rangle$. Note that $b_0 = \psi_1 \cdots \psi_{d-4} z^2 \psi_{d-1}$ has $b_0^2 \neq 1$ in $B$ (for $d = 4$, $b_0^2 = z^2 \psi_3 z^2 \psi_3 \neq 1$; for $d \ge 8$, $b_0$ is strongly cyclically reduced of length $d-2 \ge 6$ in $B$). We cyclically reduce $W$ in $A * B$:
- If $s = 1$ and $h = b_0$: $W = \psi_0 \in A \setminus \{1\}$, contradicting injectivity of $A \hookrightarrow Q$.
- If $s = 2$ and $h = b_0$: $W = \psi_0 b_0 \psi_0$ is conjugate to $b_0 \in B \setminus \{1\}$, contradicting injectivity of $B \hookrightarrow Q$.
- If $s \ge 3$ and $h = b_0$: $W = (\psi_0 b_0)^{s-1}\psi_0$ is conjugate by $\psi_0$ to $b_0 (\psi_0 b_0)^{s-2}$, and conjugating further by $b_0^{-1}$ gives $\widetilde{W} := (\psi_0 b_0)^{s-3} \psi_0 b_0^2$, which is strongly cyclically reduced in $A * B$ of length $2s - 4 \ge 2$ (for $s = 3$, $\widetilde{W} = \psi_0 b_0^2$ of length $2$).
- If $h \neq b_0$: $\widetilde{W} := (\psi_0 b_0)^{s-1} \psi_0 (b_0 h^{-1})$ is strongly cyclically reduced in $A * B$ of length $2s \ge 2$.

In every remaining case, $\widetilde{W} \in \langle\!\langle \mathcal{R} \rangle\!\rangle \setminus \{1\}$ is strongly cyclically reduced in $A * B$, and **every $B$-syllable of $\widetilde{W}$ equals $b_0$ except at most one**. By Greendlinger's Lemma for free products (Lyndon–Schupp [LS77, Chapter V, Theorem 9.3] with $\lambda = 1/8$), some cyclic permutation $\widetilde{W}^*$ of $\widetilde{W}$ contains a subword $p$ (weakly reduced in both $\widetilde{W}^*$ and some $r \in \mathcal{R}$) of length
$$|p|_{A*B} > (1 - 3\lambda)|r|_{A*B} \ge \frac{5}{8} \cdot 40 = 25.$$
Allowing consolidation at the first and last syllables of $p$ leaves an exact matching block of at least $25 - 2 = 23$ consecutive syllables between $\widetilde{W}^*$ and $r = c (\psi_0 b_a)^{\pm 20} c^{-1}$ ($b_a \in \mathcal{S}$). Removing at most $2$ boundary syllables of $r$ (the first and last syllables perturbed by $c$) and at most $1$ perturbed $B$-syllable of $\widetilde{W}^*$ leaves a contiguous exact matching subword of at least $6$ syllables strictly inside the alternating cores $(\psi_0, b_0, \psi_0, b_0, \dots)$ and $(\psi_0, b_a^{\pm 1}, \psi_0, b_a^{\pm 1}, \dots)$. Matching any $B$-syllable in this block forces $b_0 = b_a^{\pm 1}$, contradicting (5.4). $\blacksquare$

### Theorem 2 (Infinite Resolution of Problem 10 for All $k \ge 1$)
*For every $d = 4k \ge 4$, let $\Gamma = \langle \sigma_1, \dots, \sigma_{d-1} \rangle \le \mathrm{Sym}(A_d \times Q)$ be the group of Theorem 1 with $Q$ as in (6.1) ($M = 20$). Then $\Gamma$ is the rotation subgroup of an infinite chiral $4k$-polytope $\mathcal{K}_{4k}^\infty$ of Schläfli type $\{3^{4k-2}, \infty\}$ such that:*
1. *Its right Petrie paths and right Petrie schemes are **finite**: $v_R \mid \ell_R \mid \mathrm{ord}(\pi_R) = 80k$.*
2. *Its left Petrie paths have **infinite length** and never repeat a vertex (they are infinite polygons): $v_L = \ell_L = \mathrm{ord}(\pi_L) = \infty$.*

### Proof of Theorem 2
By Theorem 1(1), $\Gamma$ satisfies (2.4) and (2.5). Since $z \psi_{d-1}$ has infinite order in $B$ and $B \hookrightarrow Q$ injects, Theorem 1(2) gives $p_{d-1} = \infty$, so the Schläfli type is $\{3^{4k-2}, \infty\}$. For every $a \in S_d \setminus A_d$, $\Psi_L(a)$ is conjugate in $Q_0$ to $(\psi_0 b)^{\pm 1}$ for some $b \in \mathcal{S}$, so $\Psi_L(a)^{20} = 1$ in $Q$; hence by Theorem 1(3), $\pi_R^{20d} = \pi_R^{80k} = \mathrm{id}$, giving $v_R \mid \ell_R \mid \mathrm{ord}(\pi_R) \mid 80k$. (In fact $\mathrm{ord}(\pi_R) = 80k$: by Steenbock [Ste15, Theorem 1.4], each strongly cyclically reduced relator $(\psi_0 b)^{20}$ embeds as a simple cycle of length $40$ in the Cayley graph of $Q$ over $A * B$, so its vertices at positions $0, 2, \dots, 38$ are distinct and $\mathrm{ord}_Q(\psi_0 b) = 20$; note that $\mathrm{ord}(\pi_R) \mid 80k$ already suffices to separate the right and left periods.) On the other hand, if $\pi_L^r \in \Gamma_{\{1,\dots,d-1\}}$ for any $r \ge 1$, Theorem 1(4) applied to $a = \mathrm{id}$ (which fixes $0$) would imply $d \mid r$ and $w_0^{r/d} \in H_0 = B$ in $Q$, contradicting Lemma 6.2. Hence $v_L = \ell_L = \mathrm{ord}(\pi_L) = \infty$. Since any automorphism $\eta$ as in (2.6) swaps $\pi_L$ and $\pi_R$ while fixing $\Gamma_{\{2,\dots,d-1\}}$ pointwise, unequal left and right Petrie lengths force $\mathcal{K}_{4k}^\infty$ to be chiral. $\blacksquare$

---

## 7. Proof of Theorem 3: Finite Chiral $4k$-Polytopes for All $k \ge 1$

We now pass from $Q$ to a finite quotient $\bar{Q}$ preserving the full separation of vertex-return periods, edge-walk lengths, and Petrie scheme periods.

### Lemma 7.1 ($B = H_0$ Is Undistorted, Quasiconvex, and Separable in $Q$)
*In the group $Q = (A * B)/\langle\!\langle \mathcal{R} \rangle\!\rangle$ of (6.1) ($M = 20$):*
1. *$Q$ is Gromov hyperbolic and hyperbolic relative to the finite collection of peripheral subgroups $\{A, B\}$.*
2. *The embedded subgroup $B \hookrightarrow Q$ is undistorted (quasi-isometrically embedded), hence **quasiconvex** in $Q$.*
3. *$Q$ acts properly and cocompactly on a $\mathrm{CAT}(0)$ cube complex, is residually finite, and has **separable quasiconvex subgroups**; in particular, $B$ is separable in $Q$.*

### Proof of Lemma 7.1
1. $A \cong C_2$ is finite and $B \cong C_2^{*(d-3)} * \mathbb{Z}$ is finitely generated virtually free; both are finitely presented, Gromov hyperbolic, and act properly and cocompactly on $\mathrm{CAT}(0)$ cube complexes ($A$ on a point; $B$ on the locally finite tree obtained by blowing up the $\mathbb{Z}$-vertices of its Bass–Serre tree into lines $\mathbb{R}$, a 1-dimensional $\mathrm{CAT}(0)$ cube complex). By Lemma 6.1, $Q$ is a finite-relator $C'(1/6)$ quotient of $A * B$ (with all defining relators of free-product length $40 > 6$). By Pankrat'ev [Pan99, §3], $Q$ is hyperbolic relative to $\{A, B\}$ and Gromov hyperbolic.
2. Since $Q$ is finitely generated and hyperbolic relative to $\{A, B\}$, Hruska [Hru10, Corollary 8.3] implies that every peripheral subgroup is **undistorted** (quasi-isometrically embedded) in $Q$. Since $Q$ is Gromov hyperbolic, stability of quasi-geodesics (Morse Lemma; Bridson–Haefliger [BH99, Chapter III.H & Chapter III.$\Gamma$, Section 3]) implies that the undistorted subgroup $B \hookrightarrow Q$ is **quasiconvex** in $Q$.
3. Martin–Steenbock [MS17, §2.1–2.2, Theorems 1.1 & 1.4] explicitly treat finite-relator $C'(1/6)$ quotients of free products of hyperbolic cubulable groups under the distinct-relator piece convention, including proper-power relators (which have cyclic apex groups in §2.2), proving that $Q$ acts properly and cocompactly on a $\mathrm{CAT}(0)$ cube complex. By Agol's theorem [Ago13] on cubulated hyperbolic groups together with Haglund–Wise [HW08] (see Martin–Steenbock [MS17, §1]), $Q$ is virtually special, hence residually finite and every quasiconvex subgroup of $Q$ is separable. In particular, $B$ is separable in $Q$. $\blacksquare$

### Theorem 3 (Finite Resolution of Problem 10 for All $k \ge 1$)
*For every $d = 4k \ge 4$, there exists a **finite** chiral $4k$-polytope $\bar{\mathcal{K}}_{4k}$ of finite Schläfli type $\{3^{4k-2}, p_{4k-1}\}$ ($4 \le p_{4k-1} < \infty$) whose left and right Petrie paths have strictly different lengths under all three invariants:*
$$v_R \mid \ell_R \mid \mathrm{ord}(\bar{\pi}_R) \mid 80k, \qquad \text{while} \qquad v_L,\; \ell_L,\; \mathrm{ord}(\bar{\pi}_L) \nmid 80k.$$

### Proof of Theorem 3
By Lemma 6.2 (with $s = M = 20$), $w_0^{20} \notin B$ in $Q$. By Lemma 7.1(3), $B$ is separable in $Q$, so there exists a finite-index normal subgroup $N_1 \trianglelefteq Q$ such that $w_0^{20} \notin B N_1$. Moreover, $z \psi_{d-1} \neq 1$ in $B \hookrightarrow Q$, and $Q$ is residually finite (Lemma 7.1(3)), so there exists a finite-index normal subgroup $N_2 \trianglelefteq Q$ with $z \psi_{d-1} \notin N_2$.

Set $N := N_1 \cap N_2 \trianglelefteq Q$ and $\bar{Q} := Q / N$. Then $\bar{Q}$ is a **finite** group in which:
- $\bar{\psi}_j^2 = 1$ ($j \notin \{d-3, d-2\}$) and $\bar{\psi}_{d-2} = \bar{\psi}_{d-3}^{-1}$;
- $\bar{z}\bar{\psi}_{d-1} \neq 1$;
- $\bar{\Psi}_L(a)^{20} = 1$ for every odd $a \in S_d \setminus A_d$ (inherited from $Q$);
- $\bar{w}_0^{20} \notin \bar{H}_0 := \langle \bar{\psi}_1, \dots, \bar{\psi}_{d-1} \rangle = BN/N$ (since $N \subseteq N_1$ and $w_0^{20} \notin B N_1$).

Apply Theorem 1 to the finite group $\bar{Q}$, obtaining $\bar{\Gamma} \le \mathrm{Sym}(A_d \times \bar{Q})$. Since $A_d \times \bar{Q}$ is finite, $\bar{\Gamma}$ is **finite**, hence the corresponding abstract $4k$-polytope $\bar{\mathcal{K}}_{4k}$ is finite. By Theorem 1(2), $\bar{z}\bar{\psi}_{d-1} \neq 1 \implies 4 \le p_{4k-1} < \infty$. By Theorem 1(3), $\bar{\pi}_R^{80k} = \mathrm{id}$, so $v_R \mid \ell_R \mid \mathrm{ord}(\bar{\pi}_R) \mid 80k$.

If $v_L \mid 80k$, then $\bar{\pi}_L^{80k} = (\bar{\pi}_L^{v_L})^{80k / v_L} \in \bar{\Gamma}_{\{1,\dots,d-1\}}$. Applying Theorem 1(4) at $a = \mathrm{id}$ (which fixes $0$) would force $\bar{w}_0^{20} = \bar{\Psi}_L(\mathrm{id})^{80k / 4k} \in \bar{H}_0$, a contradiction. Therefore $v_L \nmid 80k$, and since $v_L \mid \ell_L \mid \mathrm{ord}(\bar{\pi}_L)$, none of $v_L, \ell_L, \mathrm{ord}(\bar{\pi}_L)$ divides $80k$. In particular, $v_L \neq v_R$, $\ell_L \neq \ell_R$, and $\mathrm{ord}(\bar{\pi}_L) \neq \mathrm{ord}(\bar{\pi}_R)$, which also implies chirality of $\bar{\mathcal{K}}_{4k}$. $\blacksquare$

---

## 8. Theorem 4: Explicit Concrete Finite Witnesses ($d = 4$ and $d = 8$)

Beyond the uniform existence theorems for all $k \ge 1$, Theorem 1 yields explicit, directly computable finite chiral polytopes verified in `verify.py`.

### 8.1 Rank $d = 4$: Concrete Finite Chiral 4-Polytope ($A_4 \times A_5$)
Take $Q = A_5 \le S_5$ (order $60$) generated in **cycle notation** on $\{0,1,2,3,4\}$ by
$$\psi_0 = (1,4)(2,3), \qquad \psi_1 = (0,3,1), \qquad \psi_2 = \psi_1^{-1} = (0,1,3), \qquad \psi_3 = (0,2)(1,3).$$
Notice $\psi_1, \psi_2, \psi_3$ all fix $x^* = 4$ (so $H_0 \le \mathrm{Stab}_{A_5}(4)$), while $\psi_0(4) = 1 \neq 4$. By Theorem 1 and exact verification in `verify.py`:
- **Schläfli type:** $\{3, 3, 30\}$.
- **Exact periods:** $v_L = \ell_L = \mathrm{ord}(\pi_L) = 20$ and $v_R = \ell_R = \mathrm{ord}(\pi_R) = 24$.
- **Vertex-return obstruction:** $w_0 = \psi_0 \psi_1^2 \psi_3 = (0,3,2,4,1)$ moves $x^* = 4$ in a $5$-cycle, so by Theorem 1(4), $20 = 4 \cdot 5 \mid v_L \implies v_L = 20 \nmid 24$.

### 8.2 Rank $d = 8$ ($k = 2$): Explicit Concrete Finite Chiral 8-Polytope $\mathcal{K}_8^{\mathrm{fin}}$ ($A_8 \times Q$, $Q \le S_{56}$)
Construct a 56-point permutation group $Q = \langle \psi_0, \psi_1, \psi_2, \psi_3, \psi_4, z, \psi_7 \rangle \le S_{56}$ on $\{0, 1, \dots, 55\}$ (an 8-vertex ring $\{0, \dots, 7\}$ guarded by private trap leaves for non-incident generators):
- **Ring edges:** $\psi_7$ swaps $0 \leftrightarrow 1$; $z$ has 5-cycle $(1, 2, 3, 8, 9)$ (so $z^2(1) = 3$); $\psi_4$ swaps $3 \leftrightarrow 4$; $\psi_3$ swaps $4 \leftrightarrow 5$; $\psi_2$ swaps $5 \leftrightarrow 6$; $\psi_1$ swaps $6 \leftrightarrow 7$; $\psi_0$ swaps $7 \leftrightarrow 0$.
- **Guard traps (vertices $10, \dots, 55$):** For each ring vertex $s \in \{0, \dots, 7\}$ and each involution $\psi_j$ ($j \in \{0, 1, 2, 3, 4, 7\}$) not yet incident to $s$, assign a fresh private vertex $t$ and add the transposition $(s, t)$ to $\psi_j$ (fixed by all other generators). For each $s \in \{0, 4, 5, 6, 7\}$, assign two fresh private vertices $t_1, t_2$ and add the 3-cycle $(s, t_1, t_2)$ to $z$ (fixed by all involutions).
- Set $\psi_5 := z$ and $\psi_6 := z^{-1}$. Then (4.1) holds identically, and every private $\psi_0$-trap vertex (six vertices in all, including $x_R^* = 16$ and $x_L^* = 21$ in the deterministic numbering of `verify.py`) is **fixed by every generator of $H_0 = \langle \psi_1, \dots, \psi_7 \rangle$**.

By Theorem 1 and exact exhaustive computation over all $8! = 40{,}320$ permutations of $S_8$ in `verify.py`:
- **Schläfli type:** $\{3, 3, 3, 3, 3, 3, 240\}$.
- **Exact Petrie scheme, edge-walk, and vertex-return periods:**
  $$v_L = \ell_L = \mathrm{ord}(\pi_L) = 8 \cdot 297{,}159{,}702{,}840 = 2{,}377{,}277{,}622{,}720 = 2^6 \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot \mathbf{17} \cdot 19 \cdot 23 \cdot 37,$$
  $$v_R = \ell_R = \mathrm{ord}(\pi_R) = 8 \cdot 926{,}439{,}073{,}560 = 7{,}411{,}512{,}588{,}480 = 2^6 \cdot 3^3 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 19 \cdot 23 \cdot 37 \cdot \mathbf{53}.$$
  (Here the LCM of orbit lengths over all $a \in A_8$ fixing $0$ and all six $H_0$-fixed trap vertices equals $297{,}159{,}702{,}840$ for $\Psi_L$ and $926{,}439{,}073{,}560$ for $\Psi_R$, forcing $v_L = \ell_L = \mathrm{ord}(\pi_L)$ and $v_R = \ell_R = \mathrm{ord}(\pi_R)$ by Theorem 1(4).)
- **Single-witness prime separation (neither period divides the other):**
  - **Left witness:** $a_L = (0, 1, 2, 4, 5, 3, 6, 7) \in A_8$ (in one-line notation) fixes $0$, and $\Psi_L(a_L)$ moves the $H_0$-fixed point $x_L^* = 21$ in a cycle of prime length **$17$**. By Theorem 1(4), $17 \mid v_L \mid \ell_L \mid \mathrm{ord}(\pi_L)$, whereas $17 \nmid \mathrm{ord}(\pi_R)$ (hence $17 \nmid \ell_R$ and $17 \nmid v_R$).
  - **Right witness:** $a_R = (0, 1, 7, 5, 4, 3, 6, 2) \in A_8$ (in one-line notation) fixes $0$, and $\Psi_R(a_R) = \Psi_L(\rho_0 a_R)$ moves the $H_0$-fixed point $x_R^* = 16$ in a cycle of prime length **$53$**. By Theorem 1(4), $53 \mid v_R \mid \ell_R \mid \mathrm{ord}(\pi_R)$, whereas $53 \nmid \mathrm{ord}(\pi_L)$ (hence $53 \nmid \ell_L$ and $53 \nmid v_L$).

Thus $\mathcal{K}_8^{\mathrm{fin}}$ is an explicit, directly verifiable finite chiral 8-polytope answering Problem 10 for $k = 2$ unconditionally, with $v_L \neq v_R$, $\ell_L \neq \ell_R$, and $\mathrm{ord}(\pi_L) \neq \mathrm{ord}(\pi_R)$.

---

## 9. Scope and Limitations

1. **Unconditional resolution of Problem 10:** Problem 10 of Pellicer (2012) is resolved in the affirmative for every $k \ge 2$ ($d = 4k \in \{8, 12, 16, \dots\}$), producing both infinite chiral $4k$-polytopes (Theorem 2) and finite chiral $4k$-polytopes (Theorem 3), plus an explicit concrete finite witness for $k = 2$ (Theorem 4). All three notions of Petrie period ($v, \ell, \mathrm{ord}$) are strictly separated.
2. **Non-constructive finite quotient for $k \ge 3$:** While Theorem 2 (infinite polytopes for all $k \ge 2$) and Theorem 4 (explicit finite witness for $k = 2$, $d = 8$) are completely explicit, Theorem 3 relies on subgroup separability from Martin–Steenbock (2017), Agol (2013), and Haglund–Wise (2008), and does not give an explicit upper bound on $|\bar{Q}|$ for general $k \ge 3$.
3. **Other problems in Pellicer (2012):** This submission addresses Problem 10 only; it does not resolve Problem 9 (polygonal left vs. non-polygonal right Petrie paths) or Problem 11 (classification of achievable length pairs in rank 4).

---

## 10. References

- **[Ago13]** I. Agol, *The virtual Haken conjecture* (with an appendix by I. Agol, D. Groves, and J. Manning), *Documenta Mathematica* **18** (2013), 1045–1087 (`arXiv:1204.2810`).
- **[BH99]** M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der mathematischen Wissenschaften **319**, Springer-Verlag, Berlin, 1999.
- **[Hru10]** G. C. Hruska, *Relative hyperbolicity and relative quasiconvexity for countable groups*, *Algebr. Geom. Topol.* **10** (2010), no. 3, 1807–1856 (`arXiv:0801.4596`).
- **[HW08]** F. Haglund and D. T. Wise, *Special cube complexes*, *Geom. Funct. Anal.* **17** (2008), no. 5, 1551–1620.
- **[LS77]** R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin, 1977 (Chapter IV, Theorem 1.4; Chapter V, §9, Theorem 9.3 & Corollary 9.4).
- **[MS02]** P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and its Applications **92**, Cambridge University Press, Cambridge, 2002.
- **[MS17]** A. Martin and M. Steenbock, *A combination theorem for cubulation in small cancellation theory over free products*, *Annales de l'Institut Fourier* **67** (2017), no. 4, 1613–1670, DOI: `10.5802/aif.3118` (`arXiv:1409.3678`).
- **[Pan99]** A. E. Pankrat'ev, *Hyperbolic products of groups*, *Vestnik Moskov. Univ. Ser. I Mat. Mekh.* (1999), no. 2, 9–13, 72.
- **[Pel12]** D. Pellicer, *Developments and open problems on chiral polytopes*, *Ars Mathematica Contemporanea* **5** (2012), no. 2, 333–354, DOI: `10.26493/1855-3974.183.8a2`.
- **[Ste15]** M. Steenbock, *Rips-Segev torsion-free groups without the unique product property*, *J. Algebra* **438** (2015), 337–378 (`arXiv:1307.0981`).
- **[SW91]** E. Schulte and A. I. Weiss, *Chiral polytopes*, in *Applied Geometry and Discrete Mathematics (The "Victor Klee Festschrift")*, DIMACS Ser. Discrete Math. Theoret. Comput. Sci. **4** (1991), 493–516.
- **[Wil05]** G. Williams, *Petrie schemes*, *Canad. J. Math.* **57** (2005), 844–870.


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-pellicer-problem-10-chiral-petrie/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/FORM-20142/artifacts/s66lem-pellicer-problem-10-chiral-petrie/Solution.lean` (and `python -O -W error submissions/solutions/FORM-20142/artifacts/s66lem-pellicer-problem-10-chiral-petrie/verify.py`).
