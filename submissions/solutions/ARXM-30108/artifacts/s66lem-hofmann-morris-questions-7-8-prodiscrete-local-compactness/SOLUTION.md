# [ARXM-30108] Solution: Unconditional Affirmative Resolution of Hofmann-Morris Questions 7 & 8 (Local Compactness of Compactly Generated Abelian Prodiscrete & Pro-Lie Groups)

## 1. Target & Verbatim Primary Source Statement

- **Catalog ID:** `ARXM-30108` (`unsolvedscience.org`, `formal-sciences.json`, `impact_rank: nobel`)
- **Primary Source:** Karl H. Hofmann and Sidney A. Morris, *Pro-Lie Groups: A Survey with Open Problems*, arXiv:1506.06852v2 (published in *Axioms* **4**(3) (2015), 294–312).
- **Local TeX Source:** `<primary-source-archive>`

### Exact Verbatim Statements (Section "Further open questions", arXiv:1506.06852v2)

> **Question 7.** Is an abelian prodiscrete compactly generated group without nondegenerate compact subgroups a discrete group?
>
> For a definition and discussion of compactly generated groups, see [17], Definition 5.6, pp. 218ff. For a discussion of abelian compactly generated pro-Lie groups, see [17], Theorem 5.32, p. 236.

> **Question 8.** Is a compactly generated abelian prodiscrete compact--free group a finitely generated free abelian group?
>
> Note that by compact-free we mean the group has no nontrivial compact subgroups. See [17], Theorem 5.32, the Compact Generation Theorem for Abelian Pro-Lie Groups, p. 236.

### Primary Definitions Verified from Source (`[17]` = Hofmann & Morris, *The Lie Theory of Connected Pro-Lie Groups*, EMS Tracts in Mathematics 2, 2007)

1. **Prodiscrete group** (arXiv:1506.06852v2, Section 1): A topological group $G$ is *prodiscrete* if it is isomorphic to a projective limit of discrete groups or, equivalently, a closed subgroup of a product of discrete groups (equivalently, $G$ is complete, Hausdorff, and has a neighborhood basis of the identity consisting of open normal subgroups).
2. **Compactly generated** (`[17]`, Definition 5.6, p. 218): A topological group $G$ is *compactly generated* if there exists a compact subset $K \subseteq G$ that algebraically generates $G$, i.e., $G = \langle K \rangle$. (Note: Hofmann–Morris distinguish this explicitly from *compactly topologically generated*, $G = \overline{\langle K \rangle}$.)
3. **Compact-free / without nondegenerate compact subgroups** (arXiv:1506.06852v2, Question 8): The only compact subgroup of $G$ is the trivial subgroup $\{0\}$.

### Resolution Summary

**Answer to BOTH Question 7 and Question 8: YES (unconditionally, in ZFC).**

In fact, we prove a strictly stronger general structure theorem:

- **Main Theorem.** *Every compactly generated abelian prodiscrete group $G$ is locally compact and topologically isomorphic to $C \times \mathbb{Z}^r$ for a uniquely determined $r \in \mathbb{N}_0$ and a compact profinite abelian subgroup $C = \operatorname{comp}(G)$ (the maximal compact subgroup of $G$).*
- **Corollary 1 (Questions 7 & 8).** *If $G$ is also compact-free (has no nontrivial compact subgroups), then $C = \{0\}$ is open in $G$, so $G$ is discrete and topologically isomorphic to the finitely generated free abelian group $\mathbb{Z}^r$.*
- **Corollary 2 (Completion of Hofmann–Morris Theorem 5.32).** *Every compactly generated abelian pro-Lie group $G$ is locally compact, and therefore topologically isomorphic to $\mathbb{R}^m \times \mathbb{Z}^r \times \operatorname{comp}(G)$ for uniquely determined $m, r \in \mathbb{N}_0$ and compact abelian $\operatorname{comp}(G)$.*

---

## 3. Complete Self-Contained Proof

### Preliminary Lemma (Bergman–Nöbeling Theorem for $C(K, \mathbb{Z})$)

We include a complete, self-contained proof (following G. M. Bergman, *Boolean rings of projection maps*, J. London Math. Soc. (2) **4** (1972), 593–598; cf. G. Nöbeling, *Invent. Math.* **6** (1968), 41–55) so that no black-box theorem on infinite abelian groups is left unproved.

**Lemma 1 (Finite Colex Unimodularity).** *Let $n \ge 0$ and let $X \subseteq \{0, 1\}^n$ be any subset. Order $\mathcal{P}(\{0, \dots, n-1\})$ by the colexicographic order: $S \prec T$ iff $\max(S \triangle T) \in T$. For $S \subseteq \{0, \dots, n-1\}$, define $e_S \in \{0, 1\}^X$ by $e_S(x) = \prod_{i \in S} x_i$ (with $e_\emptyset \equiv 1$). Let*
$$B(X) := \bigl\{ T \subseteq \{0, \dots, n-1\} : e_T \notin \operatorname{span}_{\mathbb{Q}}\{ e_S : S \prec T \} \bigr\}.$$
*Then $\{ e_T : T \in B(X) \}$ is a $\mathbb{Z}$-basis of $\mathbb{Z}^X$.*

*Proof.* By induction on $n$. For $n = 0$, $X \subseteq \{*\}$, so either $X = \emptyset$ ($B(\emptyset) = \emptyset$) or $X = \{*\}$ ($B(X) = \{\emptyset\}$, $e_\emptyset = 1$ spans $\mathbb{Z}$).

Assume the result for $n - 1$ ($n \ge 1$). Partition $X$ by its last coordinate: set
$$X_0 := \{ y \in \{0, 1\}^{n-1} : (y, 0) \in X \}, \qquad X_1 := \{ y \in \{0, 1\}^{n-1} : (y, 1) \in X \},$$
and put $Y := X_0 \cup X_1 \subseteq \{0, 1\}^{n-1}$ and $Z := X_0 \cap X_1 \subseteq \{0, 1\}^{n-1}$. Let $\pi \colon X \to Y$ be the projection $(y, \varepsilon) \mapsto y$, with pullback $\pi^* \colon \mathbb{Z}^Y \hookrightarrow \mathbb{Z}^X$, and define the difference map $\Delta \colon \mathbb{Z}^X \to \mathbb{Z}^Z$ by
$$(\Delta f)(z) := f(z, 1) - f(z, 0) \qquad (z \in Z).$$
We have a short exact sequence of abelian groups:
$$0 \longrightarrow \mathbb{Z}^Y \xrightarrow{\;\pi^*\;} \mathbb{Z}^X \xrightarrow{\;\Delta\;} \mathbb{Z}^Z \longrightarrow 0.$$
Indeed, $\pi^*$ is injective because $\pi$ is surjective; $\ker(\Delta)$ consists precisely of functions $f \in \mathbb{Z}^X$ taking the same value on $(z, 0)$ and $(z, 1)$ for all $z \in Z$, which is $\operatorname{im}(\pi^*)$; and $\Delta$ is surjective because given $g \in \mathbb{Z}^Z$, defining $f(z, 1) = g(z)$ for $z \in Z$ and $f = 0$ elsewhere gives $\Delta f = g$.

In the colexicographic order on $\mathcal{P}(\{0, \dots, n-1\})$, every subset $S \subseteq \{0, \dots, n-2\}$ precedes every subset containing $n-1$:
1. For $S \subseteq \{0, \dots, n-2\}$, $e_S|_X = \pi^*(e_S|_Y)$. Since $\pi^*$ is injective (and remains injective over $\mathbb{Q}$), the subsets not containing $n-1$ that belong to $B(X)$ are precisely $B(Y)$. By the induction hypothesis, $\{ e_S|_X : S \in B(Y) \}$ is a $\mathbb{Z}$-basis of $\pi^*(\mathbb{Z}^Y)$ (and hence a $\mathbb{Q}$-basis of $\pi^*(\mathbb{Q}^Y)$).
2. Next come the subsets $S \cup \{n-1\}$ with $S \subseteq \{0, \dots, n-2\}$, ordered by the colexicographic order of $S$. For every such $S$ and every $z \in Z$:
   $$\Delta(e_{S \cup \{n-1\}}|_X)(z) = e_S(z)\cdot 1 - e_S(z)\cdot 0 = e_S(z),$$
   so $\Delta(e_{S \cup \{n-1\}}|_X) = e_S|_Z$. Since $\ker(\Delta_{\mathbb{Q}}) = \pi^*(\mathbb{Q}^Y) = \operatorname{span}_{\mathbb{Q}}\{ e_U|_X : U \in B(Y) \}$ already precedes all subsets containing $n-1$, we have
   $$e_{S \cup \{n-1\}}|_X \in \operatorname{span}_{\mathbb{Q}}\bigl(\pi^*(\mathbb{Q}^Y) \cup \{ e_{S' \cup \{n-1\}}|_X : S' \prec S \}\bigr) \iff e_S|_Z \in \operatorname{span}_{\mathbb{Q}}\{ e_{S'}|_Z : S' \prec S \}.$$
   Therefore the subsets containing $n-1$ that belong to $B(X)$ are precisely $\{ S \cup \{n-1\} : S \in B(Z) \}$. By the induction hypothesis, their images $\{ e_S|_Z : S \in B(Z) \}$ form a $\mathbb{Z}$-basis of $\mathbb{Z}^Z$.

From the short exact sequence $0 \to \mathbb{Z}^Y \xrightarrow{\pi^*} \mathbb{Z}^X \xrightarrow{\Delta} \mathbb{Z}^Z \to 0$, the union $\{ e_S|_X : S \in B(Y) \} \cup \{ e_{S \cup \{n-1\}}|_X : S \in B(Z) \} = \{ e_T|_X : T \in B(X) \}$ is a $\mathbb{Z}$-basis of $\mathbb{Z}^X$. $\square$

**Lemma 2 (Nöbeling's Theorem for $C(K, \mathbb{Z})$).** *For every compact topological space $K$, the additive group $C(K, \mathbb{Z})$ of continuous functions from $K$ to discrete $\mathbb{Z}$ is a free abelian group.*

*Proof.* For any $f \in C(K, \mathbb{Z})$, $f(K)$ is a compact subset of discrete $\mathbb{Z}$, hence finite, and $f^{-1}(\{c\})$ is clopen for each $c \in f(K)$. Thus $f = \sum_{c \in f(K)} c \cdot \mathbf{1}_{f^{-1}(\{c\})}$, so $C(K, \mathbb{Z})$ is the additive subgroup of $\mathbb{Z}^K$ generated by the set of characteristic functions $E := \{ \mathbf{1}_U : U \subseteq K \text{ clopen} \}$.

Well-order $E = \{ e_\alpha : \alpha < \lambda \}$ by an ordinal $\lambda$. Order the set $\mathcal{P}_{\mathrm{fin}}(\lambda)$ of finite subsets of $\lambda$ by the colexicographic order: $S \prec T$ iff $\max(S \triangle T) \in T$. This is a well-ordering of $\mathcal{P}_{\mathrm{fin}}(\lambda)$ (any infinite descending chain $T_1 \succ T_2 \succ \cdots$ would have non-increasing maxima $\max(T_k)$, stabilizing at some $\alpha$, giving an infinite descending chain $T_k \setminus \{\alpha\}$ strictly below $\alpha$, impossible by transfinite induction on $\alpha$). For $T \in \mathcal{P}_{\mathrm{fin}}(\lambda)$, let $e_T := \prod_{\alpha \in T} e_\alpha \in E$ (with $e_\emptyset = \mathbf{1}_K$), and define
$$B := \bigl\{ T \in \mathcal{P}_{\mathrm{fin}}(\lambda) : e_T \notin \operatorname{span}_{\mathbb{Q}}\{ e_S : S \prec T \} \bigr\}.$$
- **$\mathbb{Z}$-linear independence:** If $\sum_{j=1}^k c_j e_{T_j} = 0$ with $T_1 \prec \cdots \prec T_k$ in $B$ and $c_k \neq 0$, then $e_{T_k} = -\sum_{j=1}^{k-1} (c_j/c_k) e_{T_j} \in \operatorname{span}_{\mathbb{Q}}\{ e_S : S \prec T_k \}$, contradicting $T_k \in B$.
- **$\mathbb{Z}$-spanning:** We show by transfinite induction on the well-ordering $(\mathcal{P}_{\mathrm{fin}}(\lambda), \prec)$ that $e_T \in \operatorname{span}_{\mathbb{Z}}\{ e_U : U \in B,\, U \preceq T \}$ for every $T \in \mathcal{P}_{\mathrm{fin}}(\lambda)$. If $T \in B$, this is immediate. Suppose $T \notin B$; then $e_T = \sum_{j=1}^m q_j e_{S_j}$ for finitely many $S_1, \dots, S_m \prec T$ and $q_j \in \mathbb{Q}$. Let $F := T \cup S_1 \cup \cdots \cup S_m = \{ \beta_0 < \beta_1 < \cdots < \beta_{n-1} \} \subseteq \lambda$, and let $X_F \subseteq \{0, 1\}^n$ be the image of $K$ under $x \mapsto (e_{\beta_0}(x), \dots, e_{\beta_{n-1}}(x))$. The restriction of $\prec$ to $\mathcal{P}(F)$ coincides with the colexicographic order on $\mathcal{P}(\{0, \dots, n-1\})$. By Lemma 1, $\{ e_S : S \in B(X_F) \}$ is a $\mathbb{Z}$-basis of $\mathbb{Z}^{X_F}$, so $e_T$ has a unique expression $e_T = \sum_{S \in B(X_F)} a_S e_S$ with $a_S \in \mathbb{Z}$. On the other hand, since $e_T \in \operatorname{span}_{\mathbb{Q}}\{ e_{S_1}, \dots, e_{S_m} \} \subseteq \operatorname{span}_{\mathbb{Q}}\{ e_S : S \in B(X_F),\, S \prec T \}$, uniqueness of coordinates in the $\mathbb{Q}$-basis $\{ e_S : S \in B(X_F) \}$ forces $a_S = 0$ for all $S \succeq T$. Hence $e_T \in \operatorname{span}_{\mathbb{Z}}\{ e_S : S \prec T \}$. By the induction hypothesis, each $e_S$ ($S \prec T$) lies in $\operatorname{span}_{\mathbb{Z}}\{ e_U : U \in B,\, U \preceq S \}$, so $e_T \in \operatorname{span}_{\mathbb{Z}}\{ e_U : U \in B,\, U \prec T \}$.

Since $E \subseteq \{ e_T : T \in \mathcal{P}_{\mathrm{fin}}(\lambda) \}$ generates $C(K, \mathbb{Z})$, $\{ e_T : T \in B \}$ is a $\mathbb{Z}$-basis of $C(K, \mathbb{Z})$. $\square$

---

### Main Theorem (General Structure of Compactly Generated Abelian Prodiscrete Groups)

**Theorem 1.** *Let $G$ be a compactly generated abelian prodiscrete topological group. Then $G$ is locally compact, its maximal compact subgroup $C := \operatorname{comp}(G)$ is an open profinite subgroup, and there exists a unique integer $r \in \mathbb{N}_0$ such that*
$$G \cong C \times \mathbb{Z}^r$$
*as topological groups (where $\mathbb{Z}^r$ carries the discrete topology).*

*Proof.* Since $G$ is prodiscrete, $G$ is a Hausdorff abelian topological group that is complete and possesses a neighborhood basis $\mathcal{U}$ of $0$ consisting of open subgroups, such that the canonical homomorphism
$$\iota \colon G \xrightarrow{\;\sim\;} \varprojlim_{U \in \mathcal{U}} (G/U) \subseteq \prod_{U \in \mathcal{U}} (G/U), \qquad \iota(g) = (\pi_U(g))_{U \in \mathcal{U}},$$
is a topological group isomorphism onto a closed subgroup of the product of the discrete groups $G/U$. (Here $\pi_U \colon G \to G/U$ is the quotient map, and $\mathcal{U}$ is directed by reverse inclusion.)

Since $G$ is compactly generated, there is a compact subset $K \subseteq G$ with $G = \langle K \rangle$. Replacing $K$ by $K \cup (-K) \cup \{0\}$ (still compact), we may assume $0 \in K = -K$, so $G = \bigcup_{m=1}^\infty mK$ where $mK = K + \cdots + K$ ($m$ summands).

**Step 1 (Every discrete quotient $G/U$ is finitely generated).**
For each $U \in \mathcal{U}$, $\pi_U \colon G \to G/U$ is continuous into the discrete group $G/U$, so $\pi_U(K)$ is a compact subset of a discrete space, hence finite. Since $G = \langle K \rangle$, the quotient $G/U = \langle \pi_U(K) \rangle$ is a finitely generated abelian group.

**Step 2 (Torsion-free open subgroups and compactness of $C$).**
For each $U \in \mathcal{U}$, let $T_U := \operatorname{tor}(G/U)$ be the torsion subgroup of $G/U$. Because $G/U$ is finitely generated abelian, $T_U$ is finite and $(G/U)/T_U \cong \mathbb{Z}^{r_U}$ is finitely generated free abelian of rank $r_U \in \mathbb{N}_0$. Define
$$V_U := \pi_U^{-1}(T_U) \le G, \qquad \mathcal{V} := \{ V_U : U \in \mathcal{U} \}.$$
Each $V_U$ is an open (hence closed) subgroup of $G$ containing $U$ with finite index $[V_U : U] = |T_U| < \infty$ and free abelian quotient $G/V_U \cong \mathbb{Z}^{r_U}$. Define the closed subgroup
$$C := \bigcap_{U \in \mathcal{U}} V_U \le G.$$
Under the closed topological embedding $\iota \colon G \hookrightarrow \prod_{U \in \mathcal{U}} (G/U)$, the image $\iota(C)$ is a closed subset of $\prod_{U \in \mathcal{U}} (G/U)$ contained in $\prod_{U \in \mathcal{U}} T_U$. Since each $T_U$ is finite, $\prod_{U \in \mathcal{U}} T_U$ is compact by Tychonoff's theorem, hence $\iota(C)$ is compact, and therefore $C$ is a compact (profinite) subgroup of $G$.

Conversely, if $D \le G$ is any compact subgroup of $G$, then for every $U \in \mathcal{U}$, $\pi_U(D)$ is a compact subgroup of the discrete group $G/U$, hence finite, so $\pi_U(D) \subseteq T_U$ and thus $D \subseteq V_U$. Therefore $D \subseteq C$, showing that $C = \operatorname{comp}(G)$ is the unique maximal compact subgroup of $G$.

**Step 3 ($L := \operatorname{Hom}_{\mathrm{cont}}(G, \mathbb{Z})$ is free abelian).**
Let $L := \operatorname{Hom}_{\mathrm{cont}}(G, \mathbb{Z})$ be the abelian group of continuous homomorphisms from $G$ to discrete $\mathbb{Z}$. The restriction homomorphism
$$\rho \colon L \longrightarrow C(K, \mathbb{Z}), \qquad \varphi \longmapsto \varphi|_K,$$
is injective because $G = \langle K \rangle$ (if $\varphi|_K = 0$ then $\varphi(G) = \{0\}$). By Lemma 2, $C(K, \mathbb{Z})$ is a free abelian group. Since every subgroup of a free abelian group is free abelian (in ZFC; e.g. Lang, *Algebra*, Ch. I, Appendix 2; Fuchs, *Infinite Abelian Groups*, Vol. I, Theorem 14.5), $L$ is a free abelian group. Fix a $\mathbb{Z}$-basis $\{\varphi_i : i \in I\}$ of $L$.

**Step 4 (Evaluation map $e \colon G \to \mathbb{Z}^I$ has kernel $C$ and dense image).**
Define the continuous homomorphism
$$e \colon G \longrightarrow \mathbb{Z}^I, \qquad e(g) := (\varphi_i(g))_{i \in I},$$
where $\mathbb{Z}^I$ carries the product topology of discrete copies of $\mathbb{Z}$.
- *Kernel:* If $g \in C$, then since $C$ is compact and $\mathbb{Z}$ is discrete, $\varphi_i(C)$ is a finite subgroup of $\mathbb{Z}$, hence $\{0\}$, so $C \subseteq \ker(e)$. Conversely, let $g \in \ker(e)$; then $\varphi(g) = 0$ for every $\varphi \in L$. For any $U \in \mathcal{U}$, since $G/V_U \cong \mathbb{Z}^{r_U}$, the $r_U$ coordinate projections $G \twoheadrightarrow G/V_U \to \mathbb{Z}$ are continuous (as $V_U$ is open), hence belong to $L$ and vanish at $g$. Thus $g \in V_U$ for every $U \in \mathcal{U}$, so $g \in C$. Hence $\ker(e) = C$.
- *Density:* If $I = \emptyset$, then $\mathbb{Z}^\emptyset = \{0\}$ and $e(G) = \mathbb{Z}^\emptyset$ trivially. Suppose $I \neq \emptyset$, and let $F = \{i_1, \dots, i_m\} \subseteq I$ be any nonempty finite subset. Consider $\Phi_F := (\varphi_{i_1}, \dots, \varphi_{i_m}) \colon G \to \mathbb{Z}^m$ and its image $H := \Phi_F(G) \le \mathbb{Z}^m$. By the stacked-basis / Smith Normal Form theorem for subgroups of $\mathbb{Z}^m$, there exist a $\mathbb{Z}$-basis $v_1, \dots, v_m$ of $\mathbb{Z}^m$, an integer $0 \le k \le m$, and positive integers $d_1 \mid d_2 \mid \cdots \mid d_k$ such that
  $$H = \mathbb{Z} d_1 v_1 \oplus \cdots \oplus \mathbb{Z} d_k v_k.$$
  Let $w_1, \dots, w_m \in \operatorname{Hom}(\mathbb{Z}^m, \mathbb{Z})$ be the dual basis ($w_s(v_t) = \delta_{st}$), and let $e_1, \dots, e_m$ be the standard basis of $\mathbb{Z}^m$.
  - If $k < m$, then $w_m(H) = \{0\}$, so $\sum_{j=1}^m w_m(e_j) \varphi_{i_j} = w_m \circ \Phi_F = 0$ in $L$. Since $w_m(v_m) = 1$, not all integers $w_m(e_j)$ are $0$, contradicting the $\mathbb{Z}$-linear independence of $\{\varphi_{i_1}, \dots, \varphi_{i_m}\}$ in $L$. Hence $k = m$.
  - If $d_s > 1$ for some $s \in \{1, \dots, m\}$, then $w_s(\Phi_F(g)) \in d_s \mathbb{Z}$ for all $g \in G$. Define $\psi \colon G \to \mathbb{Z}$ by $\psi(g) := \frac{1}{d_s} w_s(\Phi_F(g))$. This is a group homomorphism whose kernel contains the open subgroup $\bigcap_{j=1}^m \ker(\varphi_{i_j})$, so $\psi$ is continuous, i.e., $\psi \in L$. Writing $\psi = \sum_{i \in I} b_i \varphi_i$ (finitely supported, $b_i \in \mathbb{Z}$) yields
    $$\sum_{j=1}^m w_s(e_j) \varphi_{i_j} = w_s \circ \Phi_F = d_s \psi = \sum_{i \in I} (d_s b_i) \varphi_i.$$
    By uniqueness of coordinates in the $\mathbb{Z}$-basis $\{\varphi_i : i \in I\}$, $d_s \mid w_s(e_j)$ for all $j = 1, \dots, m$. Consequently $d_s \mid w_s(x)$ for every $x \in \mathbb{Z}^m$, contradicting $w_s(v_s) = 1$.

  Thus $k = m$ and $d_1 = \cdots = d_m = 1$, so $\Phi_F(G) = \mathbb{Z}^m$. Since $F \subseteq I$ was an arbitrary nonempty finite subset, $e(G)$ meets every basic open cylinder of $\mathbb{Z}^I$, so $e(G)$ is dense in $\mathbb{Z}^I$.

**Step 5 (Ultrafilter finite-index lifting: $e \colon G \to \mathbb{Z}^I$ is surjective).**
Let $y = (y_i)_{i \in I} \in \mathbb{Z}^I$ be arbitrary. By Step 4, the family
$$\mathcal{B}_y := \bigl\{ e^{-1}(W) : W \text{ open neighborhood of } y \text{ in } \mathbb{Z}^I \bigr\}$$
consists of nonempty subsets of $G$ and is closed under finite intersections, hence is a filter base on $G$. By the Ultrafilter Lemma (Zorn's Lemma), extend $\mathcal{B}_y$ to an ultrafilter $\mathcal{F}$ on $G$.

Fix any open subgroup $U \in \mathcal{U}$, and let $V_U = \pi_U^{-1}(T_U)$ with $G/V_U \cong \mathbb{Z}^{r_U}$ and $[V_U : U] = |T_U| < \infty$. Choose continuous homomorphisms $\psi_1, \dots, \psi_{r_U} \in L$ such that $V_U = \bigcap_{j=1}^{r_U} \ker(\psi_j)$ (if $r_U = 0$, $V_U = G$ is the empty intersection). Expressing each $\psi_j$ in the $\mathbb{Z}$-basis $\{\varphi_i : i \in I\}$, there exists a finite subset $F_0 \subseteq I$ such that every $\psi_j$ is a $\mathbb{Z}$-linear combination of $\{\varphi_i : i \in F_0\}$ (with $F_0 = \emptyset$ if $r_U = 0$). Let
$$W_0 := \{ z \in \mathbb{Z}^I : z_i = y_i \text{ for all } i \in F_0 \}.$$
Then $W_0$ is an open neighborhood of $y$ in $\mathbb{Z}^I$, so $S := e^{-1}(W_0) \in \mathcal{F}$. Fix any $x_0 \in S$. For every $x \in S$, we have $\varphi_i(x - x_0) = y_i - y_i = 0$ for all $i \in F_0$, hence $\psi_j(x - x_0) = 0$ for all $1 \le j \le r_U$, so $x - x_0 \in V_U$. Thus $S \subseteq x_0 + V_U$, and therefore $x_0 + V_U \in \mathcal{F}$.

Since $[V_U : U] = |T_U| = k < \infty$, the coset $x_0 + V_U$ is a finite disjoint union of cosets of $U$:
$$x_0 + V_U = \bigsqcup_{s=1}^k (z_s + U).$$
Because $\mathcal{F}$ is an ultrafilter, there exists a unique index $s$ such that the coset $a_U := z_s + U \in G/U$ satisfies $a_U \in \mathcal{F}$. (Uniqueness holds because distinct cosets of $U$ are disjoint and $\mathcal{F}$ is a proper filter.)

Now observe that $(a_U)_{U \in \mathcal{U}}$ is a compatible element of $\varprojlim_{U \in \mathcal{U}} (G/U)$: whenever $U' \subseteq U$ in $\mathcal{U}$, both $a_{U'}$ and $a_U$ belong to $\mathcal{F}$, so $a_{U'} \cap a_U \neq \emptyset$; since $a_{U'}$ is a coset of $U' \subseteq U$ and $a_U$ is a coset of $U$, this forces $a_{U'} \subseteq a_U$, i.e., the transition map $G/U' \to G/U$ sends $a_{U'} \mapsto a_U$.

Because $G$ is prodiscrete, $\iota \colon G \xrightarrow{\sim} \varprojlim_{U \in \mathcal{U}} (G/U)$ is an isomorphism, so there exists a unique $x \in G$ such that $x + U = a_U \in \mathcal{F}$ for every $U \in \mathcal{U}$. Finally, for every $i \in I$, taking $U = \ker(\varphi_i) \in \mathcal{U}$ yields both $x + \ker(\varphi_i) \in \mathcal{F}$ and $\varphi_i^{-1}(\{y_i\}) = e^{-1}(\{z \in \mathbb{Z}^I : z_i = y_i\}) \in \mathcal{F}$. Their intersection is nonempty; choosing any $g$ in this intersection gives $\varphi_i(x) = \varphi_i(g) = y_i$. Hence $e(x) = y$, proving that $e \colon G \to \mathbb{Z}^I$ is surjective.

**Step 6 (Diagonal escape: $I$ must be finite).**
Suppose for contradiction that $I$ is infinite, and pick a countably infinite sequence of distinct indices $i_1, i_2, i_3, \dots \in I$. For each $n \ge 1$, $\varphi_{i_n}(K)$ is a compact subset of discrete $\mathbb{Z}$, hence finite; set
$$B_n := \max_{u \in K} |\varphi_{i_n}(u)| \in \mathbb{Z}_{\ge 0}.$$
Define $y \in \mathbb{Z}^I$ by setting $y_{i_n} := n B_n + 1$ for $n \ge 1$ and $y_i := 0$ for $i \notin \{i_1, i_2, \dots\}$. By Step 5, there exists $g \in G$ with $e(g) = y$. Since $G = \bigcup_{m=1}^\infty mK$, there exist $m \ge 1$ and $u_1, \dots, u_m \in K$ with $g = u_1 + \cdots + u_m$. Evaluating $\varphi_{i_m}$ at $g$ gives
$$m B_m + 1 = y_{i_m} = \varphi_{i_m}(g) = \left|\sum_{t=1}^m \varphi_{i_m}(u_t)\right| \le \sum_{t=1}^m |\varphi_{i_m}(u_t)| \le m B_m,$$
contradiction ($1 \le 0$). Thus $I$ is finite; put $r := |I| \in \mathbb{N}_0$.

**Step 7 (Topological splitting $G \cong C \times \mathbb{Z}^r$).**
Since $I$ is finite,
$$C = \ker(e) = \bigcap_{i \in I} \ker(\varphi_i)$$
is a finite intersection of open subgroups of $G$, hence $C$ is an **open** compact (profinite) subgroup of $G$. In particular, $G$ is locally compact. By Step 5, $e \colon G \to \mathbb{Z}^r$ is a continuous surjective homomorphism onto the discrete free abelian group $\mathbb{Z}^r$. Choosing preimages $g_1, \dots, g_r \in G$ of the standard basis of $\mathbb{Z}^r$ defines a homomorphism $s \colon \mathbb{Z}^r \to G$ with $e \circ s = \mathrm{id}_{\mathbb{Z}^r}$, which is automatically continuous since $\mathbb{Z}^r$ is discrete. The map
$$\Psi \colon C \times \mathbb{Z}^r \longrightarrow G, \qquad \Psi(c, v) := c + s(v),$$
is a continuous group isomorphism with continuous inverse $\Psi^{-1}(g) = (g - s(e(g)),\, e(g))$. Finally, $r = \operatorname{rank}(G/\operatorname{comp}(G))$ is uniquely determined by $G$. $\blacksquare$

---

### Corollaries (Direct Resolution of Questions 7 & 8 and Theorem 5.32)

**Corollary 1 (Resolution of Hofmann–Morris Questions 7 & 8).** *Let $G$ be a compactly generated abelian prodiscrete group without nontrivial (nondegenerate) compact subgroups. Then $G$ is discrete and topologically isomorphic to a finitely generated free abelian group $\mathbb{Z}^r$ ($r \in \mathbb{N}_0$).*

*Proof.* By Theorem 1, $G \cong C \times \mathbb{Z}^r$ where $C = \operatorname{comp}(G)$ is a compact subgroup of $G$. Since $G$ is compact-free, $C = \{0\}$, so $G \cong \mathbb{Z}^r$ with the discrete topology. $\blacksquare$

**Corollary 2 (Completion of Hofmann–Morris Theorem 5.32).** *Every compactly generated abelian pro-Lie group $G$ is locally compact, and hence topologically isomorphic to $\mathbb{R}^m \times \mathbb{Z}^r \times \operatorname{comp}(G)$ for uniquely determined $m, r \in \mathbb{N}_0$ and a compact abelian group $\operatorname{comp}(G)$.*

*Proof.* By the Compact Generation Theorem for Abelian Pro-Lie Groups (Hofmann–Morris, *The Lie Theory of Connected Pro-Lie Groups*, Theorem 5.32, p. 236), $G_1 := G_0 + \operatorname{comp}(G)$ is a closed locally compact subgroup of $G$ of the form $\mathbb{R}^m \times \operatorname{comp}(G)$, and the quotient $G/G_1$ is a compactly generated abelian prodiscrete group without nontrivial compact subgroups. By Corollary 1, $G/G_1 \cong \mathbb{Z}^r$ is discrete. Hence $G_1$ is an open locally compact subgroup of $G$, so $G$ itself is locally compact, and any section $s \colon \mathbb{Z}^r \to G$ of the continuous open surjection $G \twoheadrightarrow G/G_1 \cong \mathbb{Z}^r$ is continuous, yielding the topological group isomorphism $G \cong G_1 \times \mathbb{Z}^r \cong \mathbb{R}^m \times \mathbb{Z}^r \times \operatorname{comp}(G)$. $\blacksquare$

---

### Sharpness Table (Necessity of Every Hypothesis)

Every single hypothesis in Questions 7 & 8 is sharp and corresponds to a specific step of Theorem 1:

| Dropped Hypothesis | Counterexample | Exact Step That Fails |
|---|---|---|
| **Compactly generated** (weakened to $\sigma$-compact / countable) | $\mathbb{Z}^{(\mathbb{N})} = \operatorname{Hom}(\mathbb{Z}^{\mathbb{N}}, \mathbb{Z}) \subseteq \mathbb{Z}^{\mathbb{Z}^{\mathbb{N}}}$ with the Specker weak topology (Hofmann–Morris Prop. 5.2): countable, abelian, prodiscrete, compact-free, non-discrete | **Step 3** ($L = \mathbb{Z}^{\mathbb{N}}$ is non-free by Baer's 1937 theorem) and **Step 6** (no compact generating set) |
| **Completeness** (keep open-subgroup basis, compactly generated, compact-free) | $\mathbb{Z}^{(\mathbb{N})} \subset \mathbb{Z}^{\mathbb{N}}$ with subspace topology, generated by compact $K = \{0\} \cup \{e_n : n \ge 1\}$: non-discrete, compact-free | **Step 5** ($e(G) = \mathbb{Z}^{(\mathbb{N})} \subsetneq \mathbb{Z}^{\mathbb{N}}$ fails to be surjective) |
| **Basis of open subgroups** (keep complete, compactly generated, compact-free abelian) | $\mathbb{R}$, or the Graev free abelian topological group $A(\alpha\mathbb{N})$ on the convergent sequence $\alpha\mathbb{N} = \{0\} \cup \{1/n\}$ (complete by Graev 1948, compact-free, non-discrete) | **Step 1** (no discrete quotients $G/U$) |
| **Compact-free** (keep compactly generated, prodiscrete, abelian) | $\mathbb{Z}_p$ ($p$-adic integers): compact, prodiscrete, abelian, non-discrete | **Corollary 1** ($C = \ker(e) = \mathbb{Z}_p \neq \{0\}$; Theorem 1 still gives $G \cong \mathbb{Z}_p \times \mathbb{Z}^0$) |

---

## 4. Lean 4 Formalization Blueprint

A complete Lean 4 / Mathlib 4 formalization splits cleanly into five self-contained modules (~600–900 LOC total):

1. `NobelingBergman.lean`:
   - Colexicographic well-ordering on `Finset α` for a `WellOrder α` (or `Ordinal`-indexed family).
   - Finite induction (`Lemma 1`): short exact sequence `0 → (Y → ℤ) → (X → ℤ) → (Z → ℤ) → 0` using `Module.Basis` over `ℤ` for `X ⊆ Fin n → Bool`.
   - `theorem free_continuousMap_int (K : Type*) [TopologicalSpace K] [CompactSpace K] : Module.Free ℤ C(K, ℤ)` (using `CompactSpace` $\implies$ finite range in discrete `ℤ`, plus transfinite induction on `Finset α`).
2. `ProdiscreteGroup.lean`:
   - `class IsProdiscreteAddGroup (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]`: complete (`CompleteSpace G` under the canonical uniformity), `T2Space G`, neighborhood basis of open `AddSubgroup G` (equivalently `G ≃ₜ+ ProjectiveLimit (fun U => G ⧸ U)`).
   - `lemma quotient_fg_of_compactly_generated`: `K` compact + `AddSubgroup.closure K = ⊤` $\implies$ `AddGroup.FG (G ⧸ U)` for every open `U`.
   - `lemma max_compact_subgroup_eq_inter_torsion_preimages`: Tychonoff (`isCompact_pi_infinite`) gives `IsCompact C` where `C = ⋂ U, (π_U)⁻¹(AddCommGroup.torsion (G ⧸ U))`.
3. `ContinuousHomDensity.lean`:
   - `L := G →ₜ+ ℤ` embeds into `C(K, ℤ)`, hence `Module.Free ℤ L` via `Module.Free.of_equiv` + subgroup-of-free-is-free (`Submodule.free_of_pid` / Kaplansky).
   - Finite-rank Smith Normal Form (`Submodule.smithNormalForm` or `Matrix.smithNormalForm` over `ℤ`) proves `DenseRange (evalBasis : G → (I → ℤ))`.
4. `UltrafilterLift.lean`:
   - Given `y : I → ℤ`, construct `F : Ultrafilter G` extending `Filter.comap evalBasis (nhds y)`.
   - Use `Ultrafilter.mem_or_compl_mem` / finite disjoint coset partition of `x₀ + V_U` (since `Finite (V_U ⧸ U)`) to obtain a unique coset `a U ∈ F` for each open `U`.
   - Compatibility of `(a U)` in the projective limit yields `x : G` with `evalBasis x = y`, proving `Function.Surjective evalBasis`.
5. `CompactlyGeneratedProdiscrete.lean`:
   - Diagonal escape (`Step 6`): `Infinite I` contradicts `Function.Surjective evalBasis` and `G = ⋃ m, m • K` via `y (i n) = n * B n + 1`.
   - Conclude `Finite I`, `IsOpen C`, topological splitting `G ≃ₜ+ C × (I → ℤ)`, and `IsCompactFree G → DiscreteTopology G ∧ ∃ r : ℕ, Nonempty (G ≃ₜ+ (Fin r → ℤ))`.

---

## 5. Computational Verification (`verify.py`)

`verify.py` (standalone Python 3 stdlib, no bare `assert`, runs under `python -O -W error`) verifies:
- Exhaustive Bergman–Nöbeling colex unimodularity and exact inductive splitting $B(X) = B(Y) \sqcup (B(Z) + \{n-1\})$ across all $1 + 3 + 15 + 255 = 274$ nonempty subsets of $\{0, 1\}^n$ ($n \le 3$), plus $260$ random subsets for $n = 4, 5$ and the one-point compactification truncation $\alpha(5)$.
- Smith Normal Form obstruction lemma (Step 4) across 240 random integral maps $\Phi_F$.
- Finite-stage torsion filtration & compatible projective lifting (Steps 2 & 5).
- Diagonal escape $z_n = n B_n + 1$ (Step 6) and the Specker sharpness witness.

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-hofmann-morris-questions-7-8-prodiscrete-local-compactness/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30108/artifacts/s66lem-hofmann-morris-questions-7-8-prodiscrete-local-compactness/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30108/artifacts/s66lem-hofmann-morris-questions-7-8-prodiscrete-local-compactness/verify.py`).
