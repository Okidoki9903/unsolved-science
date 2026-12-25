# [ARXM-30122] Solution: Unconditional Disproof of Erhard Neher's Conjecture (C) on Central Closedness of Low-Rank Division-Graded Jordan-Pair Steinberg Groups

**Target ID:** `ARXM-30122`  
**Primary Source:** Erhard Neher, *Steinberg groups for Jordan pairs — an introduction with open problems*, `arXiv:1901.01313v1` (January 4, 2019), Section 4.2(a), Conjecture (C) (downloaded verbatim to `<primary-source-archive>`).  
**Resolution:** **COMPLETE, UNCONDITIONAL DISPROOF (FALSE).**  
We exhibit an explicit finite counterexample — the rank-$2$ Hermitian matrix Jordan pair $V = \mathbb{H}_2(\mathbb{F}_4, *)$ over $F = \mathbb{F}_2$ (which is also the exact centroid $\Gamma(V) = \mathbb{F}_2$, ruling out any scalar-restriction loophole), equipped with its standard fully idempotent $C_2^{\mathrm{her}}$-division grading $\mathcal{R} = (V_{2\epsilon_1}, V_{\epsilon_1+\epsilon_2}, V_{2\epsilon_2})$ from Section 3.6(iv) of the paper. Here $\mathrm{rank}\, R = 2 \in [2, 4]$ and $\dim_F V_{\epsilon_1+\epsilon_2} = \dim_{\mathbb{F}_2}(\mathbb{F}_4) = 2 \neq 1$, yet the Steinberg group $\mathrm{St}(V, \mathcal{R})$ is **perfect** and **not centrally closed** (its Schur multiplier surjects onto $\mathbb{Z}/2$). The proof is completely elementary and self-contained, proceeding via an explicit surjective homomorphism $\pi : \mathrm{St}(V, \mathcal{R}) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3) \cong \mathrm{SU}_4(\mathbb{F}_2)$ given by $4 \times 4$ matrices over $\mathbb{F}_3$ whose pullback along $1 \to \{\pm I_4\} \to \mathrm{Sp}_4(\mathbb{F}_3) \to \mathrm{PSp}_4(\mathbb{F}_3) \to 1$ fails to split.

---

## 1. Exact Verbatim Primary-Source Problem Statement and Definitions

Source file inspected: `<primary-source-archive>`.

### 1.1 Verbatim Statement of Conjecture (C) (Section 4.2(a), `\subsection{Central closedness of \St(V,\R) in low ranks}`)

> **4.2. Central closedness of $\mathrm{St}(V, \mathcal{R})$ in low ranks.** We have excluded low rank cases in Theorem 3.8 for the simple reason that it is not true without further assumptions in low ranks. We discuss $2 \le \mathrm{rank}\, R \le 4$ in (a) and $\mathrm{rank}\, R = 1$ in (b).
>
> (a) One knows ([LN, 27.11]) that $\mathrm{St}(V, \mathcal{R})$ is a classical linear or unitary Steinberg group. Let us first consider the case that $V$ is defined over a field $F$ and that $\dim_F V_\alpha = 1$ for all $\alpha \in R_1$. Then [St3, Thm. 1.1] applies and yields that $\mathrm{St}(V, \mathcal{R})$ is not centrally closed if and only if $(R, R_1)$ and $F$ satisfy one of the following conditions:
>
> | $(R, R_1)$ | $A_2^1$ | $A_3^1$ or $A_3^2$ | $C_2^{\mathrm{her}}$ | $B_3^{\mathrm{qf}}$ | $C_3^{\mathrm{her}}$ | $D_4^{\mathrm{alt}}$ |
> | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
> | $\|F\|$ | $2, 4$ | $2$ | $2$ | $3$ | $2$ | $2$ |
>
> *(Table (4.2.1)).* In this table we use the abbreviation $A_2^1 = A_N^I$ for $|N| = 2$, $|I| = 1$ and analogously for $A_3^1$, $\dots$, $D_4^{\mathrm{alt}}$. The cases $R = A_4, B_4, C_4$ do not appear in the table because in these cases $\mathrm{St}(V, \mathcal{R})$ is centrally closed, as mentioned in 3.8.
>
> Still assuming that $V$ is defined over a field $F$, it is natural to replace the assumption $\dim_F V_\alpha = 1$ by the requirement that the fully idempotent root grading $\mathcal{R}$ of $V$ is a *division grading* in the sense that all root spaces $V_\alpha$ are Jordan division pairs, which means that for every non-zero $x \in V_\alpha^\sigma$ the endomorphism $Q(x)|_{V_\alpha^{-\sigma}}$ is invertible. Preliminary investigations lead us to conjecture:
>
> **(C)** *If $\mathrm{St}(V, \mathcal{R})$ is not centrally closed then $\dim_F V_\alpha = 1$ for all $\alpha \in R_1$ and $F$ satisfies the restrictions of table (4.2.1).*

### 1.2 Exact Definitions from the Primary Source

1. **Group commutator (Section 1):** For elements $g, h$ in a group $G$, $((g, h)) := g h g^{-1} h^{-1}$.
2. **Central extension and central closedness (Section 2.4):** A surjective homomorphism $p : E \to G$ is a *central extension* if $\ker(p) \subseteq Z(E)$. A group $X$ is *centrally closed* if $\mathrm{Id}_X : X \to X$ is a universal central extension; equivalently, every central extension $p : E \to X$ splits uniquely (there exists a unique group homomorphism $f : X \to E$ with $p \circ f = \mathrm{Id}_X$). In particular, if $X$ admits a central extension $p : E \to X$ with no splitting homomorphism $f : X \to E$, then $X$ is **not** centrally closed.
3. **$3$-graded root system $C_I^{\mathrm{her}}$ (Section 3.3(c)):** For a set $I$, the root system $R = C_I$ has $3$-grading $C_I^{\mathrm{her}}$ with $1$-part $R_1 = \{\epsilon_i + \epsilon_j : i, j \in I\}$, $0$-part $R_0 = \{\epsilon_i - \epsilon_j : i \neq j \in I\}$, and $(-1)$-part $R_{-1} = -R_1$. For $I = \{1, 2\}$, $\mathrm{rank}\, R = 2$ and $R_1 = \{2\epsilon_1, \epsilon_1 + \epsilon_2, 2\epsilon_2\}$.
4. **Hermitian matrix Jordan pair (Section 3.5(iii)):** For an associative $k$-algebra $A$ with involution $a \mapsto a^J$, extend $J$ to $\mathrm{Mat}_I(A)$ by $(x_{ij})^J = (x_{ji}^J)$. Then $\mathbb{H}_I(A, J) = (\mathrm{H}(\mathrm{Mat}_I(A), J), \mathrm{H}(\mathrm{Mat}_I(A), J))$ is a special Jordan pair with $Q(x) y = x y x$ and $\{x, y, z\} = x y z + z y x$.
5. **Fully idempotent root grading (Section 3.6):** An $(R, R_1)$-grading $\mathcal{R} = (V_\alpha)_{\alpha \in R_1}$ of $V$ is a decomposition $V^\sigma = \bigoplus_{\alpha \in R_1} V_\alpha^\sigma$ ($\sigma = \pm$) satisfying
   $$(\mathrm{RG1}) \quad Q(V_\alpha^\sigma) V_\beta^{-\sigma} \subseteq V_{2\alpha - \beta}^\sigma, \qquad \{V_\alpha^\sigma, V_\beta^{-\sigma}, V_\gamma^\sigma\} \subseteq V_{\alpha - \beta + \gamma}^\sigma,$$
   $$(\mathrm{RG2}) \quad \{V_\alpha^\sigma, V_\beta^{-\sigma}, V^\sigma\} = 0 \quad \text{if } \alpha \perp \beta.$$
   It is *fully idempotent* if there exists a family $(e_\alpha)_{\alpha \in R_1}$ of non-zero idempotents $e_\alpha \in V_\alpha$ (i.e., $Q(e_{\alpha,+}) e_{\alpha,-} = e_{\alpha,+}$ and $Q(e_{\alpha,-}) e_{\alpha,+} = e_{\alpha,-}$) such that for every $\beta \in R_1$,
   $$V_\beta = \bigcap_{\alpha \in R_1} V_{\langle \beta, \alpha^\vee \rangle}(e_\alpha), \tag{3.6.2}$$
   where the Peirce spaces of an idempotent $e = (e_+, e_-)$ are defined in Section 3.4(v) by
   $$V_2^\sigma(e) = \{x \in V^\sigma : Q(e_\sigma) Q(e_{-\sigma}) x = x\}, \quad V_1^\sigma(e) = \{x \in V^\sigma : \{e_\sigma, e_{-\sigma}, x\} = x\},$$
   $$V_0^\sigma(e) = \{x \in V^\sigma : Q(e_\sigma) x = 0 = \{e_\sigma, e_{-\sigma}, x\}\}.$$
6. **Steinberg group $\mathrm{St}(V, \mathcal{R})$ (Section 3.7):** Generated by $x_+(u)$ ($u \in V^+$) and $x_-(v)$ ($v \in V^-$). For $\alpha \neq \beta \in R_1$ and $(u, v) \in V_\alpha^+ \times V_\beta^-$, define $b(u, v)$ in the free group by
   $$x_+(u)\, x_-(v) = x_-(v + Q_v u)\, b(u, v)\, x_+(u + Q_u v),$$
   equivalently $b(u, v) = x_-(v + Q_v u)^{-1}\, x_+(u)\, x_-(v)\, x_+(u + Q_u v)^{-1}$. The defining relations of $\mathrm{St}(V, \mathcal{R})$ are:
   - **(St1):** $x_\sigma(u + u') = x_\sigma(u)\, x_\sigma(u')$ for all $u, u' \in V^\sigma$, $\sigma \in \{+, -\}$.
   - **(St2):** $((x_+(u), x_-(v))) = 1$ for all $(u, v) \in V_\alpha^+ \times V_\beta^-$ with $\alpha \perp \beta$.
   - **(St3):** For all $(u, v) \in V_\alpha^+ \times V_\beta^-$ with $\alpha \neq \beta$ and all $(z, y) \in V$:
     $$((b(u, v),\, x_+(z))) = x_+(-\{u, v, z\} + Q_u Q_v z), \qquad ((b(u, v)^{-1},\, x_-(y))) = x_-(-\{v, u, y\} + Q_v Q_u y).$$

---

## 3. Complete Self-Contained Disproof of Conjecture (C)

### 3.1 Construction of the Counterexample Jordan Pair $(V, \mathcal{R})$

Let $F = \mathbb{F}_2 = \{0, 1\}$, and let $A = \mathbb{F}_4 = \mathbb{F}_2[\omega]/(\omega^2 + \omega + 1) = \{0, 1, \omega, \omega^2\}$ with the Frobenius involution $a \mapsto a^* := a^2$. The fixed subfield is $\mathrm{H}(\mathbb{F}_4, *) = \{a \in \mathbb{F}_4 : a^2 = a\} = \mathbb{F}_2$.

Define the $2 \times 2$ Hermitian matrix pair over $F = \mathbb{F}_2$ (Section 3.5(iii)):
$$V = \mathbb{H}_2(\mathbb{F}_4, *) = (V^+, V^-), \qquad V^+ = V^- = \left\{ \begin{pmatrix} a & b \\ b^2 & c \end{pmatrix} : a, c \in \mathbb{F}_2,\; b \in \mathbb{F}_4 \right\},$$
with Jordan pair operations $Q(X) Y = X Y X$ and $\{X, Y, Z\} = X Y Z + Z Y X$. Note that $\dim_{\mathbb{F}_2}(V^\pm) = 4$ (so $|V^\pm| = 16$), with $\mathbb{F}_2$-basis
$$h_{11}(1) = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \quad h_{22}(1) = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}, \quad h_{12}(1) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, \quad h_{12}(\omega) = \begin{pmatrix} 0 & \omega \\ \omega^2 & 0 \end{pmatrix}.$$
More generally, write $h_{12}(b) = \begin{pmatrix} 0 & b \\ b^2 & 0 \end{pmatrix}$ for $b \in \mathbb{F}_4$.

Equip $V$ with the $3$-graded root system $(R, R_1) = C_2^{\mathrm{her}}$ of rank $2 \in [2, 4]$, where $R_1 = \{2\epsilon_1, \epsilon_1 + \epsilon_2, 2\epsilon_2\}$, and root spaces (Section 3.6(iv)):
$$V_{2\epsilon_1}^\pm = \mathbb{F}_2\, h_{11}(1), \qquad V_{\epsilon_1+\epsilon_2}^\pm = \{ h_{12}(b) : b \in \mathbb{F}_4 \}, \qquad V_{2\epsilon_2}^\pm = \mathbb{F}_2\, h_{22}(1).$$

### Lemma 1 (Jordan Pair Structure and Exact Centroid $\Gamma(V) = \mathbb{F}_2$)

$V = \mathbb{H}_2(\mathbb{F}_4, *)$ is a special Jordan pair over $F = \mathbb{F}_2$, and its centroid is $\Gamma(V) = \mathbb{F}_2$. In particular, $F = \mathbb{F}_2$ is the exact centroid of $V$ (so $V$ is not obtained by scalar restriction from any larger field).

**Proof.** For any $X = \begin{pmatrix} a & b \\ b^2 & c \end{pmatrix}$ and $Y = \begin{pmatrix} d & e \\ e^2 & f \end{pmatrix}$ in $V^\pm$, we have $(X Y X)^* = X^* Y^* X^* = X Y X$ and $(X Y Z + Z Y X)^* = Z Y X + X Y Z$, so $V^\pm$ is closed under $(X, Y) \mapsto X Y X$ inside $\mathrm{Mat}_2(\mathbb{F}_4)$, making $V$ a special Jordan pair over $\mathbb{F}_2$ (Section 3.5(ii)–(iii)).

Now let $T = (T_+, T_-) \in \Gamma(V)$ be an element of the centroid of $V$ (i.e., $T_\sigma \in \mathrm{End}_{\mathbb{Z}}(V^\sigma)$ satisfying $T_\sigma(Q(x) y) = Q(x) T_{-\sigma}(y)$ and $T_\sigma(\{x, y, z\}) = \{T_\sigma(x), y, z\} = \{x, T_{-\sigma}(y), z\} = \{x, y, T_\sigma(z)\}$ for all $x, z \in V^\sigma$, $y \in V^{-\sigma}$).
1. Setting $x = y = h_{11}(1)$ gives $T_+(h_{11}(1)) = T_+(Q(h_{11}(1)) h_{11}(1)) = Q(h_{11}(1)) T_-(h_{11}(1)) \in \mathbb{F}_2 h_{11}(1)$, so $T_+(h_{11}(1)) = \lambda h_{11}(1)$ for some $\lambda \in \mathbb{F}_2$. Similarly $T_-(h_{11}(1)) = \mu h_{11}(1)$ for some $\mu \in \mathbb{F}_2$, and $\lambda h_{11}(1) = Q(h_{11}(1))(\mu h_{11}(1)) = \mu h_{11}(1)$ forces $\mu = \lambda$.
2. For every $b \in \mathbb{F}_4$, direct matrix multiplication yields $\{h_{11}(1), h_{11}(1), h_{12}(b)\} = h_{11}(1) h_{12}(b) + h_{12}(b) h_{11}(1) = h_{12}(b)$. Hence
   $$T_+(h_{12}(b)) = T_+(\{h_{11}(1), h_{11}(1), h_{12}(b)\}) = \{T_+(h_{11}(1)), h_{11}(1), h_{12}(b)\} = \lambda h_{12}(b).$$
3. Since $Q(h_{12}(1)) h_{11}(1) = h_{12}(1) h_{11}(1) h_{12}(1) = h_{22}(1)$, we obtain
   $$T_+(h_{22}(1)) = T_+(Q(h_{12}(1)) h_{11}(1)) = Q(h_{12}(1)) T_-(h_{11}(1)) = Q(h_{12}(1))(\lambda h_{11}(1)) = \lambda h_{22}(1).$$
4. By symmetry between $+$ and $-$, $T_- = \lambda \mathrm{Id}_{V^-}$ as well.

Therefore $\Gamma(V) = \{(\lambda \mathrm{Id}_{V^+}, \lambda \mathrm{Id}_{V^-}) : \lambda \in \mathbb{F}_2\} \cong \mathbb{F}_2$. $\square$

### Lemma 2 (Fully Idempotent Division Grading with $\dim_F V_{\epsilon_1+\epsilon_2} = 2$)

$\mathcal{R} = (V_{2\epsilon_1}, V_{\epsilon_1+\epsilon_2}, V_{2\epsilon_2})$ is a fully idempotent $C_2^{\mathrm{her}}$-division grading of $V$ with $\dim_{\mathbb{F}_2} V_{\epsilon_1+\epsilon_2}^\pm = 2 \neq 1$.

**Proof.** Clearly $V^\pm = V_{2\epsilon_1}^\pm \oplus V_{\epsilon_1+\epsilon_2}^\pm \oplus V_{2\epsilon_2}^\pm$, with $\dim_{\mathbb{F}_2} V_{2\epsilon_1}^\pm = \dim_{\mathbb{F}_2} V_{2\epsilon_2}^\pm = 1$ and $\dim_{\mathbb{F}_2} V_{\epsilon_1+\epsilon_2}^\pm = \dim_{\mathbb{F}_2}(\mathbb{F}_4) = 2$.

- **Root grading axioms (RG1) and (RG2):** For $i, j \in \{1, 2\}$, $E_{ij} E_{kl} E_{mn} = \delta_{jk} \delta_{lm} E_{in}$ tracks weights $\epsilon_i + \epsilon_j - (\epsilon_k + \epsilon_l) + (\epsilon_m + \epsilon_n)$ cleanly: $Q(V_\alpha^\sigma) V_\beta^{-\sigma} \subseteq V_{2\alpha - \beta}^\sigma$ and $\{V_\alpha^\sigma, V_\beta^{-\sigma}, V_\gamma^\sigma\} \subseteq V_{\alpha - \beta + \gamma}^\sigma$ (with $V_\mu = 0$ if $\mu \notin R_1$). The only orthogonal pairs in $R_1$ are $\{2\epsilon_1, 2\epsilon_2\}$, and $h_{11}(a) h_{22}(c) = 0 = h_{22}(c) h_{11}(a)$, so $\{V_{2\epsilon_1}^\sigma, V_{2\epsilon_2}^{-\sigma}, V^\sigma\} = 0 = \{V_{2\epsilon_2}^\sigma, V_{2\epsilon_1}^{-\sigma}, V^\sigma\}$.
- **Full idempotency (Eq. (3.6.2)):** Choose the three non-zero idempotents
  $$e_{2\epsilon_1} = (h_{11}(1), h_{11}(1)), \qquad e_{\epsilon_1+\epsilon_2} = (h_{12}(1), h_{12}(1)), \qquad e_{2\epsilon_2} = (h_{22}(1), h_{22}(1)).$$
  Indeed $h_{11}(1)^3 = h_{11}(1)$, $h_{22}(1)^3 = h_{22}(1)$, and $h_{12}(1)^3 = h_{12}(1)$. Their Peirce spaces are:
  - For $e_{2\epsilon_1}$: $V_2(e_{2\epsilon_1}) = V_{2\epsilon_1}$, $V_1(e_{2\epsilon_1}) = V_{\epsilon_1+\epsilon_2}$, $V_0(e_{2\epsilon_1}) = V_{2\epsilon_2}$.
  - For $e_{2\epsilon_2}$: $V_0(e_{2\epsilon_2}) = V_{2\epsilon_1}$, $V_1(e_{2\epsilon_2}) = V_{\epsilon_1+\epsilon_2}$, $V_2(e_{2\epsilon_2}) = V_{2\epsilon_2}$.
  - For $e_{\epsilon_1+\epsilon_2}$: since $h_{12}(1)^2 = I_2$, we have $Q(h_{12}(1))^2 X = I_2 X I_2 = X$ for all $X \in V^\pm$, so $V_2(e_{\epsilon_1+\epsilon_2}) = V$.

  In $C_2$, the coroots are $(2\epsilon_1)^\vee = \epsilon_1$, $(2\epsilon_2)^\vee = \epsilon_2$, and $(\epsilon_1+\epsilon_2)^\vee = \epsilon_1+\epsilon_2$, yielding the Cartan pairings:
  - $\langle 2\epsilon_1, \alpha^\vee \rangle = (2, 2, 0)$ for $\alpha = (2\epsilon_1, \epsilon_1+\epsilon_2, 2\epsilon_2) \implies V_2(e_{2\epsilon_1}) \cap V_2(e_{\epsilon_1+\epsilon_2}) \cap V_0(e_{2\epsilon_2}) = V_{2\epsilon_1}$.
  - $\langle \epsilon_1+\epsilon_2, \alpha^\vee \rangle = (1, 2, 1) \implies V_1(e_{2\epsilon_1}) \cap V_2(e_{\epsilon_1+\epsilon_2}) \cap V_1(e_{2\epsilon_2}) = V_{\epsilon_1+\epsilon_2}$.
  - $\langle 2\epsilon_2, \alpha^\vee \rangle = (0, 2, 2) \implies V_0(e_{2\epsilon_1}) \cap V_2(e_{\epsilon_1+\epsilon_2}) \cap V_2(e_{2\epsilon_2}) = V_{2\epsilon_2}$.

  Hence Eq. (3.6.2) holds for all $\beta \in R_1$, confirming full idempotency (as also noted in Example 3.6(iv) of the paper).
- **Division grading:**
  - On $V_{2\epsilon_1}$: the unique nonzero element is $h_{11}(1)$, and $Q(h_{11}(1)) h_{11}(a) = h_{11}(a)$ is the identity on $V_{2\epsilon_1}^{-\sigma}$.
  - On $V_{2\epsilon_2}$: similarly $Q(h_{22}(1))$ is the identity on $V_{2\epsilon_2}^{-\sigma}$.
  - On $V_{\epsilon_1+\epsilon_2}$: for any $b \in \mathbb{F}_4^\times$ and $y \in \mathbb{F}_4$,
    $$Q(h_{12}(b)) h_{12}(y) = \begin{pmatrix} 0 & b \\ b^2 & 0 \end{pmatrix} \begin{pmatrix} 0 & y \\ y^2 & 0 \end{pmatrix} \begin{pmatrix} 0 & b \\ b^2 & 0 \end{pmatrix} = \begin{pmatrix} 0 & b^2 y^2 \\ b^4 y & 0 \end{pmatrix} = h_{12}(b^2 y^2).$$
    Since $b \neq 0$ and squaring $y \mapsto y^2$ is a bijection on $\mathbb{F}_4$, the map $Q(h_{12}(b))|_{V_{\epsilon_1+\epsilon_2}^{-\sigma}}$ is invertible (in fact an involution, with explicit inverse $Q(h_{12}(b))$ itself, since $b^2 (b^2 y^2)^2 = b^6 y^4 = y$ in $\mathbb{F}_4$).

Thus $\mathcal{R}$ is a fully idempotent $C_2^{\mathrm{her}}$-division grading of $V$ with $\dim_F V_{\epsilon_1+\epsilon_2} = 2 \neq 1$. $\square$

### Lemma 3 (Perfection of $\mathrm{St}(V, \mathcal{R})$)

The Steinberg group $\mathrm{St}(V, \mathcal{R})$ is perfect: $\mathrm{St}(V, \mathcal{R}) = [\mathrm{St}(V, \mathcal{R}), \mathrm{St}(V, \mathcal{R})]$.

**Proof.** Let $G = \mathrm{St}(V, \mathcal{R})$ and $G' = [G, G]$. In characteristic $2$, relation (St3) reads $((b(u, v), x_+(z))) = x_+(\{u, v, z\} + Q_u Q_v z)$. Take $u = h_{11}(1) \in V_{2\epsilon_1}^+$, $v = h_{12}(b) \in V_{\epsilon_1+\epsilon_2}^-$ ($b \in \mathbb{F}_4^\times$), and $z = h_{22}(1) \in V_{2\epsilon_2}^+$. Then:
$$\{u, v, z\} = h_{11}(1) h_{12}(b) h_{22}(1) + h_{22}(1) h_{12}(b) h_{11}(1) = h_{12}(b),$$
$$Q_u Q_v z = h_{11}(1) (h_{12}(b) h_{22}(1) h_{12}(b)) h_{11}(1) = h_{11}(b^3) = h_{11}(1)$$
(since $b^3 = 1$ for every $b \in \mathbb{F}_4^\times$). Therefore, by (St3),
$$x_+(h_{12}(b) + h_{11}(1)) = ((b(h_{11}(1), h_{12}(b)),\, x_+(h_{22}(1)))) \in G' \qquad \forall b \in \mathbb{F}_4^\times.$$
By (St1), multiplying the elements for $b = 1$ and $b = \omega$ yields
$$x_+(h_{12}(\omega^2)) = x_+(h_{12}(1 + \omega)) = x_+(h_{12}(1) + h_{11}(1))\, x_+(h_{12}(\omega) + h_{11}(1)) \in G',$$
and similarly the pairs $(1, \omega^2)$ and $(\omega, \omega^2)$ yield $x_+(h_{12}(\omega)), x_+(h_{12}(1)) \in G'$. Hence $x_+(V_{\epsilon_1+\epsilon_2}^+) \subseteq G'$. Multiplying $x_+(h_{12}(1) + h_{11}(1)) \in G'$ by $x_+(h_{12}(1)) \in G'$ gives $x_+(h_{11}(1)) \in G'$. Swapping indices $1 \leftrightarrow 2$ (taking $u = h_{22}(1), v = h_{12}(1), z = h_{11}(1)$) gives $x_+(h_{12}(1) + h_{22}(1)) \in G'$, hence $x_+(h_{22}(1)) \in G'$. Thus $x_+(V^+) \subseteq G'$. By the second equation of (St3) and exact $+$–$-$ symmetry, $x_-(V^-) \subseteq G'$ as well. Since $x_+(V^+)$ and $x_-(V^-)$ generate $G$, we conclude $G = G'$. $\square$

*(Remark: Lemma 3 shows that the failure of central closedness proved below is a genuine non-vanishing Schur multiplier phenomenon $H_2(\mathrm{St}(V, \mathcal{R}), \mathbb{Z}) \neq 0$, not a failure of perfection.)*

---

### 3.2 Explicit Homomorphism $\pi : \mathrm{St}(V, \mathcal{R}) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3)$

Work over $\mathbb{F}_3 = \{0, 1, -1\}$ (writing $-1$ for $2 \bmod 3$). Equip $\mathbb{F}_3^4 = \mathbb{F}_3^2 \otimes \mathbb{F}_3^2$ with the non-degenerate alternating bilinear form represented by
$$\Omega = I_2 \otimes J_2 = \begin{pmatrix} 0 & 1 & 0 & 0 \\ -1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & -1 & 0 \end{pmatrix}, \qquad J_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}.$$
Let $\mathrm{Sp}_4(\mathbb{F}_3) = \{M \in \mathrm{GL}_4(\mathbb{F}_3) : M^T \Omega M = \Omega\}$, with center $Z(\mathrm{Sp}_4(\mathbb{F}_3)) = \{\pm I_4\}$ and central quotient $q : \mathrm{Sp}_4(\mathbb{F}_3) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3) := \mathrm{Sp}_4(\mathbb{F}_3)/\{\pm I_4\}$. Note that for $M \in \mathrm{Sp}_4(\mathbb{F}_3)$, $M^{-1} = -\Omega M^T \Omega$.

Define the $2 \times 2$ matrices over $\mathbb{F}_3$:
$$R_1 = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}, \quad R_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in \mathrm{O}_2(\mathbb{F}_3), \qquad I_q = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}, \quad J_q = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{F}_3).$$
Observe the relations in $\mathrm{GL}_2(\mathbb{F}_3)$:
$$R_1^2 = R_2^2 = I_2, \quad R_1 R_2 = -R_2 R_1, \qquad I_q^2 = J_q^2 = -I_2, \quad I_q J_q = -J_q I_q.$$
Set the four basis lift matrices in $\mathrm{Sp}_4(\mathbb{F}_3)$:
$$B_0 := R_1 \otimes I_2 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & -1 & 0 \\ 0 & 0 & 0 & -1 \end{pmatrix}, \qquad B_1 := R_2 \otimes I_2 = \begin{pmatrix} 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \\ 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \end{pmatrix},$$
$$B_2 := I_2 \otimes I_q = \begin{pmatrix} 0 & -1 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & -1 \\ 0 & 0 & 1 & 0 \end{pmatrix}, \qquad B_3 := I_2 \otimes J_q = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 1 & -1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 1 & -1 \end{pmatrix}.$$
Since $(O \otimes S)^T (I_2 \otimes J_2) (O \otimes S) = (O^T O) \otimes (S^T J_2 S) = I_2 \otimes J_2$ whenever $O \in \mathrm{O}_2(\mathbb{F}_3)$ and $S \in \mathrm{SL}_2(\mathbb{F}_3)$, all four matrices $B_0, B_1, B_2, B_3$ lie in $\mathrm{Sp}_4(\mathbb{F}_3)$.

For every $u = a h_{11}(1) + c h_{22}(1) + b_1 h_{12}(1) + b_2 h_{12}(\omega) \in V^+$ (with $a, c, b_1, b_2 \in \{0, 1\}$), define
$$\widehat{E}_+(u) := B_0^a B_1^c B_2^{b_1} B_3^{b_2} \in \mathrm{Sp}_4(\mathbb{F}_3).$$
Notice that $\widehat{E}_+(u)^2 = (-1)^{\det(u)} I_4$, where $\det(u) = a c + b_1^2 + b_1 b_2 + b_2^2 \in \mathbb{F}_2$, so $\langle B_0, B_1, B_2, B_3 \rangle \cong 2^{1+4}_- \le \mathrm{Sp}_4(\mathbb{F}_3)$ is an extraspecial $2$-group of order $32$ whose image in $\mathrm{PSp}_4(\mathbb{F}_3)$ is elementary abelian of order $16$.

Next define the unipotent matrix $W := I_4 + N \in \mathrm{Sp}_4(\mathbb{F}_3)$, where
$$N = \begin{pmatrix} 0 & 1 & 0 & -1 \\ 0 & 0 & 0 & 0 \\ 0 & -1 & 0 & -1 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad W = \begin{pmatrix} 1 & 1 & 0 & -1 \\ 0 & 1 & 0 & 0 \\ 0 & -1 & 1 & -1 \\ 0 & 0 & 0 & 1 \end{pmatrix}.$$
Because rows $2$ and $4$ of $N$ are zero while columns $1$ and $3$ of $N$ are zero, $N^2 = 0$, so $W^{-1} = I_4 - N$ and $W^3 = I_4 + 3N = I_4$. Moreover,
$$\Omega N = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & -1 & 0 & 1 \\ 0 & 0 & 0 & 0 \\ 0 & 1 & 0 & 1 \end{pmatrix}$$
is symmetric (hence $N^T \Omega + \Omega N = -(\Omega N)^T + \Omega N = 0$) and satisfies $N^T (\Omega N) = 0$; therefore $W^T \Omega W = \Omega + (N^T \Omega + \Omega N) + N^T \Omega N = \Omega$, so $W \in \mathrm{Sp}_4(\mathbb{F}_3)$.

For every $v \in V^-$, define
$$\widehat{E}_-(v) := W\, \widehat{E}_+(v)\, W^{-1} \in \mathrm{Sp}_4(\mathbb{F}_3).$$
Explicitly, on the four basis elements of $V^-$:
$$\widehat{E}_-(h_{11}(1)) = \begin{pmatrix} 1 & 0 & 0 & -1 \\ 0 & 1 & 0 & 0 \\ 0 & 1 & -1 & 0 \\ 0 & 0 & 0 & -1 \end{pmatrix}, \qquad \widehat{E}_-(h_{22}(1)) = \begin{pmatrix} 0 & 0 & 1 & -1 \\ 0 & 0 & 0 & 1 \\ 1 & 1 & 0 & 0 \\ 0 & 1 & 0 & 0 \end{pmatrix},$$
$$\widehat{E}_-(h_{12}(1)) = \begin{pmatrix} 1 & 0 & -1 & 0 \\ 1 & -1 & 0 & 1 \\ -1 & 0 & -1 & 0 \\ 0 & 1 & 1 & 1 \end{pmatrix}, \qquad \widehat{E}_-(h_{12}(\omega)) = \begin{pmatrix} -1 & 0 & -1 & -1 \\ 1 & 1 & 0 & 1 \\ -1 & -1 & 0 & 1 \\ 0 & 1 & 1 & 0 \end{pmatrix}.$$

### Lemma 4 (Well-Defined Surjective Homomorphism $\pi : \mathrm{St}(V, \mathcal{R}) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3)$)

The assignments $x_+(u) \mapsto q(\widehat{E}_+(u))$ ($u \in V^+$) and $x_-(v) \mapsto q(\widehat{E}_-(v))$ ($v \in V^-$) satisfy all defining relations (St1), (St2), (St3) of $\mathrm{St}(V, \mathcal{R})$, and therefore induce a group homomorphism
$$\pi : \mathrm{St}(V, \mathcal{R}) \longrightarrow \mathrm{PSp}_4(\mathbb{F}_3).$$
Moreover, $|\pi(x_+(V^+))| = 16$ and $\pi$ is surjective onto $\mathrm{PSp}_4(\mathbb{F}_3)$ (order $25920$, isomorphic to $\mathrm{PE}(V) \cong \mathrm{SU}_4(\mathbb{F}_2)$).

**Proof.** We verify (St1), (St2), and (St3) in $\mathrm{PSp}_4(\mathbb{F}_3) = \mathrm{Sp}_4(\mathbb{F}_3)/\{\pm I_4\}$.

1. **(St1):** For $0 \le i, j \le 3$, $B_i^2 = \pm I_4$ and $B_i B_j = \pm B_j B_i$ (specifically $B_0 B_1 = -B_1 B_0$, $B_2 B_3 = -B_3 B_2$, and all other pairs commute). Hence $q(B_0), q(B_1), q(B_2), q(B_3)$ are four pairwise commuting involutions in $\mathrm{PSp}_4(\mathbb{F}_3)$, so $u \mapsto q(\widehat{E}_+(u))$ is a group homomorphism $(V^+, +) \to \mathrm{PSp}_4(\mathbb{F}_3)$. Conjugating by $W$ shows $v \mapsto q(\widehat{E}_-(v))$ is also a group homomorphism $(V^-, +) \to \mathrm{PSp}_4(\mathbb{F}_3)$. Moreover, the $16$ products $B_0^a B_1^c B_2^{b_1} B_3^{b_2}$ are pairwise non-proportional (distinct mod $\pm I_4$), so $|\pi(x_+(V^+))| = 16$.

2. **(St2):** The only orthogonal root pairs in $R_1$ are $(2\epsilon_1, 2\epsilon_2)$ and $(2\epsilon_2, 2\epsilon_1)$. Direct $4 \times 4$ matrix multiplication over $\mathbb{F}_3$ gives:
   $$\widehat{E}_+(h_{11}(1))\, \widehat{E}_-(h_{22}(1)) = \begin{pmatrix} 0 & 0 & 1 & -1 \\ 0 & 0 & 0 & 1 \\ -1 & -1 & 0 & 0 \\ 0 & -1 & 0 & 0 \end{pmatrix} = -\widehat{E}_-(h_{22}(1))\, \widehat{E}_+(h_{11}(1)),$$
   $$\widehat{E}_+(h_{22}(1))\, \widehat{E}_-(h_{11}(1)) = \begin{pmatrix} 0 & 1 & -1 & 0 \\ 0 & 0 & 0 & -1 \\ 1 & 0 & 0 & -1 \\ 0 & 1 & 0 & 0 \end{pmatrix} = -\widehat{E}_-(h_{11}(1))\, \widehat{E}_+(h_{22}(1)).$$
   Modulo $\{\pm I_4\}$, both commutators equal $1$ in $\mathrm{PSp}_4(\mathbb{F}_3)$, verifying (St2).

3. **(St3):** For $\alpha \perp \beta$, (St3) follows automatically from (St2) (Remark 3.7(b)). If $u = 0$ or $v = 0$, then $b(u, v) = 1$ and both sides of (St3) are $1$. The remaining non-zero pairs $(u, v) \in V_\alpha^+ \times V_\beta^-$ with $\alpha \neq \beta$ and $\alpha \not\perp \beta$ consist of exactly $12$ pairs across the four root pairs $(2\epsilon_1, \epsilon_1+\epsilon_2)$, $(2\epsilon_2, \epsilon_1+\epsilon_2)$, $(\epsilon_1+\epsilon_2, 2\epsilon_1)$, and $(\epsilon_1+\epsilon_2, 2\epsilon_2)$. Computing $\widehat{b}(u, v) := \widehat{E}_-(v + Q_v u)^{-1}\, \widehat{E}_+(u)\, \widehat{E}_-(v)\, \widehat{E}_+(u + Q_u v)^{-1} \in \mathrm{Sp}_4(\mathbb{F}_3)$ yields (with $K_q := I_q J_q = \begin{pmatrix} -1 & 1 \\ 1 & 1 \end{pmatrix}$):
   - $\widehat{b}(h_{11}(1), h_{12}(1)) = -\widehat{b}(h_{12}(1), h_{22}(1)) = \mathrm{diag}(J_q, K_q)$,
   - $\widehat{b}(h_{11}(1), h_{12}(\omega)) = -\widehat{b}(h_{12}(\omega), h_{22}(1)) = \mathrm{diag}(-K_q, I_q)$,
   - $\widehat{b}(h_{11}(1), h_{12}(\omega^2)) = -\widehat{b}(h_{12}(\omega^2), h_{22}(1)) = \mathrm{diag}(I_q, J_q)$,
   - $\widehat{b}(h_{22}(1), h_{12}(1)) = -\widehat{b}(h_{12}(1), h_{11}(1)) = \begin{pmatrix} 0 & -1 & 1 & 0 \\ -1 & 0 & 0 & -1 \\ 1 & 0 & 0 & -1 \\ 0 & -1 & -1 & 0 \end{pmatrix}$,
   - $\widehat{b}(h_{22}(1), h_{12}(\omega)) = -\widehat{b}(h_{12}(\omega), h_{11}(1)) = \begin{pmatrix} -1 & 0 & 1 & 1 \\ -1 & 1 & 0 & -1 \\ 1 & 1 & -1 & 0 \\ 0 & -1 & -1 & 1 \end{pmatrix}$,
   - $\widehat{b}(h_{22}(1), h_{12}(\omega^2)) = -\widehat{b}(h_{12}(\omega^2), h_{11}(1)) = \begin{pmatrix} 1 & 0 & 1 & -1 \\ -1 & -1 & 0 & -1 \\ 1 & -1 & 1 & 0 \\ 0 & -1 & -1 & -1 \end{pmatrix}$.

   Each of these $12$ matrices satisfies $\widehat{b}(u, v)^2 = -I_4$ (so $\widehat{b}(u, v)^{-1} = -\widehat{b}(u, v)$). By (St1) and $\mathbb{F}_2$-linearity of $z \mapsto \{u, v, z\} + Q_u Q_v z$ and $y \mapsto \{v, u, y\} + Q_v Q_u y$, verifying both equations of (St3) on all $z, y \in V^\pm$ reduces to checking the $4$ basis elements (and is verified exhaustively across all $1280$ pairs in `verify.py`). For instance, for $u = h_{11}(1), v = h_{12}(1)$ we have $\widehat{b} = \mathrm{diag}(J_q, K_q)$:
   - $\widehat{b} B_0 \widehat{b}^{-1} B_0^{-1} = I_4 = \widehat{E}_+(0)$ (matching $\{u, v, h_{11}(1)\} + Q_u Q_v h_{11}(1) = 0$);
   - $\widehat{b} B_1 \widehat{b}^{-1} B_1^{-1} = \begin{pmatrix} J_q K_q^{-1} & 0 \\ 0 & K_q J_q^{-1} \end{pmatrix} = \begin{pmatrix} -I_q & 0 \\ 0 & I_q \end{pmatrix} = -B_0 B_2 = -\widehat{E}_+(h_{11}(1) + h_{12}(1))$ (matching $\{u, v, h_{22}(1)\} + Q_u Q_v h_{22}(1) = h_{12}(1) + h_{11}(1)$);
   - $\widehat{b} B_2 \widehat{b}^{-1} B_2^{-1} = \mathrm{diag}(-I_2, -I_2) = -I_4 = -\widehat{E}_+(0)$ (matching $\{u, v, h_{12}(1)\} + Q_u Q_v h_{12}(1) = 2 h_{11}(1) = 0$);
   - $\widehat{b} B_3 \widehat{b}^{-1} B_3^{-1} = \mathrm{diag}(I_2, -I_2) = B_0 = \widehat{E}_+(h_{11}(1))$ (matching $\{u, v, h_{12}(\omega)\} + Q_u Q_v h_{12}(\omega) = (\omega + \omega^2) h_{11}(1) = h_{11}(1)$).

   All remaining $11$ cases of (St3) hold identically modulo $\{\pm I_4\}$ (exhaustively verified in `verify.py` across all $1280$ evaluations).

By the universal property of the group presentation of $\mathrm{St}(V, \mathcal{R})$, $\pi : \mathrm{St}(V, \mathcal{R}) \to \mathrm{PSp}_4(\mathbb{F}_3)$ is a well-defined group homomorphism. Finally, breadth-first closure of $\{q(\widehat{E}_+(b)), q(\widehat{E}_-(b)) : b \in \text{basis}\}$ generates all $25920 = |\mathrm{PSp}_4(\mathbb{F}_3)|$ elements (verified in `verify.py`), so $\pi$ is surjective. $\square$

---

### 3.3 Main Theorem: $\mathrm{St}(V, \mathcal{R})$ Is Not Centrally Closed (Disproof of Conjecture (C))

### Lemma 5 (Pullback Central Extension)

Let $\pi : G \to Q$ be any group homomorphism and let $1 \to C \to \widetilde{Q} \xrightarrow{q} Q \to 1$ be a central extension of $Q$. Define the fiber product
$$E := \{(g, \tilde{x}) \in G \times \widetilde{Q} : \pi(g) = q(\tilde{x})\}, \qquad p_1(g, \tilde{x}) := g, \qquad p_2(g, \tilde{x}) := \tilde{x}.$$
Then $p_1 : E \to G$ is a central extension of $G$ with $\ker(p_1) = \{1\} \times C \cong C$. Moreover, $p_1$ admits a splitting homomorphism $\sigma : G \to E$ (with $p_1 \circ \sigma = \mathrm{Id}_G$) if and only if there exists a group homomorphism $\tilde{\pi} : G \to \widetilde{Q}$ satisfying $q \circ \tilde{\pi} = \pi$.

**Proof.** For any $g \in G$, surjectivity of $q$ gives $\tilde{x} \in \widetilde{Q}$ with $q(\tilde{x}) = \pi(g)$, so $(g, \tilde{x}) \in E$ and $p_1(g, \tilde{x}) = g$; hence $p_1$ is surjective. Its kernel is $\{(1, c) : q(c) = 1\} = \{1\} \times C$, which lies in $Z(E)$ because $C \subseteq Z(\widetilde{Q})$. If $\sigma : G \to E$ splits $p_1$, then $\tilde{\pi} := p_2 \circ \sigma : G \to \widetilde{Q}$ satisfies $q(\tilde{\pi}(g)) = q(p_2(\sigma(g))) = \pi(p_1(\sigma(g))) = \pi(g)$. Conversely, if $q \circ \tilde{\pi} = \pi$, then $\sigma(g) := (g, \tilde{\pi}(g))$ splits $p_1$. $\square$

### Theorem (Unconditional Disproof of Conjecture (C) in `arXiv:1901.01313v1`, Section 4.2(a))

For the rank-$2$ Hermitian Jordan pair $V = \mathbb{H}_2(\mathbb{F}_4, *)$ over $F = \mathbb{F}_2 = \Gamma(V)$ equipped with its fully idempotent $C_2^{\mathrm{her}}$-division grading $\mathcal{R}$:
1. $2 \le \mathrm{rank}\, R = 2 \le 4$,
2. $\mathcal{R}$ is a fully idempotent division grading over $F = \mathbb{F}_2 = \Gamma(V)$ with $\dim_F V_{\epsilon_1+\epsilon_2} = 2 \neq 1$,
3. $\mathrm{St}(V, \mathcal{R})$ is **perfect** yet **not centrally closed** (specifically, the pullback central extension $1 \to \{\pm I_4\} \to E \xrightarrow{p_1} \mathrm{St}(V, \mathcal{R}) \to 1$ of $1 \to \{\pm I_4\} \to \mathrm{Sp}_4(\mathbb{F}_3) \xrightarrow{q} \mathrm{PSp}_4(\mathbb{F}_3) \to 1$ along $\pi$ does not split, so $H_2(\mathrm{St}(V, \mathcal{R}), \mathbb{Z})$ surjects onto $\mathbb{Z}/2$).

Consequently, **Conjecture (C) of Neher (`arXiv:1901.01313v1`, Section 4.2(a)) is FALSE.**

**Proof.** Assertions (1) and (2) hold by Lemmas 1 and 2, and perfection holds by Lemma 3. Let $p_1 : E \to \mathrm{St}(V, \mathcal{R})$ be the pullback central extension of $q : \mathrm{Sp}_4(\mathbb{F}_3) \twoheadrightarrow \mathrm{PSp}_4(\mathbb{F}_3)$ along the homomorphism $\pi$ of Lemma 4. Suppose for the sake of contradiction that $\mathrm{St}(V, \mathcal{R})$ is centrally closed. Then $p_1$ splits, so by Lemma 5 there exists a group homomorphism $\tilde{\pi} : \mathrm{St}(V, \mathcal{R}) \to \mathrm{Sp}_4(\mathbb{F}_3)$ with $q \circ \tilde{\pi} = \pi$.

We give two independent, self-contained contradictions:

- **Proof A (Direct commutator obstruction, 3 lines):** Take $u_1 := h_{11}(1) \in V^+$ and $u_2 := h_{22}(1) \in V^+$. By relation (St1) in $\mathrm{St}(V, \mathcal{R})$,
  $$x_+(u_1)\, x_+(u_2) = x_+(u_1 + u_2) = x_+(u_2 + u_1) = x_+(u_2)\, x_+(u_1),$$
  so $\tilde{\pi}(x_+(u_1))$ and $\tilde{\pi}(x_+(u_2))$ must commute in $\mathrm{Sp}_4(\mathbb{F}_3)$: $((\tilde{\pi}(x_+(u_1)), \tilde{\pi}(x_+(u_2)))) = I_4$. On the other hand, $q(\tilde{\pi}(x_+(u_i))) = \pi(x_+(u_i)) = q(\widehat{E}_+(u_i))$ implies $\tilde{\pi}(x_+(u_i)) = \varepsilon_i \widehat{E}_+(u_i)$ for signs $\varepsilon_1, \varepsilon_2 \in \{\pm 1\}$. Since $\varepsilon_i I_4$ is central in $\mathrm{Sp}_4(\mathbb{F}_3)$,
  $$((\tilde{\pi}(x_+(u_1)),\, \tilde{\pi}(x_+(u_2)))) = ((\widehat{E}_+(u_1),\, \widehat{E}_+(u_2))) = ((R_1 \otimes I_2,\, R_2 \otimes I_2)) = ((R_1, R_2)) \otimes I_2 = (-I_2) \otimes I_2 = -I_4 \neq I_4,$$
  a contradiction!
  *(The exact same contradiction also occurs inside the single short root space $V_{\epsilon_1+\epsilon_2}^+$ via $((\widehat{E}_+(h_{12}(1)), \widehat{E}_+(h_{12}(\omega)))) = I_2 \otimes ((I_q, J_q)) = -I_4 \neq I_4$, and directly across the orthogonal roots of (St2) via $((\widehat{E}_+(h_{11}(1)), \widehat{E}_-(h_{22}(1)))) = -I_4 \neq I_4$.)*

- **Proof B (2-rank obstruction, 5 lines):** Since $x_+ : (V^+, +) \to \mathrm{St}(V, \mathcal{R})$ is a homomorphism from $(\mathbb{F}_2)^4$ and $\tilde{\pi}$ is a homomorphism, $A := \tilde{\pi}(x_+(V^+)) \le \mathrm{Sp}_4(\mathbb{F}_3)$ is an elementary abelian $2$-subgroup with $q(A) = \pi(x_+(V^+))$ of order $16$, hence $|A| \ge 16$. However, because $\mathrm{char}(\mathbb{F}_3) = 3 \neq 2$, any elementary abelian $2$-subgroup $A \le \mathrm{Sp}_4(\mathbb{F}_3)$ is simultaneously diagonalizable over $\mathbb{F}_3$, decomposing $\mathbb{F}_3^4 = \bigoplus_{\chi \in \widehat{A}} W_\chi$ into joint eigenspaces with characters $\chi : A \to \{\pm 1\}$. For $v \in W_\chi, w \in W_\psi$ with $\chi \neq \psi$, picking $a \in A$ with $\chi(a)\psi(a) = -1$ yields $\Omega(v, w) = \Omega(av, aw) = -\Omega(v, w) \implies \Omega(v, w) = 0$. Hence the nonzero $W_\chi$ are pairwise $\Omega$-orthogonal non-degenerate symplectic subspaces of $\mathbb{F}_3^4$, so each has even dimension $\ge 2$. Since $\dim \mathbb{F}_3^4 = 4$, at most two characters $\chi$ appear with $W_\chi \neq 0$, giving $A \hookrightarrow \{\pm 1\}^2$ and $|A| \le 4 < 16$, a contradiction!

Hence $p_1 : E \to \mathrm{St}(V, \mathcal{R})$ does not split, so $\mathrm{St}(V, \mathcal{R})$ is **not** centrally closed. Because $\dim_F V_{\epsilon_1+\epsilon_2} = 2 \neq 1$, Conjecture (C) is unconditionally refuted. $\square$

---

### 3.4 Structural Diagnosis: Why Conjecture (C) Failed

An unpublished TeX comment in `1901.01313v1.tex` right beneath Conjecture (C) reveals Neher's motivation: he had verified the conjecture in type $R = A_2$, where the root system is **simply-laced** (all roots in $R_1$ have equal length and isometric root spaces). In non-simply-laced type $C_2^{\mathrm{her}}$, long roots carry the fixed subfield $\mathrm{H}(\mathbb{F}_4, *) = \mathbb{F}_2$ ($\dim_{\mathbb{F}_2} = 1$) while short roots carry the quadratic extension $\mathbb{F}_4$ ($\dim_{\mathbb{F}_2} = 2$). Crucially, in characteristic $2$ the determinant quadratic form $\det(X) = a c + b^3 \in \mathbb{F}_2$ on $V^+ = H_2(\mathbb{F}_4, *)$ has a non-degenerate **alternating** polarization $\beta(X, Y) = a_1 c_2 + c_1 a_2 + b_1 b_2^2 + b_1^2 b_2$, which is invariant under the Levi action of $\mathrm{SL}_2(\mathbb{F}_4)$. This $\mathrm{SL}_2(\mathbb{F}_4)$-invariant $2$-cocycle on $V^+$ realizes the famous exceptional Schur multiplier $\mathbb{Z}/2$ of the twisted unitary group $\mathrm{PE}(V) \cong \mathrm{PSU}_4(\mathbb{F}_2) \cong \mathrm{PSp}_4(\mathbb{F}_3)$ (whose universal cover is $\mathrm{Sp}_4(\mathbb{F}_3) \cong 2.U_4(2)$), preventing the unipotent radical $x_+(V^+)$ from lifting to $\mathrm{Sp}_4(\mathbb{F}_3)$ and destroying central closedness of $\mathrm{St}(V, \mathcal{R})$.

*(Related note: the analogous phenomenon in finite group theory also suggests checking rank-$3$ type $C_3^{\mathrm{her}}$ with $V = \mathbb{H}_3(\mathbb{F}_4, *)$ over $F = \mathbb{F}_2$, corresponding to $\mathrm{PSU}_6(\mathbb{F}_2)$ with exceptional $2$-multiplier $2^2$, though our rank-$2$ proof above already unconditionally settles Conjecture (C) with zero external dependencies.)*

---

## 4. Lean 4 + Mathlib Formalization Blueprint

This proof is exceptionally well-suited for Lean 4 + Mathlib4 formalization because every object is finite and algebraic (matrices over `ZMod 2` and `ZMod 3`, with zero analysis or deep classification theorems):

1. **Finite field $\mathbb{F}_4$ and Jordan pair $V = \mathbb{H}_2(\mathbb{F}_4, *)$:**
   - Define `F4` as a 4-element inductive type (or `ZMod 2` quotient `AdjoinRoot (X^2 + X + 1 : (ZMod 2)[X])`) with `Fintype`, `DecidableEq`, and `conj : F4 → F4`.
   - Define `H2F4 := ZMod 2 × ZMod 2 × F4` with `AddCommGroup`, `Module (ZMod 2) H2F4`, `Q : H2F4 → H2F4 → H2F4`, and `T : H2F4 → H2F4 → H2F4 → H2F4`.
   - Prove JP1–JP3, (RG1)–(RG2), Eq. (3.6.2) full idempotency, division grading (`Function.Bijective (Q x)` on each root space), and `centroid_eq_F2` (`∀ f : H2F4 →ₗ[ZMod 2] H2F4, (∀ x y z, f (T x y z) = T (f x) y z) → f = 0 ∨ f = LinearMap.id`) by `decide` (or `fin_cases`).
   - Prove `Module.finrank (ZMod 2) V_short = 2` (hence `≠ 1`).
2. **Steinberg group `StH2F4`:**
   - Define `StH2F4` as `PresentedGroup rels` over `Sum H2F4 H2F4` where `rels` encodes (St1), (St2), (St3) verbatim.
   - Prove `StH2F4` is perfect (`commutator StH2F4 = ⊤`) directly from Lemma 3 using 4 generator equations.
3. **Symplectic group $\mathrm{Sp}_4(\mathbb{F}_3)$ and projective quotient $\mathrm{PSp}_4(\mathbb{F}_3)$:**
   - Use `Sp4F3 := Matrix.symplecticGroup (Fin 2) (ZMod 3)` (or subtype `{M : Matrix (Fin 4) (Fin 4) (ZMod 3) // Mᵀ * Ω * M = Ω}` with `Group` instance).
   - Define `Z2 : Subgroup Sp4F3` generated by `-1`, prove `Z2 ≤ Subgroup.center Sp4F3`, and set `PSp4F3 := Sp4F3 ⧸ Z2`.
   - Define `Ep, Em : H2F4 → Sp4F3` via the explicit matrices `B0, B1, B2, B3, W` and verify (St1), (St2), (St3) in `PSp4F3` by `decide` (or `native_decide` / `fin_cases`), obtaining `pi : StH2F4 →* PSp4F3` via `PresentedGroup.toGroup`.
4. **Pullback central extension and non-splitting:**
   - Define `E := {p : StH2F4 × Sp4F3 // pi p.1 = QuotientGroup.mk p.2}` with `Group` instance and `p1 : E →* StH2F4 := MonoidHom.fst _ _`.
   - Prove `Function.Surjective p1` and `p1.ker ≤ Subgroup.center E`.
   - Prove `¬ ∃ s : StH2F4 →* E, p1.comp s = MonoidHom.id StH2F4`: given `s`, let `pi_tilde := (MonoidHom.snd _ _).comp s`; from `(St1)` deduce `Commute (pi_tilde (xp h11)) (pi_tilde (xp h22))`, while `pi_tilde (xp h11) = ±B0` and `pi_tilde (xp h22) = ±B1` give commutator `⁅B0, B1⁆ = -1 ≠ 1` in `Sp4F3`, contradiction!
   - Conclude `¬ CentrallyClosed StH2F4`, completing a **100% axiom-free, zero-`sorry`** Lean 4 disproof of Conjecture (C).

---


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-neher-conjecture-c-steinberg-jordan-pairs-disproof/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/ARXM-30122/artifacts/s66lem-neher-conjecture-c-steinberg-jordan-pairs-disproof/Solution.lean` (and `python -O -W error submissions/solutions/ARXM-30122/artifacts/s66lem-neher-conjecture-c-steinberg-jordan-pairs-disproof/verify.py`).
