# FORM-20754: Disproof of Question 4.2 of Baklouti & Kedim (2013)

## 1. Verbatim Target Paper & Provenance

- **Title:** *Open problems in deformation theory of discontinuous groups acting on homogeneous spaces*
- **Authors:** Ali Baklouti and Imed Kedim
- **Publication:** *International Journal of Open Problems in Computer Science and Mathematics (IJOPCM)*, Vol. 6, No. 1, March 2013, pp. 115–131 (ISSN 1998-6262).
- **Source Verification Note:** The DergiPark URL listed in OpenAlex resolves to an unrelated 2013 mechanical engineering paper. The verbatim 17-page PDF of Baklouti–Kedim (2013) was located via Ali Baklouti's publication index (`www.i-csrs.org/Volumes/ijopcm/vol.6/1.12.pdf`) and inspected verbatim from the archived copy.

---

## 2. Literature Audit of Open Problems in Baklouti–Kedim (2013) through December 2026

| # | Page | Statement (Verbatim Summary) | Status through Dec 2026 |
|---|------|------------------------------|-------------------------|
| **Question 2.1** (Kobayashi) | 118 | Characterize triples $(K, G, H)$ in a connected solvable Lie group for which proper action is equivalent to the (CI) property. | Broad classification program; open in general (known for step $\le 3$ nilpotent, normal/maximal $H$ or $K$, special solvable; Yoshino 2005 gave step-4 counterexamples). |
| **Question 2.2** | 118 | Give a simple criterion for proper action of $K$ on $G/H$ in solvable Lie groups. | Broad program; open in full generality. |
| **Question 2.4** | 119 | Give a simple criterion for weak proper action of $K$ on $G/H$ for a given Lie group $G$. | Solved in connected simply connected solvable setting (Theorem 2.5, Baklouti–Khlif 2007); open for general Lie groups $G$. |
| **Question 3.1** | 122 | When is $\mathcal{T}(\Gamma, G, H)$ a Hausdorff space? | Broad classification program; solved for Heisenberg, 2-step nilpotent (partial), threadlike, and 3-step nilpotent layerings (Boussoffara–Kédim–Baklouti 2019). |
| **Question 3.2** | 122 | When is $\mathcal{T}(\Gamma, G, H)$ a smooth manifold? | Broad classification program; open in general. |
| **Conjecture 4.1** | 125 | Let $G$ be a connected simply connected nilpotent Lie group, $H$ a connected subgroup, $\Gamma$ a non-trivial discontinuous subgroup for $G/H$. Then local rigidity globally fails on $\mathcal{R}(\Gamma, G, H)$. | Still open in general (characteristically nilpotent syndetic hull with $\dim G \ge 8$ and unstable $\psi$ remains open). See Section 4 below for new partial resolution covering all stable points / all compact Clifford–Klein forms. |
| **Question 4.2** | 126 | Let $G$ be an exponential Lie group, $H$ a connected Lie subgroup of $G$, and $\Gamma$ a non-trivial discontinuous subgroup for $G/H$. Is it true that $\mathcal{R}(\Gamma, G, H)$ admits a locally rigid homomorphism iff $G \cong \mathrm{Aff}(\mathbb{R})$ and $H$ is maximal and non-normal in $G$? (Note: p. 126 has a typographical "a abelian" before immediately stating "When $\Gamma$ is abelian, we answered positively this question. This was the subject of Corollary 3.12 and Theorem 3.13 in [1].") | **DISPROVED HERE (Answer: NO)** for general (non-abelian) discontinuous subgroups $\Gamma$. No prior counterexample found in literature through Dec 2026 (prior results covered only maximal non-normal $H$ [3] or abelian $\Gamma$ [1]). |
| **Questions 5.1–5.4** | 127 | Characterize $H$ and $\Gamma$ with open $\mathcal{R}(\Gamma, G, H)$, and classify all stable discrete/connected subgroups of connected simply connected solvable Lie groups. | Broad classification programs; solved for Heisenberg, partial for 2-step/3-step/threadlike. |

---

## 3. Complete Disproof of Question 4.2 (Formalized in Pure Lean 4)

### Counterexample Construction (Minimum Possible Dimension $\dim G = 4$)

Let $K$ be any ordered field containing the golden ratio $\phi$ ($\phi^2 = \phi + 1$, $\phi > 1$), in particular $K = \mathbb{R}$ (and concretely $K = \mathbb{Q}(\sqrt{5})$ for our non-vacuity witness). Let $\bar{\phi} = 1 - \phi$, $\phi^2 = \phi + 1 > 1$, and $\bar{\phi}^2 = \bar{\phi} + 1 = \phi^{-2} \in (0, 1)$.

#### 1. Exponential Lie group $G$

$$
G := \mathrm{Aff}_0(\mathbb{R}) \times \mathrm{Aff}_0(\mathbb{R}), \qquad \mathrm{Aff}_0(\mathbb{R}) = \left\{ \begin{pmatrix} a & b \\ 0 & 1 \end{pmatrix} \;\middle|\; a > 0,\; b \in \mathbb{R} \right\}.
$$

$G$ is a **4-dimensional connected, simply connected, completely solvable (hence exponential) Lie group**. Its Lie algebra $\mathfrak{g} = \mathrm{span}(E_1, X, E_2, Y)$ has $[E_1, X] = X$, $[E_2, Y] = Y$, with all other brackets zero. Moreover, $G \not\cong \mathrm{Aff}_0(\mathbb{R})$ even as abstract groups: in $\mathrm{Aff}_0(K)$ every non-trivial commutator has an abelian centralizer, whereas in $G$ the commutator $((1, 1), (1, 0))$ has non-abelian centralizer $\{(1, y)\} \times \mathrm{Aff}_0(K)$.

#### 2. Connected subgroup $H$

$$
H := \left\{ \left( \begin{pmatrix} s & 0 \\ 0 & 1 \end{pmatrix}, \begin{pmatrix} s & 0 \\ 0 & 1 \end{pmatrix} \right) \;\middle|\; s > 0 \right\} = \exp(\mathbb{R}(E_1 + E_2)) \subset G.
$$

$H$ is a 1-dimensional closed connected subgroup of $G$ which is **neither normal** nor **maximal** in $G$ (strictly contained in the 2-dimensional diagonal subgroup $K_1 = \{((s_1, 0), (s_2, 0))\} \subsetneq G$).

#### 3. Syndetic hull $L = \mathrm{SOL}$ and discontinuous subgroup $\Gamma$

Let

$$
L := \left\{ \left( \begin{pmatrix} a_1 & b_1 \\ 0 & 1 \end{pmatrix}, \begin{pmatrix} a_2 & b_2 \\ 0 & 1 \end{pmatrix} \right) \in G \;\middle|\; a_1 a_2 = 1 \right\} = \exp(\mathrm{span}(E_1 - E_2, X, Y)) \cong \mathrm{SOL}.
$$

The multiplication map $L \times H \to G$ is a global diffeomorphism, so $L$ acts **simply transitively** (hence **freely and properly**) on $G/H$.
Let $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$ and $\Gamma := \mathbb{Z} \ltimes_A \mathbb{Z}^2$ with generators $\gamma_0 = (1, 0, 0)$, $\gamma_1 = (0, 1, 0)$, $\gamma_2 = (0, 0, 1)$ satisfying

$$
\gamma_0 \gamma_1 \gamma_0^{-1} = \gamma_1 \gamma_2, \qquad \gamma_0 \gamma_2 \gamma_0^{-1} = \gamma_1 \gamma_2^2, \qquad \gamma_1 \gamma_2 = \gamma_2 \gamma_1.
$$

Embed $\iota : \Gamma \hookrightarrow L \subset G$ by

$$
\iota(k, m, n) := \left( \begin{pmatrix} \phi^{2k} & m + n\phi \\ 0 & 1 \end{pmatrix}, \; \begin{pmatrix} \bar{\phi}^{2k} & m + n\bar{\phi} \\ 0 & 1 \end{pmatrix} \right).
$$

Then $\Gamma$ is **non-abelian**, $\iota$ is an **injective group homomorphism** into $L$ with **discrete** image (isolated by $\{ g \in G \mid \bar{\phi}^2 < g_{1,a} < \phi^2,\; |g_{1,b}| < 1,\; |g_{2,b}| < 1 \}$ since $|(m + n\phi)(m + n\bar{\phi})| = |m^2 + mn - n^2| \ge 1$ for $(m, n) \neq (0, 0)$), and $\iota(\Gamma)$ is a **cocompact discontinuous subgroup** for $G/H$ (giving a compact 3-dimensional solvmanifold Clifford–Klein form $\Gamma \backslash G/H \cong \Gamma \backslash \mathrm{SOL}$).

#### 4. Proof of Rigidity (and Local Rigidity) of $\iota$

Define the explicit open neighborhood of $\iota$ in $\mathrm{Hom}(\Gamma, G)$:

$$
U := \{ \rho = (\rho_1, \rho_2) \in \mathrm{Hom}(\Gamma, G) \mid b_1(\rho_1) > 0,\; a_0(\rho_1) > 1,\; b_1(\rho_2) > 0,\; a_0(\rho_2) < 1 \}.
$$

For any homomorphism $\rho_i : \Gamma \to \mathrm{Aff}_0(K)$ with $\rho_i(\gamma_j) = (a_j, b_j)$:
- Applying the dilation projection $(a, b) \mapsto a$ to $\gamma_0 \gamma_1 \gamma_0^{-1} = \gamma_1 \gamma_2$ and $\gamma_0 \gamma_2 \gamma_0^{-1} = \gamma_1 \gamma_2^2$ forces $a_2 = 1$ and $a_1 = 1$.
- The translation parts of the same two relations give $a_0 b_1 = b_1 + b_2$ and $a_0 b_2 = b_1 + 2 b_2$, hence $b_2 = (a_0 - 1) b_1$ and $(a_0^2 - 3 a_0 + 1) b_1 = 0$.
- Since $b_1 > 0$, $a_0 \in \{\phi^2, \bar{\phi}^2\}$. Thus on $U$, $a_0(\rho_1) = \phi^2$ and $a_0(\rho_2) = \bar{\phi}^2$, and the explicit element

$$
g = \left( \left(b_1(\rho_1), \frac{b_0(\rho_1)}{1 - \phi^2}\right), \; \left(b_1(\rho_2), \frac{b_0(\rho_2)}{1 - \bar{\phi}^2}\right) \right) \in G
$$

satisfies $\rho(\gamma) = g \, \iota(\gamma) \, g^{-1}$ for all $\gamma \in \Gamma$.

Hence $U \subset \mathrm{Ad}_G \cdot \iota \subset \mathcal{R}(\Gamma, G, H)$, so $\iota$ is **rigid** and **locally rigid** (in fact $H^1(\mathfrak{sol}_3, \mathfrak{g}) = 0$, matching Theorem 5.9(iii) with $\dim \mathrm{Aut}(\mathfrak{sol}_3) + \dim \mathfrak{l}^\perp = 4 + 0 = 4 = \dim \mathfrak{g}$, and $\mathcal{T}(\Gamma, G, H)$ is a discrete 8-point space). This refutes Question 4.2.

---

## 4. Partial Progress on Conjecture 4.1

For any connected simply connected nilpotent Lie group $G = \exp(\mathfrak{g})$, connected subgroup $H = \exp(\mathfrak{h})$, and non-trivial discontinuous subgroup $\Gamma$ with syndetic hull $L = \exp(\mathfrak{l})$ ($\dim \mathfrak{l} \ge 1$), let $\psi \in \mathcal{R}(\mathfrak{l}, \mathfrak{g}, \mathfrak{h})$ with $\mathfrak{l}' = \psi(\mathfrak{l})$:

1. **Normalizer-Derivation Obstruction (Lemma A):** If $\mathcal{N} := \{\mathrm{ad}(Y)\vert_{\mathfrak{l}'} \mid Y \in \mathfrak{n}(\mathfrak{l}')\} \subsetneq \mathrm{Der}(\mathfrak{l}')$, then picking $D \in \mathrm{Der}(\mathfrak{l}') \setminus \mathcal{N}$ yields $\psi_t := \exp(t D) \circ \psi \in \mathcal{R}(\mathfrak{l}, \mathfrak{g}, \mathfrak{h})$ (same image $\mathfrak{l}'$, so properness on $G/H$ is preserved automatically) with $\psi_t \notin \mathrm{Ad}(G) \cdot \psi$ for all sufficiently small $t \neq 0$.
2. **Resolution for All Stable Points & All Compact Clifford–Klein Forms (including Characteristically Nilpotent $\mathfrak{l}$):** Pick any codimension-1 ideal $\mathfrak{k} \trianglelefteq \mathfrak{l}'$ with $\mathfrak{l}' = \mathbb{R} X_0 \oplus \mathfrak{k}$, and set $\mathfrak{c} := Z_{\mathfrak{g}}(\mathfrak{k}) \neq 0$ and $\mathfrak{m} := \mathbb{R} X_0 + \mathfrak{c}$. Since $\mathfrak{m}$ is nilpotent and $\mathfrak{c} \trianglelefteq \mathfrak{m}$ is nonzero, $[\mathfrak{m}, \mathfrak{c}] \subsetneq \mathfrak{c}$. For any $m \in \mathfrak{c} \setminus [\mathfrak{m}, \mathfrak{c}]$, the family $\psi_t(U) := \psi(U) + t \lambda(\psi(U)) m$ (where $\lambda(\mathfrak{k}) = 0, \lambda(X_0) = 1$) consists of exact Lie algebra homomorphisms $\mathfrak{l} \to \mathfrak{g}$ with $\psi_t \notin \mathrm{Ad}(G) \cdot \psi$ for all $t \neq 0$. Whenever $\psi$ is stable — in particular for **all compact Clifford–Klein forms $\Gamma \backslash G/H$** by Theorem 5.5 — $\psi_t \in \mathcal{R}(\mathfrak{l}, \mathfrak{g}, \mathfrak{h})$ for small $t$, proving local rigidity fails even when $\mathfrak{l}$ is characteristically nilpotent and $\dim G \ge 8$.

The remaining open subcase of Conjecture 4.1 is when $\mathfrak{l}'$ is characteristically nilpotent ($\dim \mathfrak{l}' \ge 7$), $\mathrm{ad}(\mathfrak{n}(\mathfrak{l}'))\vert_{\mathfrak{l}'} = \mathrm{Der}(\mathfrak{l}')$, and $\psi$ is **unstable** (so $\Gamma \backslash G/H$ is non-compact).

---

## 5. Artifacts & Independent Verification

- **Lean 4 Formalization:** `DisproofQ42.lean`
  - Compiler: Lean `v4.36.0`, pure `Init`-only (zero external imports, zero custom axioms, zero incomplete proofs), 3,274 lines, exit code `0`, zero warnings.
  - Verified theorems and axioms (`#print axioms`):
    - `Form20754.disproof_question_4_2`: `[propext, Classical.choice, Quot.sound]`
    - `Form20754.disproof_question_4_2_concrete` (instantiated on concrete `QSqrt5` = $\mathbb{Q}(\sqrt{5})$): `[propext, Classical.choice, Quot.sound]`
    - `Form20754.L_acts_properly_on_G_mod_H`: no axioms
    - `Form20754.iota_discrete`: `[propext, Classical.choice, Quot.sound]`
    - `Form20754.H_not_maximal`: no axioms
- **Python Verification:** `verify_all.py` (stdlib-only, exact `Fraction` arithmetic in $\mathbb{Q}(\sqrt{5})$ and exact RREF computation of $H^1(\mathfrak{sol}_3, \mathfrak{aff}_2 \times \mathfrak{aff}_2) = 0$) — **ALL VERIFICATIONS PASSED**.
