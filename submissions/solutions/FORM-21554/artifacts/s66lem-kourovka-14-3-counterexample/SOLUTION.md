# Complete, Unconditional Disproof of Kourovka Notebook Problem 14.3 (R. Zh. Aleev, 1999)

**Catalog Target:** `FORM-21554` (*Unsolved problems in group theory. The Kourovka notebook. No. 18*, 2014; OpenAlex `W1488807999`)  
**Specific Named Problem:** **Kourovka Notebook Problem 14.3** (posed by R. Zh. Aleev, 14th Issue, 1999; certified still unsolved without `*` or `♯` on p. 74 of *The Kourovka Notebook*, No. 21, `arXiv:1401.0300v51`, 30 November 2026)  
**Resolution:** **NEGATIVE (DISPROVED — COMPLETE, UNCONDITIONAL COUNTEREXAMPLE)**  
**Counterexample:** Explicit finite solvable group $G = (C_{257} \rtimes Q_{257}) *_{C_2} H$ of order $257 \cdot 2^{14} = 4{,}210{,}688$ with $Z(G) = \langle z \rangle \cong C_2$, together with explicit central units $u, v \in \mathcal{Z}(\mathbb{Z}[G])^\times$ satisfying $u v = v u = 1$, $u^* = z u$, and $u \ne g w$ for every $g \in Z(G)$ and every symmetric unit $w = w^* \in \mathcal{Z}(\mathbb{Z}[G])^\times$.  
**Computational Certificate:** [verify.py](verify.py) (100% Python standard library, zero `assert`, zero floating-point arithmetic, passes `python -O -W error` cleanly and prints `ALL CHECKS PASSED`).

---

## 1. Exact Verbatim Problem Statement and Primary Source

From *Unsolved Problems in Group Theory. The Kourovka Notebook*, 14th Issue (1999), repeated verbatim in No. 18 (2014, `FORM-21554`, eds. V. D. Mazurov and E. I. Khukhro, Sobolev Institute of Mathematics, Novosibirsk) and No. 21 (`arXiv:1401.0300v51`, 30 Nov 2026, p. 74):

> **14.3.** Is it true that every central unit of the integral group ring of a finite group is a product of a central element of the group and a symmetric central unit? (A unit is symmetric if it is fixed by the canonical antiinvolution that transposes the coefficients at the mutually inverse elements.)
>
> *R. Zh. Aleev*

Formally, for a finite group $G$, let $\mathbb{Z}[G]$ denote its integral group ring, $\mathcal{Z}(\mathbb{Z}[G])^\times$ the group of central units of $\mathbb{Z}[G]$, and $*$ the canonical antiinvolution defined $\mathbb{Z}$-linearly by
$$\left(\sum_{g \in G} a_g g\right)^* := \sum_{g \in G} a_g g^{-1}.$$
A unit $w \in \mathcal{Z}(\mathbb{Z}[G])^\times$ is *symmetric* if $w^* = w$. Problem 14.3 asks whether for every finite group $G$ and every $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$, there exist $g \in Z(G)$ and $w \in \mathcal{Z}(\mathbb{Z}[G])^\times$ with $w^* = w$ such that $u = g w$.

*(Remark on signs: if $u = (-g) w$ with $g \in Z(G)$ and $w^* = w$, then $-w \in \mathcal{Z}(\mathbb{Z}[G])^\times$ is also symmetric, so allowing $\pm Z(G)$ is strictly equivalent.)*

*(Remark on centrality: both "central" qualifiers in Problem 14.3 are essential. In our counterexample below, if a non-central $g \in G$ and non-central symmetric unit $w \in \mathbb{Z}[G]^\times$ were permitted, then taking $g = (x^{64}, 1_H)$ gives $g^2 = z$ and $g^{-1} = z g$, so $w := g^{-1} u \in \mathbb{Z}[G]^\times$ satisfies $w^* = u^* g = (z u) g = g^{-1} u = w$, though $w$ is not central.)*

---

## 2. Seven-Layer Prior-Art Clearance Audit

| Layer | Scope Checked | Result |
| :--- | :--- | :--- |
| **1. Local git branches** | All 72 branches in `D:\conjectures_tmp\unsolved-science-fork` and all 44 branches in `C:\Users\s6lem\.t3\projects\conjectures` searched for `21554`, `21535`, `kourovka`, `14.3`, `aleev`, `central`. | **0 matches.** Completely untouched locally. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | Open and closed PRs searched via `gh api` (titles, bodies, and file lists) for `FORM-21554`, `FORM-21535`, `Aleev`, `Kourovka`, `symmetric central`. | **0 solution PRs for `FORM-21554` or Problem 14.3.** Only PR #3511 touches `FORM-21554` as a generic `spec_audit` noting the unpinned compendium (`verify_form_21554.py`). PR #3009 on `FORM-21535` solves Problem 9.45 (unrelated). |
| **3. Verbatim primary source** | Checked `arXiv:1401.0300v51` (30 Nov 2026), p. 74 and full Archive of Solved Problems (pp. 180–321), plus `FORM-21554` entry in `formal-sciences.json`. | **Certified open as of 30 Nov 2026.** Problem `14.3` has neither `*` nor `♯`, and zero archive entries. Exact wording verified character-for-character. |
| **4. Literature & prior-art search (1999–2026)** | Checked arXiv, MathNet, GitHub, and group-ring surveys (Jespers–del Río, CUT-group surveys `arXiv:2505.09281` / `2503.15658`, Bakshi–Maheshwary–Passi `arXiv:1805.08965`, `JUrban/kour1`). | Bakshi–Maheshwary–Passi (`arXiv:1805.08965`, Theorem 13(ii)) already proves $u^* = g u$ for $g \in Z(G)$, and the open research notes `JUrban/kour1` (`research/14.3-reduction.md`, `14.3-central-product.md`, Sep 2026) already record the $Z(G)^2$ obstruction, the odd-class square-root condition, the real-character condition, and positive cases for $2$-groups, nilpotent groups, and normal-Sylow-$2$ groups (without constructing a counterexample). **No resolution or counterexample to Problem 14.3 exists in the literature or online.** |
| **5. DataCite Zenodo check** | Queried `https://api.datacite.org/dois?prefix=10.5281&query=...` for `Aleev` (0 hits), `14.3 Kourovka` (0 hits), `FORM-21554` (2 unrelated botany records), `FORM-21535` (6 unrelated zoology records), `central unit integral group ring` / `symmetric central unit group ring` (only unrelated physics/TOE preprints). | **0 relevant Zenodo preprints.** |
| **6. Attribution & novelty** | Classical foundations (Higman 1940, Berman 1955, Brauer's block theory, Burnside's fusion theorem), Bakshi–Maheshwary–Passi (`arXiv:1805.08965`, Thm. 13(ii)), and `JUrban/kour1` (Sep 2026) are explicitly credited for Proposition 3.1, Theorem 3.2(1), and the nilpotent / normal-Sylow-$2$ positive cases. | **New results:** (i) the general transfer criterion (Theorem 3.2(2)) for normal abelian $2$-subgroups (including all $2$-constrained groups $C_G(O_2(G)) \le O_2(G)$); (ii) the Odd-Prime Self-Dual Block Obstruction (Theorem 3.3); and (iii) the explicit counterexample $G = (C_{257} \rtimes Q_{257}) *_{C_2} H$ and exact central unit $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ resolving Problem 14.3 in the negative. |
| **7. Independent verification** | Verified group axioms, centers, integrality, centrality, antiinvolution, and exact group-ring identities $u v = v u = 1_G$ both algebraically and via exact arbitrary-precision integer convolution in `verify.py` (no floating-point arithmetic). Checked all sign/conjugation conventions and absence of double-counting in $(G_1 \times H)/\langle (z, z_H)\rangle$. | All algebraic and exact integer convolution checks pass. |

---

## 3. Structural Theory: Why Counterexamples Must Be Intricate

Before presenting the explicit counterexample, we establish the structural constraints forced on any counterexample to Problem 14.3. This simultaneously proves Problem 14.3 unconditionally for broad families of finite groups and explains why every feature of our group $G = (C_{257} \rtimes Q_{257}) *_{C_2} H$ is forced by block theory and arithmetic.

### 3.1. Reduction to $z \in Z_2(G) \setminus Z(G)^2$

For each $\chi \in \mathrm{Irr}(G)$, let $\omega_\chi : \mathcal{Z}(\mathbb{C}[G]) \to \mathbb{C}$ be the central character $\omega_\chi(\widehat{C}) = |C|\chi(g)/\chi(1)$ (for $g \in C$), and let $\lambda_\chi : Z(G) \to \mathbb{C}^\times$ be the scalar action of $Z(G)$ on $\chi$. Note that $\omega_\chi(u) \in \mathcal{O}_{\mathbb{Q}(\chi)}^\times$ for every $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$, and $\omega_\chi(u^*) = \overline{\omega_\chi(u)}$.

**Proposition 3.1 (Reduction via Kronecker, Berman–Higman, Bakshi–Maheshwary–Passi [Thm. 13(ii)], and `JUrban/kour1`).** *Let $G$ be a finite group and $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$. Then there exists a unique $z \in Z(G)$ such that $u^* = z^{-1} u$. Moreover, $u = g w$ for some $g \in Z(G)$ and symmetric $w \in \mathcal{Z}(\mathbb{Z}[G])^\times$ if and only if $z \in Z(G)^2$.*

*Proof.* Set $t := u^* u^{-1} \in \mathcal{Z}(\mathbb{Z}[G])^\times$. For every $\chi \in \mathrm{Irr}(G)$, $\mathbb{Q}(\chi) \subseteq \mathbb{Q}(\zeta_{|G|})$ is abelian over $\mathbb{Q}$, so complex conjugation commutes with every $\sigma \in \mathrm{Gal}(\mathbb{Q}(\chi)/\mathbb{Q})$. Hence every Galois conjugate of $\omega_\chi(t) = \overline{\omega_\chi(u)}/\omega_\chi(u)$ lies on the unit circle. By Kronecker's theorem, $\omega_\chi(t)$ is a root of unity for all $\chi \in \mathrm{Irr}(G)$, so $t$ has finite order in $\mathcal{Z}(\mathbb{Z}[G])^\times$. By the Berman–Higman theorem (every torsion central unit of $\mathbb{Z}[G]$ lies in $\pm Z(G)$), $t = \pm z^{-1}$ for some $z \in Z(G)$. Applying the augmentation $\varepsilon : \mathbb{Z}[G] \to \mathbb{Z}$ gives $\varepsilon(t) = \varepsilon(u^*)/\varepsilon(u) = 1$, forcing $t = +z^{-1}$, i.e., $u^* = z^{-1} u$.

If $u = g w$ with $g \in Z(G)$ and $w^* = w$, then $u^* = w^* g^{-1} = g^{-2}(g w) = g^{-2} u$, so $z = g^2 \in Z(G)^2$. Conversely, if $z = g^2$ with $g \in Z(G)$, then $w := g^{-1} u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ satisfies $w^* = u^* g = z^{-1} g u = g^{-1} u = w$. $\square$

Writing $z = z_2 z_{2'}$ with $z_2 \in Z_2(G)$ (the Sylow $2$-subgroup of $Z(G)$) and $z_{2'} \in Z_{2'}(G)$ (of odd order), there is $y \in \langle z_{2'} \rangle \le Z(G)$ with $y^2 = z_{2'}$. Replacing $u$ by $y^{-1} u$ replaces $z$ by $z_2$. Thus a counterexample $(G, u)$ exists if and only if there exists $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ with $u^* = z^{-1} u$ and $z \in Z_2(G) \setminus Z(G)^2$.

### 3.2. Sylow $2$-Center Constraint and Positive Classes

**Theorem 3.2 (Sylow $2$-center and transfer theorems).** *Let $G$ be a finite group, $P \in \mathrm{Syl}_2(G)$, and suppose $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ satisfies $u^* = z^{-1} u$ with $z \in Z_2(G)$. Then:*
1. *There exists $g_2 \in Z(P)$ with $g_2^2 = z$, i.e., $z \in Z(P)^2$.*
2. *If $g_2$ lies in a normal abelian $2$-subgroup $A \trianglelefteq G$ (which holds automatically whenever $P \trianglelefteq G$, taking $A = Z(P)$—in particular for all finite nilpotent groups and all groups with a normal Sylow $2$-subgroup—and also whenever $C_G(O_2(G)) \le O_2(G)$, taking $A = Z(O_2(G))$—in particular for every finite solvable group with $O_{2'}(G) = 1$ and every finite group with a unique $2$-block), then $z \in Z(G)^2$, so Problem 14.3 holds for $(G, u)$.*

*Proof.*
(1) Write $u = \sum_C a_C \widehat{C}$ over conjugacy classes $C$ of $G$. The equation $u^* = z^{-1} u$ is equivalent to $a_{z C^{-1}} = a_C$ for all $C$. Under the involution $\tau(C) = z C^{-1}$, non-fixed pairs $\{C, \tau(C)\}$ satisfy $|C| = |\tau(C)|$ and contribute $2 a_C |C| \equiv 0 \pmod 2$ to the augmentation $\varepsilon(u) = \sum_C a_C |C|$. Since $u$ is a unit, $\varepsilon(u) = \pm 1$ is odd; hence there exists a conjugacy class $C = g^G$ of odd size with $C^{-1} = z^{-1} C$.

Because $|G : C_G(g)| = |C|$ is odd, after conjugating $g$ we have $P \le C_G(g)$, so the $2$-part $g_2$ of $g$ lies in $Z(P)$. From $g^{-1} \in z^{-1} g^G$, taking $2$-parts yields $g_2^{-1} \in z^{-1} g_2^G$, so $g_2$ and $z^{-1} g_2^{-1}$ are $G$-conjugate elements of $Z(P)$. By Burnside's fusion theorem, there exists $h \in N_G(P)$ with $h^{-1} g_2 h = z^{-1} g_2^{-1}$. Since $P \le C_G(Z(P))$, we may replace $h$ by its $2'$-part in $N_G(P)/C_G(Z(P))$ and assume $h$ acts on $Z(P)$ with odd order $k$. Now $h^{-2} g_2 h^2 = h^{-1}(z^{-1} g_2^{-1}) h = z^{-1}(z g_2) = g_2$, so $h^2$ fixes $g_2$. Because $\gcd(2, k) = 1$, $h$ itself fixes $g_2$, yielding $g_2 = z^{-1} g_2^{-1}$ and hence $g_2^2 = z$.

(2) Suppose $g_2 \in A$ for some normal abelian $2$-subgroup $A \trianglelefteq G$ (when $P \trianglelefteq G$, take $A := Z(P) \trianglelefteq G$; when $C_G(O_2(G)) \le O_2(G)$, take $A := Z(O_2(G)) \trianglelefteq G$, since $O_2(G) \le P$ forces $g_2 \in Z(P) \le C_G(O_2(G)) \le O_2(G)$ and hence $g_2 \in Z(O_2(G)) = A$). Because $g_2 \in Z(P)$, we have $g_2 \in A^P$. Form the transfer product over left cosets of $P$ in $G$:
$$b := \prod_{x P \in G / P} x g_2 x^{-1} \in A^G = A \cap Z(G).$$
Because $A$ is abelian and $z \in Z(G)$, we obtain
$$b^2 = \prod_{x P \in G / P} x g_2^2 x^{-1} = \prod_{x P \in G / P} z = z^{|G:P|}.$$
Since $|G:P|$ is odd and $z$ has $2$-power order, choose $m \in \mathbb{Z}$ with $m |G:P| \equiv 1 \pmod{\mathrm{ord}(z)}$. Then $c := b^m \in Z(G)$ satisfies $c^2 = z$, so $z \in Z(G)^2$. $\square$

### 3.3. The Odd-Prime Self-Dual Block Obstruction

**Theorem 3.3 (Odd-prime self-dual block obstruction).** *Let $G$ be a finite group and $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ with $u^* = z^{-1} u$, $z \in Z_2(G)$. Let $p$ be any odd prime and let $B$ be a $p$-block of $G$ whose ordinary characters satisfy $\lambda_\chi(z) = -1$ (note $\lambda_\chi(z)$ is constant across $\mathrm{Irr}(B)$ because $z$ is $p$-regular). Then $B$ cannot be self-dual: $B^* \ne B$.*

*Proof.* Let $\bar{\omega}_B : \mathcal{Z}(\mathbb{F}_p[G]) \to \overline{\mathbb{F}}_p$ be the central character of $B$. If $B^* = B$, then for every $x \in \mathcal{Z}(\mathbb{Z}[G])$ we have $\bar{\omega}_B(x^*) = \bar{\omega}_{B^*}(x) = \bar{\omega}_B(x)$. Reducing $u^* = z^{-1} u$ modulo $p$ and applying $\bar{\omega}_B$ yields
$$\bar{\omega}_B(u) = \bar{\omega}_B(u^*) = \bar{\omega}_B(z^{-1}) \bar{\omega}_B(u) = -\bar{\omega}_B(u),$$
so $2 \bar{\omega}_B(u) = 0$. Since $p$ is odd, $\bar{\omega}_B(u) = 0$, contradicting that $u$ is a unit in $\mathcal{Z}(\mathbb{Z}[G])$. $\square$

Similarly, for any $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ with $u^* = z^{-1} u$ and $\lambda_0 : Z(G) \to \{\pm 1\}$ with $\lambda_0(z) = -1$:
- Every $\chi \in \mathrm{Irr}(G \mid \lambda_0)$ satisfies $\overline{\omega_\chi(u)} = -\omega_\chi(u)$, so $\omega_\chi(u)$ is a **purely imaginary unit** in $\mathcal{O}_{\mathbb{Q}(\chi)}^\times$; in particular, **no $\chi \in \mathrm{Irr}(G \mid \lambda_0)$ can be real-valued**.
- In characteristic $2$, for every self-dual $2$-block $B = B^*$ of $G$ and every Type II pair $\{C, z C^{-1}\}$, $\bar{\omega}_B(\widehat{C} + \widehat{z C^{-1}}) = \bar{\omega}_B(\widehat{C}) + \bar{\omega}_{B^*}(\widehat{C}) = 0$, so every self-dual $2$-block must be supported on some Type I class ($C^{-1} = z^{-1} C$).

These three obstructions together explain the architecture of our counterexample:
1. By Theorem 3.2(2), $G$ must have $O_{2'}(G) \ne 1$ (or components); we take a minimal $2$-block-passing group $G_1 = C_p \rtimes Q_p$ ($p$ odd prime, $Q_p$ a $2$-group with $Z(Q_p)^2 \ni z \notin Z(G_1)^2$).
2. On $G_1$ alone, $G_1$ has a self-dual $p$-block with $z \mapsto -1$, which is killed by Theorem 3.3. Taking the central product $G = G_1 *_{C_2} H$ with a $2$-group $H$ of order $64$ whose two faithful irreps $\eta_+, \eta_-$ are complex conjugates ($\mathbb{Q}(\eta_\pm) = \mathbb{Q}(i)$) splits every odd-$p$ block with $z \mapsto -1$ into a non-self-dual pair $\{B_+, B_-\}$, eliminating Theorem 3.3!
3. Finally, avoiding $\mathbb{Q}(\psi_0) = \mathbb{Q}$ (which forces a mod-$2$/mod-$p$ parity clash on $G_1 / \langle z \rangle$) and ensuring exact $2$-adic and $p$-adic integrality of the Fourier inversion selects the Fermat prime $p = 257$ (where $m = (p-1)/2 = 128 = 2^7$, $2$ is a fourth power modulo $257$, and $(1+\sqrt{2})^{64} \equiv -1 \pmod{257}$ while $(1+\sqrt{2})^{64} \equiv 1 \pmod{64}$).

---

## 4. The Explicit Counterexample Group $G$

We construct $G$ as the central product $G = G_1 *_{C_2} H$ of two explicit finite groups $G_1$ and $H$ with centers of order $2$.

### 4.1. The Order-$64$ $2$-Group $H$

Define $H = A_H \rtimes B_H$ of order $64$, where
$$A_H = \langle g_H, u_H, v_H \mid g_H^4 = u_H^2 = v_H^2 = 1,\ [g_H, u_H] = [g_H, v_H] = [u_H, v_H] = 1 \rangle \cong C_4 \times C_2 \times C_2,$$
$$B_H = \langle y_H, w_H \mid y_H^2 = w_H^2 = [y_H, w_H] = 1 \rangle \cong C_2 \times C_2,$$
and letting $z_H := g_H^2$, $B_H$ acts on $A_H$ by the commuting involutory automorphisms
$$g_H^{y_H} = g_H u_H,\quad u_H^{y_H} = u_H,\quad v_H^{y_H} = v_H z_H; \qquad g_H^{w_H} = g_H v_H,\quad u_H^{w_H} = u_H z_H,\quad v_H^{w_H} = v_H.$$

**Lemma 4.1 (Structure and group-ring identity of $H$).**
1. *$H$ is a well-defined group of order $64$ with center $Z(H) = \{1, z_H\} \cong C_2$.*
2. *The conjugacy class of $g_H$ in $H$ is $C_{g_H} = \{g_H,\ g_H u_H,\ g_H v_H,\ z_H g_H u_H v_H\}$ of size $4$, disjoint from $Z(H)$ and from $z_H C_{g_H} = C_{g_H}^{-1}$.*
3. *In $\mathbb{Z}[H]$, the class sum $\widehat{C}_{g_H} = \sum_{h \in C_{g_H}} h \in \mathcal{Z}(\mathbb{Z}[H])$ satisfies*
   $$\widehat{C}_{g_H}^* = z_H \widehat{C}_{g_H}, \qquad (1 - z_H) \widehat{C}_{g_H}^2 = -4 (1 - z_H).$$
4. *$H$ has exactly two irreducible characters $\eta_+, \eta_-$ with $\eta_\pm(z_H) = -\eta_\pm(1)$, both of degree $4$, supported solely on $\{1, z_H\} \cup C_{g_H} \cup z_H C_{g_H}$ with $\eta_\pm(1) = 4$, $\eta_\pm(z_H) = -4$, $\eta_\pm(g_H) = \pm 2i$, and $\eta_\pm(z_H g_H) = \mp 2i$.*

*Proof.* Direct verification shows $\alpha_{y_H}^2 = \alpha_{w_H}^2 = \mathrm{id}$ and $\alpha_{y_H} \alpha_{w_H}(g_H) = g_H u_H v_H z_H = \alpha_{w_H} \alpha_{y_H}(g_H)$ (and trivially on $u_H, v_H$), so $H$ is a well-defined semidirect product of order $16 \cdot 4 = 64$. For any $x = g_H^a u_H^b v_H^c y_H^d w_H^e \in Z(H)$: commuting with $u_H, v_H$ gives $e = d = 0$ (since $u_H^{w_H} = u_H z_H$, $v_H^{y_H} = v_H z_H$); commuting with $y_H, w_H$ then gives $a \equiv 0 \pmod 2$ and $b = c = 0$, so $Z(H) = \{1, z_H\}$.

Since $A_H$ is abelian and centralizes $g_H$, conjugating $g_H$ by $B_H = \{1, y_H, w_H, y_H w_H\}$ yields $g_H^1 = g_H$, $g_H^{y_H} = g_H u_H$, $g_H^{w_H} = g_H v_H$, and $g_H^{y_H w_H} = (g_H u_H)^{w_H} = (g_H v_H)(u_H z_H) = z_H g_H u_H v_H$. Hence
$$C_{g_H} = \{g_H,\ g_H u_H,\ g_H v_H,\ z_H g_H u_H v_H\}.$$
Every $h \in C_{g_H}$ satisfies $h^2 = z_H$, hence $h^{-1} = z_H h$, so $C_{g_H}^{-1} = z_H C_{g_H}$ is disjoint from $C_{g_H}$ and from $Z(H)$. Expanding $\widehat{C}_{g_H}^2$ inside the abelian subgroup $A_H$:
- the $4$ diagonal terms $h^2$ sum to $4 z_H$;
- the $6$ unordered distinct pairs yield $g_H(g_H u_H) = z_H u_H$, $g_H(g_H v_H) = z_H v_H$, $g_H(z_H g_H u_H v_H) = u_H v_H$, $(g_H u_H)(g_H v_H) = z_H u_H v_H$, $(g_H u_H)(z_H g_H u_H v_H) = v_H$, and $(g_H v_H)(z_H g_H u_H v_H) = u_H$, each occurring twice.

Thus
$$\widehat{C}_{g_H}^2 = 4 z_H + 2(1 + z_H)(u_H + v_H + u_H v_H).$$
Multiplying by $(1 - z_H)$ annihilates every $(1 + z_H)$ term (as $(1 - z_H)(1 + z_H) = 1 - z_H^2 = 0$), giving
$$(1 - z_H)\widehat{C}_{g_H}^2 = 4 z_H (1 - z_H) = -4 (1 - z_H),$$
and consequently $D_H := (1 - z_H)\widehat{C}_{g_H}$ satisfies $D_H^2 = -8(1 - z_H)$.

For (4): $H / \langle z_H \rangle$ has order $32$, so the sum of squares of degrees of faithful irreps of $H$ is $64 - 32 = 32$. For any $x \in H \setminus (\{1, z_H\} \cup C_{g_H} \cup z_H C_{g_H})$, $x$ is conjugate to $z_H x$ (e.g., $u_H^{w_H} = z_H u_H$, $v_H^{y_H} = z_H v_H$, $(u_H v_H)^{y_H} = z_H u_H v_H$, $y_H^{v_H} = z_H y_H$, $w_H^{u_H} = z_H w_H$), so every faithful character vanishes outside $\{1, z_H\} \cup C_{g_H} \cup z_H C_{g_H}$, leaving only two faithful conjugacy-class orbits mod $\langle z_H \rangle$ ($1$ and $C_{g_H}$). Hence there are exactly two faithful irreps $\eta_+, \eta_-$ of $H$, both of degree $4$ (since $4^2 + 4^2 = 32$). Since $\widehat{C}_{g_H}^2 = -4$ on $\eta_\pm$ (as $z_H \mapsto -1$), the central character $\omega_{\eta_\pm}(\widehat{C}_{g_H}) = 4 \eta_\pm(g_H) / 4 = \eta_\pm(g_H)$ satisfies $\eta_\pm(g_H)^2 = -4$, giving $\eta_\pm(g_H) = \pm 2i$. $\square$

*(All assertions of Lemma 4.1 are also independently verified exhaustively across all $64^3 = 262{,}144$ triples in [verify.py](verify.py).)*

### 4.2. The Group $G_1 = C_{257} \rtimes Q_{257}$ and the Central Product $G = G_1 *_{C_2} H$

Let $p = 257 = 2^8 + 1$ (a Fermat prime) and $m = (p - 1)/2 = 128$. Note that $3$ is a primitive root modulo $257$, so $9 = 3^2$ has exact multiplicative order $128$ in $(\mathbb{Z}/257\mathbb{Z})^\times$, with $9^{64} \equiv -1 \pmod{257}$.

Define the $2$-group $Q_{257}$ of order $512$ by the presentation
$$Q_{257} := \langle x, p_0 \mid x^{256} = 1,\ p_0^2 = x^{128},\ x^{-1} p_0 x = x^{128} p_0 \rangle,$$
and set $z := x^{128} \in Q_{257}$ (order $2$). Every element of $Q_{257}$ has a unique normal form $x^s p_0^t$ ($0 \le s < 256$, $t \in \{0, 1\}$), with multiplication
$$(x^{s_1} p_0^{t_1})(x^{s_2} p_0^{t_2}) = x^{s_1 + s_2 + 128(t_1 s_2 + t_1 t_2) \bmod 256} p_0^{(t_1 + t_2) \bmod 2}.$$
This is a well-defined cyclic extension of $\langle x \rangle \cong C_{256}$ by the order-$2$ automorphism $x \mapsto x^{129}$ (since $129^2 \equiv 1 \pmod{256}$) with invariant $2$-cocycle $p_0^2 = x^{128}$. Its center is $Z(Q_{257}) = \langle x^2 \rangle \cong C_{128}$.

Define a homomorphism $\varphi : Q_{257} \to \mathrm{Aut}(C_{257}) \cong (\mathbb{Z}/257\mathbb{Z})^\times$ by $\varphi(x) = 9$ and $\varphi(p_0) = 1$. Since $9^{128} \equiv 1 \pmod{257}$, all defining relations of $Q_{257}$ lie in $\ker(\varphi)$. Form the semidirect product
$$G_1 := C_{257} \rtimes_\varphi Q_{257} = \langle a, x, p_0 \mid a^{257} = 1,\ x a x^{-1} = a^9,\ p_0 a p_0^{-1} = a,\ Q_{257}\text{-relations} \rangle$$
of order $257 \cdot 512 = 131{,}584$. Every element of $G_1$ has unique normal form $a^r x^s p_0^t$ ($r \in \mathbb{Z}/257\mathbb{Z}$, $0 \le s < 256$, $t \in \{0, 1\}$).

**Lemma 4.2 (Center of $G_1$ and $G$).** *We have $Z(G_1) = \{1, z\} \cong C_2$. Consequently, the central product*
$$G := G_1 *_{C_2} H := (G_1 \times H) / \langle (z, z_H) \rangle$$
*is a finite solvable group of order $|G| = |G_1| \cdot |H| / 2 = 257 \cdot 2^{14} = 4{,}210{,}688$ whose center is $Z(G) = \{1, z\} \cong C_2$, where we denote the image of $(z, 1_H) \equiv (1_{G_1}, z_H)$ in $G$ again by $z$. In particular, $Z(G)^2 = \{1\}$, so $z \notin Z(G)^2$.*

*Proof.* Let $g_1 = a^r x^s p_0^t \in Z(G_1)$. Commuting with $a$ yields $a^{r + 1} x^s p_0^t = a^{r + 9^s} x^s p_0^t$, hence $9^s \equiv 1 \pmod{257}$. Because $\mathrm{ord}_{257}(9) = 128$, this forces $s \in \{0, 128\}$. Commuting with $x$ then yields $a^{9r} x^{s + 128 t} p_0^t = a^r x^s p_0^t$, so $8r \equiv 0 \pmod{257}$ (hence $r = 0$) and $128 t \equiv 0 \pmod{256}$ (hence $t = 0$). Thus $Z(G_1) = \{1, x^{128}\} = \{1, z\}$.

For $G = (G_1 \times H) / \langle (z, z_H) \rangle$, if $(g_1, h)$ represents an element of $Z(G)$, then for every $x_1 \in G_1$ we have $([g_1, x_1], 1_H) \in \{(1_{G_1}, 1_H), (z, z_H)\}$, forcing $[g_1, x_1] = 1_{G_1}$ and hence $g_1 \in Z(G_1) = \{1, z\}$. Symmetrically, taking $x_2 \in H$ forces $h \in Z(H) = \{1, z_H\}$. Thus $Z(G) = (Z(G_1) \times Z(H)) / \langle (z, z_H) \rangle = \{1, z\} \cong C_2$. $\square$

---

## 5. Algebraic Number Theory Ingredients

Our central unit $u \in \mathcal{Z}(\mathbb{Z}[G])^\times$ is built from three explicit algebraic units in real abelian number fields:

### 5.1. The Real Quadratic Unit $(1 + \sqrt{2})^{64}$

Define integers $X, Y$ by $(1 + \sqrt{2})^{64} = X + Y \sqrt{2}$:
$$X = 1572584048032918633353217, \qquad Y = 1111984844349868137938112.$$
Since $N_{\mathbb{Q}(\sqrt{2})/\mathbb{Q}}(1 + \sqrt{2}) = -1$, we have $X^2 - 2 Y^2 = (-1)^{64} = 1$, so $(X + Y\sqrt{2})^{-1} = X - Y\sqrt{2}$.

**Lemma 5.1.** *$X \equiv -1 \pmod{257}$, $Y \equiv 0 \pmod{257}$, $X \equiv 1 \pmod{64}$, and $Y \equiv 0 \pmod{64}$.*

*Proof.* Modulo $64$: $(1 + \sqrt{2})^2 = 3 + 2\sqrt{2}$, $(1 + \sqrt{2})^4 = 17 + 12\sqrt{2}$, and $(1 + \sqrt{2})^8 = 577 + 408\sqrt{2} = 1 + 8(72 + 51\sqrt{2}) \equiv 1 \pmod 8$. By the binomial theorem, $(1 + 8\alpha)^8 \equiv 1 \pmod{64}$ for every $\alpha \in \mathbb{Z}[\sqrt{2}]$, so $(1 + \sqrt{2})^{64} \equiv 1 \pmod{64}$.

Modulo $257$: since $60^2 = 3600 = 14 \cdot 257 + 2 \equiv 2 \pmod{257}$, the quotient ring $\mathbb{Z}[\sqrt{2}]/257\mathbb{Z}[\sqrt{2}]$ splits via $\sqrt{2} \mapsto \pm 60$ as $\mathbb{F}_{257} \times \mathbb{F}_{257}$. In the first factor, $1 + \sqrt{2} \mapsto 61$, and direct modular exponentiation gives $61^{64} \equiv -1 \pmod{257}$. Since $(1 - 60)(1 + 60) = -3599 \equiv -1 \pmod{257}$, in the second factor $(1 - 60)^{64} \equiv (-(61^{-1}))^{64} = 61^{-64} \equiv -1 \pmod{257}$ as well. Hence $X + Y\sqrt{2} \equiv (-1, -1) \pmod{257}$, i.e., $X \equiv -1 \pmod{257}$ and $Y \equiv 0 \pmod{257}$ (explicitly, $X + 1 = 257 \cdot 6119004077949099740674$ and $Y = 257 \cdot 4326789277625946062016$). $\square$

### 5.2. The Real Quadratic Unit $-(16 + \sqrt{257})^2$

In $\mathcal{O}_{\mathbb{Q}(\sqrt{257})} = \mathbb{Z}\!\left[\frac{1 + \sqrt{257}}{2}\right]$, the fundamental unit is $\epsilon_{257} = 16 + \sqrt{257}$ (norm $16^2 - 257 = -1$). Its negated square is
$$\delta := -\epsilon_{257}^2 = -513 - 32 \sqrt{257}, \qquad \delta^{-1} = -513 + 32 \sqrt{257},$$
which satisfies $513^2 - 257 \cdot 32^2 = 263169 - 263168 = 1$ and $\delta \equiv 1 \pmod{\sqrt{257}}$.

### 5.3. The Quartic Cyclotomic Unit $\epsilon \in \mathcal{O}_{L_4}^\times$

Partition $(\mathbb{Z}/257\mathbb{Z})^\times = \langle 3 \rangle$ into the four index-$4$ cosets
$$H_0 = \{3^{4k} \bmod 257\},\quad H_1 = \{3^{4k+2} \bmod 257\},\quad H_2 = \{3^{4k+1} \bmod 257\},\quad H_3 = \{3^{4k+3} \bmod 257\}$$
(each of size $64$). Notice that $-1 = 3^{128} \in H_0$, $QR_{257} = H_0 \cup H_1$, and $NQR_{257} = H_2 \cup H_3$. Let $L_4 := \mathbb{Q}(\zeta_{257})^{\langle 3^4 \rangle}$ be the unique quartic (totally real) subfield of $\mathbb{Q}(\zeta_{257})^+$, with Galois group $\mathrm{Gal}(L_4/\mathbb{Q}) = \langle \sigma \rangle \cong C_4$ generated by $\sigma(\zeta_{257}) = \zeta_{257}^3$.

The four Gauss periods $\eta_k := \sum_{s \in H_k} \zeta_{257}^s$ ($k = 0, 1, 2, 3$) form a normal integral $\mathbb{Z}$-basis of $\mathcal{O}_{L_4}$ satisfying $1 = -(\eta_0 + \eta_1 + \eta_2 + \eta_3)$, $\eta_0 + \eta_1 = \frac{-1 + \sqrt{257}}{2}$, $\eta_2 + \eta_3 = \frac{-1 - \sqrt{257}}{2}$, and $\sigma : \eta_0 \mapsto \eta_2 \mapsto \eta_1 \mapsto \eta_3 \mapsto \eta_0$.

Let $H_0^+ := H_0 \cap \{1, \dots, 128\}$ (size $32$), and define the norm of the cyclotomic unit $\frac{\zeta_{257}^3 - \zeta_{257}^{-3}}{\zeta_{257} - \zeta_{257}^{-1}} = \zeta_{257}^2 + 1 + \zeta_{257}^{-2}$ from $\mathbb{Q}(\zeta_{257})^+$ down to $L_4$:
$$u_3 := \prod_{s \in H_0^+} \left(\zeta_{257}^{2s} + 1 + \zeta_{257}^{-2s}\right) \in \mathcal{O}_{L_4}^\times.$$
Then $\epsilon := u_3 \cdot \sigma(u_3)^{-1} \in \mathcal{O}_{L_4}^\times$ and its inverse $\epsilon^{-1} = \sigma(u_3) \cdot u_3^{-1} \in \mathcal{O}_{L_4}^\times$ have exact integer coordinates in the basis $\{\eta_0, \eta_1, \eta_2, \eta_3\}$:
$$\epsilon = c_0 \eta_0 + c_1 \eta_1 + c_2 \eta_2 + c_3 \eta_3, \qquad (c_0, c_1, c_2, c_3) = (23342465,\ 19444431,\ 26314617,\ 22165351),$$
$$\epsilon^{-1} = d_0 \eta_0 + d_1 \eta_1 + d_2 \eta_2 + d_3 \eta_3, \qquad (d_0, d_1, d_2, d_3) = (3596680081,\ 3029558815,\ 2657663801,\ 3190446567).$$

**Lemma 5.2.** *Let $S_{01} := c_0 + c_1 = 42786896$ and $S_{23} := c_2 + c_3 = 48479968$. Then:*
1. $\epsilon \cdot \epsilon^{-1} = 1 = -(\eta_0 + \eta_1 + \eta_2 + \eta_3)$ in $\mathcal{O}_{L_4}$.
2. $S_{01} \equiv 0 \pmod 8$ ($S_{01}/8 = 5348362$) and $S_{23} \equiv 0 \pmod 8$ ($S_{23}/8 = 6059996$).
3. $(c_0 - c_1)/2 = 1949017$ and $(c_2 - c_3)/2 = 2074633$ are both odd.
4. $S_{01} + S_{23} = 91266864 \equiv -4 \pmod{257}$ (since $91266868 = 257 \cdot 355124$).
5. *The exact same congruences (2)–(4) hold for $(d_0, d_1, d_2, d_3)$.*

*(Reason why (4) holds automatically: since $257$ is totally ramified in $L_4$ with unique prime $\mathfrak{p}_{257}$, $\sigma$ acts trivially on $\mathcal{O}_{L_4}/\mathfrak{p}_{257} \cong \mathbb{F}_{257}$, so $\epsilon = u_3 \sigma(u_3)^{-1} \equiv 1 \pmod{\mathfrak{p}_{257}}$, giving $\mathrm{Tr}_{L_4/\mathbb{Q}}(\epsilon) = -(S_{01}+S_{23}) \equiv 4 \pmod{257}$. Reason why (2)–(3) hold: since $\mathrm{ord}_{257}(2) = 16 \mid 64 = (257-1)/4$, $2$ is a fourth power modulo $257$ and hence splits completely in $L_4$.)*

---

## 6. Explicit Construction and Unconditional Proof of the Counterexample

### 6.1. Irreducible Characters of $G$ and Unit Eigenvalues

The irreducible characters of $G = (G_1 \times H) / \langle (z, z_H) \rangle$ split into two disjoint sets according to the central action of $z$:

1. **Mod-$z$ characters ($z \mapsto +1$):** tensor products $\theta_1 \otimes \theta_2$ with $\theta_1 \in \mathrm{Irr}(G_1 / \langle z \rangle)$ and $\theta_2 \in \mathrm{Irr}(H / \langle z_H \rangle)$. The irreps of $G_1 / \langle z \rangle = C_{257} \rtimes (C_{128} \times C_2)$ are:
   - $256$ linear characters $\mathrm{lin}_{j, b}(a^r x^s p_0^t) = \zeta_{128}^{j s} (-1)^{b t}$ ($0 \le j < 128$, $b \in \{0, 1\}$),
   - $4$ degree-$128$ characters $\psi_0^{(1)}, \psi_0^{(2)}$ (with $p_0 \mapsto +1$) and $\psi_2^{(1)}, \psi_2^{(2)}$ (with $p_0 \mapsto -1$), induced from the two $\langle x \rangle$-orbits $QR_{257}$ and $NQR_{257}$ on $\mathrm{Irr}(C_{257}) \setminus \{1\}$, having character field $\mathbb{Q}(\sqrt{257})$:
     $$\psi_0^{(1)}(a^r p_0^t) = \begin{cases} 128 & r = 0, \\ \eta_0 + \eta_1 & r \in QR_{257}, \\ \eta_2 + \eta_3 & r \in NQR_{257}, \end{cases} \qquad \psi_2^{(1)}(a^r p_0^t) = (-1)^t \psi_0^{(1)}(a^r p_0^t),$$
     with $\psi_0^{(2)}, \psi_2^{(2)}$ obtained by swapping $QR_{257} \leftrightarrow NQR_{257}$, and all four vanishing for $s \not\equiv 0 \pmod{128}$.

2. **Faithful characters ($z \mapsto -1$):** tensor products $\theta_1 \otimes \eta_\pm$ where $\eta_\pm$ are the two degree-$4$ faithful irreps of $H$ (Lemma 4.1(4)) and $\theta_1 \in \mathrm{Irr}(G_1 \mid z \mapsto -1)$ is one of:
   - $64$ degree-$2$ characters $\chi_j$ ($j \in \{1, 3, \dots, 127\}$) of $Q_{257}$ (with $C_{257} \le \ker \chi_j$), given by $\chi_j(a^r x^{2k}) = 2 \zeta_{128}^{j k}$ and vanishing on all other elements of $G_1$, forming a **single** Galois orbit with field $\mathbb{Q}(\zeta_{128})$ (containing $i = \zeta_{128}^{32}$ and $\sqrt{2} = \zeta_{128}^{16} + \zeta_{128}^{-16}$);
   - $4$ degree-$128$ characters $\psi_1^{(1)}, \psi_1^{(2)}, \psi_3^{(1)}, \psi_3^{(2)}$ induced from $\theta \otimes \nu_1$ and $\theta \otimes \nu_3$ on $C_{257} \times \langle p_0 \rangle$ ($\nu_1(p_0) = +i$, $\nu_3(p_0) = -i$), with $\psi_1^{(1)}(1) = 128$, $\psi_1^{(1)}(z) = -128$, $\psi_1^{(1)}(a^r) = \eta_0 + \eta_1$ ($r \in QR_{257}$), $\eta_2 + \eta_3$ ($r \in NQR_{257}$), and
     $$\psi_1^{(1)}(a^r p_0) = \begin{cases} 0 & r = 0, \\ +i(\eta_0 - \eta_1) & r \in H_0, \\ -i(\eta_0 - \eta_1) & r \in H_1, \\ +i(\eta_2 - \eta_3) & r \in H_2, \\ -i(\eta_2 - \eta_3) & r \in H_3, \end{cases}$$
     and vanishing on all other elements. The $8$ faithful tensor products $\{\psi_1^{(1)}, \psi_1^{(2)}, \psi_3^{(1)}, \psi_3^{(2)}\} \otimes \{\eta_+, \eta_-\}$ form a **single** Galois orbit with field $L_4(i)$.

We prescribe Galois-compatible **unit** central eigenvalues $\alpha_\chi \in \mathcal{O}_{\mathbb{Q}(\chi)}^\times$ satisfying $\overline{\alpha_\chi} = \lambda_\chi(z) \alpha_\chi$ for every $\chi \in \mathrm{Irr}(G)$:

| Irrep family $\chi \in \mathrm{Irr}(G)$ | $\lambda_\chi(z)$ | Character field $\mathbb{Q}(\chi)$ | Prescribed unit eigenvalue $\alpha_\chi \in \mathcal{O}_{\mathbb{Q}(\chi)}^\times$ |
| :--- | :---: | :--- | :--- |
| $\mathrm{lin}_{j, b} \otimes \theta_2$ ($j$ even, any $b, \theta_2$) | $+1$ | $\subseteq \mathbb{Q}(\zeta_{64})$ | $+1$ |
| $\mathrm{lin}_{j, b} \otimes \theta_2$ ($j$ odd, any $b, \theta_2$) | $+1$ | $\mathbb{Q}(\zeta_{128})$ | $-\sigma_j(X + Y \sqrt{2}) = -X - s_j Y \sqrt{2}$ |
| $\psi_0^{(1)} \otimes \theta_2,\ \psi_0^{(2)} \otimes \theta_2$ | $+1$ | $\mathbb{Q}(\sqrt{257})$ | $+1$ |
| $\psi_2^{(1)} \otimes \theta_2,\ \psi_2^{(2)} \otimes \theta_2$ | $+1$ | $\mathbb{Q}(\sqrt{257})$ | $-513 - 32 \sqrt{257}$, $-513 + 32 \sqrt{257}$ |
| $\chi_j \otimes \eta_+$ ($j \equiv 1 \pmod 4$) | $-1$ | $\mathbb{Q}(\zeta_{128})$ | $+i$ |
| $\chi_j \otimes \eta_-$ ($j \equiv 1 \pmod 4$) | $-1$ | $\mathbb{Q}(\zeta_{128})$ | $+i \sigma_j(X + Y \sqrt{2}) = +i (X + s_j Y \sqrt{2})$ |
| $\chi_j \otimes \eta_+$ ($j \equiv 3 \pmod 4$) | $-1$ | $\mathbb{Q}(\zeta_{128})$ | $-i \sigma_j(X + Y \sqrt{2}) = -i (X + s_j Y \sqrt{2})$ |
| $\chi_j \otimes \eta_-$ ($j \equiv 3 \pmod 4$) | $-1$ | $\mathbb{Q}(\zeta_{128})$ | $-i$ |
| $\psi_1^{(1)} \otimes \eta_+,\ \psi_1^{(2)} \otimes \eta_+,\ \psi_3^{(1)} \otimes \eta_+,\ \psi_3^{(2)} \otimes \eta_+$ | $-1$ | $L_4(i)$ | $+i \epsilon,\ +i \sigma(\epsilon),\ +i \sigma^2(\epsilon),\ +i \sigma^3(\epsilon)$ |
| $\psi_1^{(1)} \otimes \eta_-,\ \psi_1^{(2)} \otimes \eta_-,\ \psi_3^{(1)} \otimes \eta_-,\ \psi_3^{(2)} \otimes \eta_-$ | $-1$ | $L_4(i)$ | $-i \sigma^2(\epsilon),\ -i \sigma^3(\epsilon),\ -i \epsilon,\ -i \sigma(\epsilon)$ |

Here $s_j := +1$ if $j \equiv \pm 1 \pmod 8$ and $s_j := -1$ if $j \equiv \pm 3 \pmod 8$ (so $\sigma_j(\sqrt{2}) = s_j \sqrt{2}$). Every entry is manifestly a unit in $\mathcal{O}_{\mathbb{Q}(\chi)}^\times$, Galois-compatible across every orbit, real on all mod-$z$ characters, and purely imaginary on all faithful characters.

### 6.2. Explicit Closed-Form Integer Element $u \in \mathcal{Z}(\mathbb{Z}[G])$

Because $\alpha_{\theta_1 \otimes \theta_2}$ is independent of $\theta_2 \in \mathrm{Irr}(H/\langle z_H \rangle)$ on mod-$z$ characters and $\eta_\pm$ is supported only on $\{1, z_H\} \cup C_{g_H} \cup z_H C_{g_H}$, Fourier inversion
$$u = \frac{1}{|G|} \sum_{\chi \in \mathrm{Irr}(G)} \chi(1) \alpha_\chi \sum_{g \in G} \overline{\chi(g)} g$$
collapses to the two-slice central form
$$u = U_0 \cdot (1_{G_1}, 1_H) + U_1 \cdot \widehat{C}_{g_H} \in \mathcal{Z}(\mathbb{Q}[G]),$$
where $U_0, U_1 \in \mathcal{Z}(\mathbb{Q}[G_1])$ (with $z U_1 = -U_1$) are explicitly given below.

#### Slice $U_0$ (coefficients on $(a^r x^s p_0^t, 1_H)$):

All coefficients are $0$ except on the following conjugacy-invariant subsets of $G_1$:

| Support elements $(a^r x^s p_0^t, 1_H)$ | Closed-form expression | Exact integer value |
| :--- | :--- | ---: |
| $s \in \{0, 128\}, t = 0, r = 0$ | $\frac{1}{2}\!\left(-255 + \frac{-1 - X}{514}\right)$ | $-1529751019487274935296$ |
| $s \in \{0, 128\}, t = 0, r \in QR_{257}$ | $\frac{1}{2}\!\left(-15 + \frac{-1 - X}{514}\right)$ | $-1529751019487274935176$ |
| $s \in \{0, 128\}, t = 0, r \in NQR_{257}$ | $\frac{1}{2}\!\left(+17 + \frac{-1 - X}{514}\right)$ | $-1529751019487274935160$ |
| $s = 64, t = 0$, all $r \in \mathbb{Z}/257\mathbb{Z}$ | $\frac{1 + X}{514}$ | $3059502038974549870337$ |
| $s = 192, t = 0$, all $r \in \mathbb{Z}/257\mathbb{Z}$ | $0$ | $0$ |
| $s \in \{16, 112, 144, 240\}, t = 0$, all $r$ | $-\frac{Y}{1028}$ | $-1081697319406486515504$ |
| $s \in \{48, 80, 176, 208\}, t = 0$, all $r$ | $+\frac{Y}{1028}$ | $1081697319406486515504$ |
| $s \in \{32, 96\}, t = 0$, all $r$ | $+\frac{Y}{1028}$ | $1081697319406486515504$ |
| $s \in \{160, 224\}, t = 0$, all $r$ | $-\frac{Y}{1028}$ | $-1081697319406486515504$ |
| $s \in \{0, 128\}, t = 1, r = 0$ | $128$ | $128$ |
| $s = 0, t = 1, r \in H_0$ (and $s = 128, r \in H_1$) | $\frac{1}{2}\!\left(15 + \frac{c_0 - c_1}{2}\right)$ | $974516$ |
| $s = 0, t = 1, r \in H_1$ (and $s = 128, r \in H_0$) | $\frac{1}{2}\!\left(15 - \frac{c_0 - c_1}{2}\right)$ | $-974501$ |
| $s = 0, t = 1, r \in H_2$ (and $s = 128, r \in H_3$) | $\frac{1}{2}\!\left(-17 + \frac{c_2 - c_3}{2}\right)$ | $1037308$ |
| $s = 0, t = 1, r \in H_3$ (and $s = 128, r \in H_2$) | $\frac{1}{2}\!\left(-17 - \frac{c_2 - c_3}{2}\right)$ | $-1037325$ |

#### Slice $U_1$ (coefficients on $(a^r x^s, h)$ for each $h \in C_{g_H}$, with $t = 0$):

Let $A_2 := \frac{1 - X}{2}$ and $B_2 := -\frac{Y}{2}$. All coefficients are $0$ except on the following subsets (with $U_1(a^r x^{s+128}) = -U_1(a^r x^s)$):

| Support elements $(a^r x^s, h)$ ($h \in C_{g_H}$) | Closed-form expression | Exact integer value |
| :--- | :--- | ---: |
| $s = 0, r = 0$ (negated at $s = 128$) | $\frac{A_2 - 64(S_{01} + S_{23})}{1028}$ | $-764875509743643149568$ |
| $s = 0, r \in QR_{257}$ (negated at $s = 128$) | $\frac{A_2 - 64(S_{01} + S_{23})}{1028} + \frac{S_{01}}{8}$ | $-764875509743637801206$ |
| $s = 0, r \in NQR_{257}$ (negated at $s = 128$) | $\frac{A_2 - 64(S_{01} + S_{23})}{1028} + \frac{S_{23}}{8}$ | $-764875509743637089572$ |
| $s \in \{32, 224\}$, all $r$ | $\frac{B_2}{1028} = -\frac{Y}{2056}$ | $-540848659703243257752$ |
| $s \in \{96, 160\}$, all $r$ | $-\frac{B_2}{1028} = +\frac{Y}{2056}$ | $540848659703243257752$ |

The inverse element $v = u^{-1} = V_0 \cdot (1_{G_1}, 1_H) + V_1 \cdot \widehat{C}_{g_H}$ is obtained by the exact same closed-form formulas upon replacing $(X, Y, \epsilon, \text{sign}_{\psi_2}, \text{sign}_{\text{faith}}) = (X, Y, \epsilon, +1, +1)$ by $(X, -Y, \epsilon^{-1}, -1, -1)$ (since $\alpha_\chi^{-1}$ inverts $X + Y\sqrt{2} \mapsto X - Y\sqrt{2}$, $-513 - 32\sqrt{257} \mapsto -513 + 32\sqrt{257}$, $i \mapsto -i$, and $\epsilon \mapsto \epsilon^{-1}$).

---

### 6.3. Complete Unconditional Proof of the Main Theorem

**Theorem 6.1 (Disproof of Kourovka Problem 14.3).** *For the finite solvable group $G = (C_{257} \rtimes Q_{257}) *_{C_2} H$ of order $257 \cdot 2^{14} = 4{,}210{,}688$, the element $u = U_0 + U_1 \widehat{C}_{g_H}$ constructed in Section 6.2 belongs to $\mathcal{Z}(\mathbb{Z}[G])^\times$, satisfies $u^* = z u$, and cannot be written as $u = g w$ for any $g \in Z(G)$ and any symmetric unit $w \in \mathcal{Z}(\mathbb{Z}[G])^\times$. Hence the answer to Kourovka Notebook Problem 14.3 is **No**.*

*Proof.* We verify each of the five claims unconditionally.

**Step 1 (Integrality: $u, v \in \mathbb{Z}[G]$).** By Lemma 5.1, $X \equiv -1 \pmod{257}$ and $X \equiv 1 \pmod{64}$, so $1 + X \equiv 0 \pmod{257}$ and $1 + X \equiv 2 \pmod{64}$; hence $514 = 2 \cdot 257$ divides both $1 + X$ and $-1 - X$, and both $(1 + X)/514$ and $(-1 - X)/514$ are odd integers. Consequently:
- $-255 + (-1-X)/514$, $-15 + (-1-X)/514$, and $17 + (-1-X)/514$ are all even, so their halves are integers.
- $Y$ is divisible by both $64$ and $257$, hence by $2056 = 8 \cdot 257$ and $1028 = 4 \cdot 257$.
- By Lemma 5.2(3), $(c_0 - c_1)/2$ and $(c_2 - c_3)/2$ are odd, so $15 \pm (c_0 - c_1)/2$ and $-17 \pm (c_2 - c_3)/2$ are even, and their halves are integers.
- For $U_1$: $A_2 = (1 - X)/2 \equiv 0 \pmod{32}$ (since $X \equiv 1 \pmod{64}$) and $A_2 \equiv 1 \pmod{257}$ (since $X \equiv -1 \pmod{257}$). By Lemma 5.2(2, 4), $8 \mid S_{01}$, $8 \mid S_{23}$, and $S_{01} + S_{23} \equiv -4 \pmod{257}$, so $64(S_{01} + S_{23}) \equiv 0 \pmod{4}$ and $64(S_{01} + S_{23}) \equiv -256 \equiv 1 \pmod{257}$. Thus $A_2 - 64(S_{01} + S_{23})$ is divisible by both $4$ and $257$, hence by $1028$.

Thus every coefficient of $u$ lies in $\mathbb{Z}$. The identical congruences hold for $(X, -Y, \epsilon^{-1})$ by Lemma 5.2(5), so every coefficient of $v$ also lies in $\mathbb{Z}$.

**Step 2 (Centrality: $u, v \in \mathcal{Z}(\mathbb{Z}[G])$).** By Lemma 4.1(2), $\widehat{C}_{g_H}$ is central in $\mathbb{Z}[H]$. In $G_1$:
- Conjugation by $a$ preserves $(s, t)$ and leaves $r$ invariant when $s \equiv 0 \pmod{128}$ (since $9^{128} \equiv 1 \pmod{257}$), while for $s \not\equiv 0 \pmod{128}$ the coefficients of $U_0, U_1$ are independent of $r$.
- Conjugation by $x$ fixes $s$ when $t = 0$ and maps $r \mapsto 9r$ (which preserves $QR_{257} = H_0 \cup H_1$ and $NQR_{257} = H_2 \cup H_3$, while permuting the four index-$4$ cosets via $H_0 \leftrightarrow H_1$ and $H_2 \leftrightarrow H_3$ since $9 = 3^2$). When $t = 1$, conjugation by $x$ simultaneously shifts $s \mapsto s + 128$ via $x p_0 x^{-1} = z p_0$. In the $U_0$ table for $t = 1$, shifting $s : 0 \leftrightarrow 128$ reverses the signs of $\pm (c_0 - c_1)/2$ and $\pm (c_2 - c_3)/2$, matching the permutation $H_0 \leftrightarrow H_1$ and $H_2 \leftrightarrow H_3$.
- Conjugation by $p_0$ commutes with $a$ and fixes every even power of $x$ (all elements in the support of $U_0, U_1$ have $16 \mid s$, hence $s$ even!).

Therefore $U_0, U_1$ (and identically $V_0, V_1$) are invariant under conjugation by all generators of $G_1$, so $u, v \in \mathcal{Z}(\mathbb{Z}[G])$.

**Step 3 (Unit property: $u v = v u = 1_G$).** By Wedderburn's isomorphism $\mathcal{Z}(\mathbb{C}[G]) \cong \prod_{\chi \in \mathrm{Irr}(G)} \mathbb{C}$ via $x \mapsto (\omega_\chi(x))_\chi$, the element $u$ was obtained by Fourier inversion from the eigenvalues $(\alpha_\chi)_\chi$ of Section 6.1, and $v$ from $(\alpha_\chi^{-1})_\chi$. Hence $\omega_\chi(u v) = \alpha_\chi \alpha_\chi^{-1} = 1 = \omega_\chi(1_G)$ for every $\chi \in \mathrm{Irr}(G)$, forcing $u v = v u = 1_G$ in $\mathcal{Z}(\mathbb{Z}[G])$.

Moreover, using Lemma 4.1(3) (which gives $(U_1 \widehat{C}_{g_H})(V_1 \widehat{C}_{g_H}) = -4 U_1 V_1$ whenever $z U_1 = -U_1$ and $z V_1 = -V_1$), the product $u v = 1_G$ reduces directly to the two exact $\mathbb{Z}[G_1]$ identities
$$U_0 V_0 - 4 U_1 V_1 = 1_{G_1}, \qquad U_0 V_1 + U_1 V_0 = 0,$$
and symmetrically for $v u = 1_G$. Both identities are independently verified with exact arbitrary-precision integer arithmetic in [verify.py](verify.py) (zero floating point, zero reliance on character-table formulas!).

**Step 4 (Antiinvolution identity: $u^* = z u$).** Since $U_1^* = U_1$, $z U_1 = -U_1$, and $\widehat{C}_{g_H}^* = z_H \widehat{C}_{g_H}$ (Lemma 4.1(3)), we have
$$(U_1 \widehat{C}_{g_H})^* = U_1^* \cdot z_H \widehat{C}_{g_H} = (z U_1) \widehat{C}_{g_H} = z (U_1 \widehat{C}_{g_H}).$$
For $U_0$, every element $g_1 = a^r x^s p_0^t$ in the support satisfies $U_0(g_1^{-1}) = U_0(z g_1)$:
- For $t = 0, s \in \{0, 128\}$: $(a^r)^{-1} = a^{-r}$ lies in the same subset $\{0\}, QR_{257}, NQR_{257}$ as $a^r$ (since $-1 \in H_0$), and $U_0(a^r) = U_0(a^r z)$.
- For $t = 0, s = 64$: $(a^r x^{64})^{-1} = a^{-9^{192} r} x^{192} = a^{r'} z x^{64}$ (since $x^{128} = z$), and $U_0((a^r x^{64})^{-1}) = U_0(a^{r'} x^{192}) = 0 = U_0(z a^r x^{64})$. Symmetrically, for $s = 192$, $(a^r x^{192})^{-1} = a^{r'} x^{64} = a^{r'} z x^{192}$, and $U_0((a^r x^{192})^{-1}) = U_0(a^{r'} x^{64}) = 3059502038974549870337 = U_0(z a^r x^{192})$.
- For $t = 0, s \in \{16, 48, 80, 112, 144, 176, 208, 240\}$: $(x^s)^{-1} = x^{256-s}$ and $z x^s = x^{(s+128)\bmod 256}$ both lie in the same four-element set $\{16, 112, 144, 240\}$ or $\{48, 80, 176, 208\}$.
- For $t = 0, s \in \{32, 96, 160, 224\}$: $(x^{32})^{-1} = x^{224}$ and $z x^{32} = x^{160}$ both carry coefficient $-Y/1028$, and $(x^{96})^{-1} = x^{160}$ and $z x^{96} = x^{224}$ both carry $-Y/1028$ (and $+Y/1028$ for $s \in \{160, 224\}$).
- For $t = 1, s \in \{0, 128\}$: $(a^r p_0)^{-1} = a^{-r} p_0^{-1} = a^{-r} z p_0$; since $-1 \in H_0$, $-r$ lies in the same coset $H_k$ as $r$, so $U_0((a^r p_0)^{-1}) = U_0(a^{-r} z p_0) = U_0(a^r z p_0) = U_0(z a^r p_0)$.

Hence $U_0^* = z U_0$, and therefore $u^* = z u$.

**Step 5 (Non-factorization: $u \ne g w$ for all $g \in Z(G)$ and $w^* = w$).** By Lemma 4.2, $Z(G) = \{1, z\}$. Suppose for contradiction that $u = g w$ for some $g \in \{1, z\}$ and $w \in \mathcal{Z}(\mathbb{Z}[G])^\times$ with $w^* = w$. Since $g^{-1} = g$ and $g^2 = 1$ for both $g \in \{1, z\}$, we obtain
$$u^* = (g w)^* = w^* g^{-1} = g w = u.$$
Equivalently, directly testing both elements of $Z(G) = \{1, z\}$ at $h_0 := (x^{64}, 1_H) \in G$ (which satisfies $h_0^{-1} = (x^{192}, 1_H) = z h_0$):
- The coefficient of $h_0$ in $u$ is $3059502038974549870337 \ne 0$, while the coefficient of $h_0^{-1} = z h_0$ in $u$ is $0$; hence $u^* \ne u$.
- The coefficient of $h_0$ in $z u$ is $0$, while the coefficient of $h_0^{-1} = z h_0$ in $z u$ is $3059502038974549870337 \ne 0$; hence $(z u)^* \ne z u$.

Therefore neither $u$ nor $z u$ is symmetric, so $u$ cannot be expressed as a product of a central element of $G$ and a symmetric central unit of $\mathbb{Z}[G]$. This completes the unconditional disproof of Kourovka Notebook Problem 14.3. $\square$

---

## 7. Independent Computational Verification Summary

Running `python -O -W error verify.py` executes the following completely self-contained, zero-floating-point, standard-library checks in ~3 seconds:

1. **Exhaustive verification of $H$ (order $64$):** All $64^3 = 262{,}144$ associativity triples, unique inverses, exact center $Z(H) = \{1, z_H\}$, exact class $C_{g_H}$ (size $4$), centrality of $\widehat{C}_{g_H}$ across all $64$ elements of $H$, and exact $\mathbb{Z}[H]$ identities $(1 - z_H)\widehat{C}_{g_H}^2 = -4(1 - z_H)$ and $D_H^2 = -8(1 - z_H)$.
2. **Exhaustive verification of $Q_{257}$ (order $512$) and $G_1$ (order $131{,}584$):** Defining relations, inverses, $Z(Q_{257}) = \langle x^2 \rangle$, homomorphism check of $\varphi : Q_{257} \to (\mathbb{Z}/257\mathbb{Z})^\times$ across all $512^2$ pairs, and exhaustive computation of $Z(G_1) = \{1, z\}$ across all $131{,}584$ elements of $G_1$.
3. **Exact algebraic number theory:** Exact arbitrary-precision computation of $(1+\sqrt{2})^{64} = X + Y\sqrt{2}$, exact multiplication table of $\mathcal{O}_{L_4}$ in the Gauss period basis $\{\eta_0, \dots, \eta_3\}$, exact polynomial multiplication in $\mathbb{Z}[\zeta_{257}]$ constructing $u_3$ and $\epsilon = u_3 \sigma(u_3)^{-1}$ and $\epsilon^{-1}$, and verification of all norm and congruence identities.
4. **Exact construction, centrality, augmentation, and antiinvolution:** Construction of all nonzero coefficients of $U_0, U_1, V_0, V_1$ with zero-remainder integer division checks, centrality under all three generators of $G_1$, $\varepsilon(u) = \varepsilon(v) = 1$, and exact $u^* = z u$, $v^* = z v$.
5. **Direct exact group-ring multiplication:** Direct exact integer convolution verifying $u v = 1_G$ and $v u = 1_G$ in $\mathbb{Z}[G]$, plus the explicit non-symmetry witness at $(x^{64}, 1_H)$.
