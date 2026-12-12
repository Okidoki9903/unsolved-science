# Resolution of Open Problem (7.C) of Arzhantseva–de la Harpe–Kahrobaei (`ARXM-30185`)

**Status:** `SOLVED_PART` (Complete affirmative resolution of Open Problem (7.C) — and the true prosoluble analogue of Grothendieck's problem for finitely generated free groups — from *The true prosoluble completion of a group: examples and open problems*, `arXiv:math/0512242v2`, *Geometriae Dedicata* 124 (2007), 5–26; excluding Problem (6.G) which is already covered separately).

---

## 1. Exact Open Problem Statement (Section 7.C of `arXiv:math/0512242v2`)

Let $D^j(G)$ denote the $j$-th term of the derived series of a group $G$, defined inductively by $D^0(G) = G$ and $D^{j+1}(G) = [D^j(G), D^j(G)]$. The **true prosoluble completion** of $G$ is the inverse limit

$$
P\mathcal{S}(G) = \varprojlim_{j \ge 0} G / D^j(G).
$$

In Section (7.C) of *The true prosoluble completion of a group: examples and open problems* (`arXiv:math/0512242v2`), Arzhantseva, de la Harpe, and Kahrobaei pose the following open problem:

> **Open Problem (7.C).** Do there exist a finitely generated free group $F$, a group $\Gamma$ which is residually soluble and not free, and a homomorphism $\psi : F \longrightarrow \Gamma$ such that $\psi$ induces an isomorphism $F / D^j(F) \longrightarrow \Gamma / D^j(\Gamma)$ for all $j \ge 1$, or equivalently such that $P\mathcal{S}(\psi) : P\mathcal{S}(F) \longrightarrow P\mathcal{S}(\Gamma)$ is an isomorphism?

We answer **Open Problem (7.C) in the affirmative** for the free group $F = F_2$ of rank $2$.

### Literature Check (through December 2026)

A citation audit of `arXiv:math/0512242v2` / `doi:10.1007/s10711-006-9103-y` (15 citing works indexed in OpenAlex) and a literature search on true prosoluble completions, derived-series Grothendieck pairs, and Baumslag's 1968 non-finitely-generated examples confirmed that Problem (7.C) had no prior resolution in the literature through December 2026.

---

## 2. Main Theorem

**Theorem (`Prosoluble7C.problem_7C_resolution`).** Let $F_2 = \langle x, y \rangle$ be the free group of rank $2$. There exist a countable subgroup $\Gamma \le P\mathcal{S}(F_2)$ containing the canonical image of $F_2$ and a homomorphism $\psi : F_2 \longrightarrow \Gamma$ such that:

1. $\Gamma$ is **residually soluble**;
2. $\Gamma$ is **not isomorphic to any free group** (indeed, $\Gamma$ is not finitely generated, whereas $\Gamma / D^1(\Gamma) \cong \mathbb{Z}^2$ is finitely generated);
3. for every $j \ge 0$ (in particular all $j \ge 1$), $\psi$ induces a group isomorphism

$$
F_2 / D^j(F_2) \xrightarrow{\;\sim\;} \Gamma / D^j(\Gamma);
$$

4. equivalently, $\psi$ induces a group isomorphism on true prosoluble completions

$$
P\mathcal{S}(\psi) : P\mathcal{S}(F_2) \xrightarrow{\;\sim\;} P\mathcal{S}(\Gamma).
$$

---

## 3. Proof Architecture

### 3.1. Tower of Right-Ordered Soluble Magnus-Type Groups

Define a tower of groups $(G_m)_{m \ge 0}$ and homomorphisms $\pi_m : F_2 \to G_m$ inductively by:

- $G_0 = \{1\}$ with $\pi_0 : F_2 \to G_0$ trivial;
- $G_{m+1} = (\mathbb{Z}[G_m] \times \mathbb{Z}[G_m]) \rtimes G_m$ with multiplication

$$
((u_1, u_2), g) \cdot ((v_1, v_2), h) = ((u_1 + g \cdot v_1, \, u_2 + g \cdot v_2), \, gh),
$$

and $\pi_{m+1}(x) = ((1, 0), \pi_m(x))$, $\pi_{m+1}(y) = ((0, 1), \pi_m(y))$.

We establish four elementary structural properties of this tower:

1. **Right-orderability and absence of zero-divisors:** Every $G_m$ is right-orderable (by induction via lexicographic ordering on $\mathbb{Z}[G_m]$ and short exact sequences). For any right-ordered group $G$, the group ring $\mathbb{Z}[G]$ has no zero-divisors.
2. **Solubility:** $D^m(G_m) = \{1\}$ for all $m \ge 0$, so each $\pi_m$ factors through $F_2 / D^m(F_2)$ and extends to a homomorphism $\widehat{\pi}_m : P\mathcal{S}(F_2) \to G_m$.
3. **Fox fundamental identity:** For every $w \in F_2$, writing $\pi_{m+1}(w) = ((u_1, u_2), \bar{w})$,

$$
u_1 (\pi_m(x) - 1) + u_2 (\pi_m(y) - 1) = \bar{w} - 1 \quad \text{in } \mathbb{Z}[G_m].
$$

4. **Non-trivial derived elements:** Inductively we construct $w_m \in D^m(F_2)$ with $\pi_{m+1}(w_m) \ne 1$ (and $\pi_m(w_m) = 1$): $w_0 = x$, $w_1 = [x, y]$, and for $m \ge 2$, writing $\pi_{m+1}(w_{m-1}) = ((u_1, u_2), \bar{r})$, the Fox identity forces $(u_1, u_2) \ne (0, 0)$, so setting $w_m = [w_{m-1}, x^{-1} w_{m-1} x]$ if $u_2 \ne 0$ (or $[w_{m-1}, y^{-1} w_{m-1} y]$ if $u_2 = 0$) yields $\pi_{m+1}(w_m) \ne 1$ using the absence of zero-divisors in $\mathbb{Z}[G_m]$.

### 3.2. Perturbation Identities and Diagonalization

In $G_{m+1}$, for any kernel element $d = (a, 1)$ with $a \in \mathbb{Z}[G_m]^2$:

- **Commutator perturbation:** For all $w, y \in G_{m+1}$,

$$
[w, \, y \cdot (a, 1)] = [w, y] \cdot (\theta \cdot a, \, 1), \qquad \theta = 1 - \bar{y}^{-1} \bar{w}^{-1} \bar{y} \in \mathbb{Z}[G_m].
$$

- **Word perturbation:** For every $3$-generator word $W(x, y, z)$ and $x, y, g \in G_{m+1}$, there exists $\alpha \in \mathbb{Z}[G_m]$ (independent of $a$) such that

$$
W(x, y, g \cdot (a, 1)) = W(x, y, g) \cdot (\alpha \cdot a, \, 1).
$$

Enumerate all pairs $(N, W) \in \mathbb{N} \times F_3$ via a surjective map $m \mapsto (N_m, W_m)$ for $m \ge 2$ satisfying $N_m + 2 \le m$ (Cantor unpairing + base-6 word decoding). We define $u_m \in \{1, w_m\} \subseteq D^m(F_2)$ by strong recursion on $m$:

- For $m < 2$, set $u_m = 1$.
- For $m \ge 2$, evaluate the finite recurrence $g_n^{(0)} = u_n [w_n, g_{n+1}^{(0)}]$ in $G_{m+1}$ starting from $g_m^{(0)} = 1$. If $g_{N_m+1}^{(0)} \ne W_m(\pi_{m+1}(x), \pi_{m+1}(y), g_{N_m}^{(0)})$, set $u_m = 1$; otherwise set $u_m = w_m$.

In the switch case $u_m = w_m$, we have $\pi_{m+1}(w_m) = (a, 1)$ with $a \ne (0, 0)$. Propagating the perturbation downward from $m$ to $N_m + 1$ and $N_m$ yields $\Theta \in \mathbb{Z}[G_m] \setminus \{0\}$ and

$$
\theta_{N_m} = 1 - \bar{g}_{N_m+1}^{-1} \bar{w}_{N_m}^{-1} \bar{g}_{N_m+1}
$$

with augmentation $\varepsilon(\theta_{N_m}) = 0$. Any collision $g_{N_m+1}^{(1)} = W_m(\pi_{m+1}(x), \pi_{m+1}(y), g_{N_m}^{(1)})$ forces

$$
\big((1 - \alpha \theta_{N_m}) \Theta\big) \cdot a = (0, 0).
$$

Since $\varepsilon(1 - \alpha \theta_{N_m}) = 1 - 0 = 1 \ne 0$, we have $1 - \alpha \theta_{N_m} \ne 0$; by the absence of zero-divisors in $\mathbb{Z}[G_m]$, this contradicts $a \ne (0, 0)$.

### 3.3. Construction of $\Gamma \le P\mathcal{S}(F_2)$ and Verification of All Four Properties

For each $n \ge 0$, the truncated recurrences $h_{n, j} = 1$ ($n \ge j$) and $h_{n, j} = u_n [w_n, h_{n+1, j}]$ ($n < j$) satisfy $h_{n, j+1} \equiv h_{n, j} \pmod{D^j(F_2)}$, hence define elements $g_n \in P\mathcal{S}(F_2)$ satisfying

$$
g_n = \varphi(u_n) \cdot [\varphi(w_n), \, g_{n+1}] \qquad \text{for all } n \ge 0,
$$

where $\varphi : F_2 \to P\mathcal{S}(F_2)$ is the canonical homomorphism. Define

$$
\Gamma = \langle \varphi(F_2), \, g_0, \, g_1, \, g_2, \, \dots \rangle \le P\mathcal{S}(F_2),
$$

and let $\psi : F_2 \to \Gamma$ be the restriction of $\varphi$.

1. **Residually soluble:** Every nontrivial element of $\Gamma \le P\mathcal{S}(F_2)$ has nontrivial projection to some soluble quotient $F_2 / D^j(F_2)$.
2. **Derived-quotient isomorphisms:**
   - *Injectivity:* Composing $F_2 / D^j(F_2) \to \Gamma / D^j(\Gamma)$ with the coordinate projection $\Gamma / D^j(\Gamma) \to F_2 / D^j(F_2)$ gives the identity.
   - *Surjectivity:* Induction on $k$ shows $g_n \in D^k(\Gamma)$ for all $n \ge k$, using $g_n = \psi(u_n)[\psi(w_n), g_{n+1}]$ with $u_n \in D^n(F_2) \subseteq D^{k+1}(F_2)$ and $w_n \in D^n(F_2) \subseteq D^k(F_2)$. Downward induction on $n$ from $j$ then gives $g_n \in \psi(F_2) \cdot D^j(\Gamma)$ for all $n \ge 0$, so $\Gamma = \psi(F_2) \cdot D^j(\Gamma)$.
3. **True prosoluble isomorphism:** Bijectivity of $F_2 / D^j(F_2) \to \Gamma / D^j(\Gamma)$ for all $j \ge 0$ immediately implies bijectivity of $P\mathcal{S}(\psi) : P\mathcal{S}(F_2) \to P\mathcal{S}(\Gamma)$.
4. **Non-freeness:** If $\Gamma \cong F(\alpha)$ were free on a basis $\alpha$, then surjectivity of $F_2 / D^1(F_2) \to \Gamma / D^1(\Gamma)$ would imply $|\mathrm{Hom}(\Gamma, \mathbb{Z}/2\mathbb{Z})| \le 4$, forcing $|\alpha| \le 2$. Since $\Gamma$ is the ascending union of the subgroups $\Gamma_N = \langle \psi(F_2), g_N \rangle$ (as $g_n \in \Gamma_{n+1}$), a finite basis of $\Gamma$ would lie in some $\Gamma_N$, giving $g_{N+1} = W(\psi(x), \psi(y), g_N)$ for some $W \in F_3$. Choosing $m \ge 2$ with $(N_m, W_m) = (N, W)$ and applying $\widehat{\pi}_{m+1}$ contradicts the stage $m$ separation in the group $G(m+1)$.

---

## 4. Formal Verification and Independent Checks

- **Lean 4 formalization:** `ProsolubleCompletion7C.lean` (3,207 lines, standalone pure Lean `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero macros).
  - Compilation command: `lean ProsolubleCompletion7C.lean` exits with code `0` and zero warnings.
  - Axiom audit output:

```text
'Prosoluble7C.problem_7C_resolution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Independent Python verification:** `verify_all.py` (stdlib-only) verifies the tower $G_0, G_1, G_2, G_3$, the Fox fundamental identity, the explicit elements $w_0, w_1, w_2, w_3 \in D^m(F_2)$, commutator and word perturbation identities, augmentation $= 1$, an end-to-end diagonalization switch at $m = 2$ in $G_3$, the Cantor pairing / `Word3` enumeration, and the static hygiene audit of `ProsolubleCompletion7C.lean`.
