# Negative Resolution of Problem 32 in `arXiv:2511.20377v3`

## Target Problem & Prior-Art Audit

- **Catalog Entry:** `ARXM-30067` (S. Kunnawalkam Elayavalli, *50 Open Problems: Ultraproduct II1 factors*, `arXiv:2511.20377v3`, August 2026).
- **Exact Target:** **Problem 32** (`source/main.tex`, lines 430–432; numbered Problem 31 in earlier versions):
  > Suppose $M$ is a separable subfactor having two embeddings $\pi_i: M \to N^{\mathcal{U}}$ and further suppose $\varphi_n: N \to N$ are a sequence of unital completely positive maps, such that $\Phi = (\varphi_n)_{\mathcal{U}}$ conjugates $\pi_1$ to $\pi_2$. Then does there exist a unitary $u \in N^{\mathcal{U}}$ that conjugates $\pi_1$ and $\pi_2$?
- **Verdict:** **Disproved (Negative Answer)** — resolved completely under ZFC for every non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$ (without CH or any special ultrafilter assumption), even when every $\varphi_n$ is a trace-preserving star automorphism of a separable Connes-embeddable type $\mathrm{II}_1$ factor $N$ and $\Phi = \alpha^{\mathcal{U}}$ is a trace-preserving star automorphism of $N^{\mathcal{U}}$.
- **Prior-Art Check (through December 2026):** Problem 32 is unmarked in `arXiv:2511.20377v3` and is not among the previously resolved problems. Literature searches through December 2026 (including Atkinson–Kunnawalkam Elayavalli 2021 and Atkinson–Goldbring–Kunnawalkam Elayavalli 2022, which study ucp-conjugacy specifically into $R^{\mathcal{U}}$ where every automorphism of $R$ is approximately inner) confirm no prior published or preprint resolution of Problem 32.

---

## Explicit Counterexample

Let $\mathbb{F}_2 = \langle a, b \rangle$ be the free group on two generators, and let $N = M = L(\mathbb{F}_2)$ be its group von Neumann algebra with its canonical faithful normal tracial state $\tau(x) = \langle x \delta_e, \delta_e \rangle$. (If one additionally requires $M \subsetneq N$ to be a proper subfactor, set $N = L(\mathbb{F}_3) = L(\langle a, b, c \rangle)$ and $M = L(\langle a, b \rangle) \subsetneq N$; the proof and exact $1/18$ lower bound below hold verbatim.)

Let $\alpha_0 \in \mathrm{Aut}(\mathbb{F}_2)$ be the generator-flip automorphism
$$\alpha_0(a) = b, \qquad \alpha_0(b) = a,$$
and let $\alpha \in \mathrm{Aut}(L(\mathbb{F}_2))$ be the induced trace-preserving star automorphism satisfying $\alpha(\lambda(g)) = \lambda(\alpha_0(g))$ for all $g \in \mathbb{F}_2$.

For any non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$, define:

1. **Two trace-preserving embeddings** $\pi_1, \pi_2 : M \to N^{\mathcal{U}}$:
   $$\pi_1(x) = (x, x, x, \dots)_{\mathcal{U}}, \qquad \pi_2(x) = (\alpha(x), \alpha(x), \alpha(x), \dots)_{\mathcal{U}}.$$
2. **A sequence of trace-preserving unital completely positive maps** $\varphi_n : N \to N$:
   $$\varphi_n := \alpha \qquad (n \in \mathbb{N}).$$
   Since every star automorphism of a tracial von Neumann algebra is a trace-preserving unital completely positive map, the ultraproduct map $\Phi = \alpha^{\mathcal{U}} : N^{\mathcal{U}} \to N^{\mathcal{U}}$ is a well-defined trace-preserving star automorphism of $N^{\mathcal{U}}$ (with inverse $\Phi^{-1} = (\alpha^{-1})^{\mathcal{U}}$).
3. **Conjugation by $\Phi$:** For every $x \in M$,
   $$\Phi(\pi_1(x)) = (\alpha(x))_{\mathcal{U}} = \pi_2(x), \qquad \Phi^{-1}(\pi_2(x)) = \pi_1(x).$$

### Main Theorem (Quantitative Obstruction to Unitary Conjugacy)

**Theorem.** For every unitary $u \in \mathcal{U}(L(\mathbb{F}_2))$,
$$\max\big(\|u \lambda(a) u^* - \lambda(b)\|_2,\; \|u \lambda(b) u^* - \lambda(a)\|_2\big) \ge \frac{1}{18}.$$
Consequently, for every non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$ and every unitary $U \in \mathcal{U}(L(\mathbb{F}_2)^{\mathcal{U}})$,
$$\max\big(\|U \pi_1(\lambda(a)) U^* - \pi_2(\lambda(a))\|_2,\; \|U \pi_1(\lambda(b)) U^* - \pi_2(\lambda(b))\|_2\big) \ge \frac{1}{18} > 0.$$
In particular, no unitary $U \in L(\mathbb{F}_2)^{\mathcal{U}}$ conjugates $\pi_1$ to $\pi_2$.

---

## Self-Contained Proof

### Step 1: Reduction to Twisted Conjugation on $\ell^2(\mathbb{F}_2)$

Let $u \in \mathcal{U}(L(\mathbb{F}_2))$ and set $\xi := u \delta_e \in \ell^2(\mathbb{F}_2)$, so $\|\xi\|_2 = \|u\|_2 = 1$. Since $u$ commutes with right translation $\rho(g^{-1})$ and $\lambda(g)\delta_e = \rho(g^{-1})\delta_e$, for every $g, x \in \mathbb{F}_2$ we have
$$(u \lambda(g) \delta_e)(x) = \xi(x g^{-1}), \qquad (\lambda(\alpha_0(g)) u \delta_e)(x) = \xi(\alpha_0(g)^{-1} x).$$
Using right-unitary invariance of $\|\cdot\|_2$ and substituting $y = x g^{-1}$,
$$\|u \lambda(g) u^* - \lambda(\alpha_0(g))\|_2^2 = \|u \lambda(g) - \lambda(\alpha_0(g)) u\|_2^2 = \sum_{y \in \mathbb{F}_2} \big|\xi(y) - \xi(\alpha_0(g)^{-1} y g)\big|^2.$$
Define the **twisted conjugation action** of $\mathbb{F}_2$ on $\mathbb{F}_2$ by
$$g \cdot y := \alpha_0(g) y g^{-1}.$$
This is a left group action on all of $\mathbb{F}_2$ (including the identity element $e$), and the associated unitary representation $(\pi(g)\xi)(y) := \xi(g^{-1} \cdot y) = \xi(\alpha_0(g)^{-1} y g)$ satisfies
$$\|u \lambda(g) u^* - \lambda(\alpha_0(g))\|_2 = \|\pi(g)\xi - \xi\|_2.$$

### Step 2: Paradoxical Decomposition of $\mathbb{F}_2$

Identify elements of $\mathbb{F}_2$ with reduced words over $\{a, a^{-1}, b, b^{-1}\}$, and let $E \subseteq \mathbb{F}_2$ be the set of all reduced words whose first letter is $b$ or $b^{-1}$ (note $e \notin E$).

1. **$a \cdot (\mathbb{F}_2 \setminus E) \subseteq E$:** If $y = e$, then $a \cdot e = b a^{-1} \in E$. If $y \notin E$ is nonempty, then $y$ starts with $a$ or $a^{-1}$, so $b y$ is reduced of length at least $2$ starting with $b$. Right-multiplying by $a^{-1}$ cancels at most the last letter of $y$ (never the leading $b$), so $a \cdot y = b y a^{-1} \in E$.
2. **$E$, $b \cdot E$, and $b^2 \cdot E$ are pairwise disjoint:** Take any $y \in E$ (starting with $b^{\pm 1}$).
   - For $b \cdot y = a y b^{-1}$: if $y = b$, then $b \cdot y = a$; if $y = b^{-1}$, then $b \cdot y = a b^{-2}$; if $|y| \ge 2$, right-multiplying the reduced word $a y$ by $b^{-1}$ leaves its prefix $a b^{\pm 1}$ intact. Thus $b \cdot y$ is either $a$ or starts with $a b^{\pm 1}$; in particular $b \cdot y \notin E$ and $b \cdot y$ never starts with $a a$.
   - For $b^2 \cdot y = a^2 y b^{-2}$: checking $|y| \in \{1, 2\}$ directly gives reduced words starting with $a a$ (specifically $a^2 b^{-1}, a^2 b^{-3}, a^2, a^2 b a^{\pm 1} b^{-2}, a^2 b^{-1} a^{\pm 1} b^{-2}, a^2 b^{-4}$), and for $|y| \ge 3$ each of the two right-multiplications by $b^{-1}$ preserves the prefix $a a$. Thus $b^2 \cdot y$ always starts with $a a$, so $b^2 \cdot y \notin E$ and $b^2 \cdot y \notin b \cdot E$.

### Step 3: Quantitative Lower Bound $\delta \ge 1/18$

Let $\mu(S) := \sum_{y \in S} |\xi(y)|^2$ be the probability measure on $\mathbb{F}_2$ associated to the unit vector $\xi$, and let $\delta := \max(\|\pi(a)\xi - \xi\|_2, \|\pi(b)\xi - \xi\|_2)$. By Cauchy–Schwarz and unitarity of $\pi(g)$, for every $g \in \mathbb{F}_2$ and $S \subseteq \mathbb{F}_2$,
$$|\mu(g \cdot S) - \mu(S)| \le \|\pi(g^{-1})\xi - \xi\|_2 (\|\pi(g^{-1})\xi\|_2 + \|\xi\|_2) = 2 \|\pi(g)\xi - \xi\|_2.$$
Moreover $\|\pi(b^2)\xi - \xi\|_2 \le 2 \|\pi(b)\xi - \xi\|_2 \le 2\delta$. Therefore:

1. $1 - \mu(E) = \mu(\mathbb{F}_2 \setminus E) \le \mu(a \cdot (\mathbb{F}_2 \setminus E)) + 2\delta \le \mu(E) + 2\delta$, giving $1 \le 2\mu(E) + 2\delta$.
2. By pairwise disjointness of $E$, $b \cdot E$, and $b^2 \cdot E$,
   $$3\mu(E) \le \mu(E) + (\mu(b \cdot E) + 2\delta) + (\mu(b^2 \cdot E) + 4\delta) \le 1 + 6\delta.$$
3. Combining $3 \le 6\mu(E) + 6\delta$ and $6\mu(E) \le 2 + 12\delta$ yields $3 \le 2 + 18\delta$, i.e. $1 \le 18\delta$ and $\delta \ge 1/18$.

### Step 4: Passage to the Ultrapower $L(\mathbb{F}_2)^{\mathcal{U}}$

Every unitary $U \in \mathcal{U}(L(\mathbb{F}_2)^{\mathcal{U}})$ lifts to a sequence $(u_n)$ of unitaries $u_n \in \mathcal{U}(L(\mathbb{F}_2))$ indexed by $n \in \mathbb{N}$. Since every coordinate satisfies
$$\max\big(\|u_n \lambda(a) u_n^* - \lambda(b)\|_2,\; \|u_n \lambda(b) u_n^* - \lambda(a)\|_2\big) \ge \frac{1}{18},$$
for every tolerance $\varepsilon < 1/18$ the set of coordinates where both distances are at most $\varepsilon$ is empty, hence cannot belong to $\mathcal{U}$. Taking the ultralimit gives
$$\max\big(\|U \pi_1(\lambda(a)) U^* - \pi_2(\lambda(a))\|_2,\; \|U \pi_1(\lambda(b)) U^* - \pi_2(\lambda(b))\|_2\big) \ge \frac{1}{18} > 0.$$

---

## Remark on the Hyperfinite Case ($N = R$)

When $N = R$ (the hyperfinite $\mathrm{II}_1$ factor), every star automorphism of $R$ is approximately inner, so constant sequences of automorphisms do yield unitarily conjugate embeddings into $R^{\mathcal{U}}$. However, for general unital completely positive maps $\varphi_n : R \to R$ (not required to be automorphisms), identifying $R \cong M_2(R)$ and setting

$$
\varphi\begin{pmatrix} a & b \\ c & d \end{pmatrix} = \begin{pmatrix} a & 0 \\ 0 & a \end{pmatrix} = V_1^{\ast} X V_1 + V_2^{\ast} X V_2
$$

gives a 2-term Kraus ucp map bounded in $\|\cdot\|_2$ with norm $\sqrt{2}$ that maps $\mathrm{diag}(\sigma_1, \sigma_2)$ to $\mathrm{diag}(\sigma_1, \sigma_1)$, failing unitary conjugacy whenever $\sigma_1, \sigma_2 : M \to R^{\mathcal{U}}$ are disjoint embeddings. The $N = L(\mathbb{F}_2)$ counterexample above is strictly stronger in that every $\varphi_n$ is a trace-preserving star automorphism and $\Phi$ is an automorphism of $N^{\mathcal{U}}$.

---

## Formal Verification & Reproducibility

- **Standalone Lean 4 (`v4.36.0`, `Init` only, zero external imports):** `Problem32Counterexample.lean` (990 lines).
  - Formally constructs the free group $\mathbb{F}_2$ via reduced words with full group axioms, the flip automorphism $\alpha_0$, the twisted conjugation action, the complete paradoxical decomposition of $\mathbb{F}_2$ (`twisted_a_compl_subset_E`, `twisted_b_E_disjoint_E`, `twisted_b2_E_disjoint_E`, `twisted_b_E_disjoint_b2_E`), the exact quantitative lower bound `paradoxical_lower_bound` ($1 \le 18 \delta$), and the ultrapower counterexample theorems (`unitary_conjugation_obstruction_in_N`, `Phi_conjugates_pi1_to_pi2`, `no_unitary_in_ultrapower_conjugates`).
  - **Compilation:** Exits with code `0` and `0` warnings.
  - **Axiom audit (`#print axioms`):** Only standard Lean axioms:
    - `Phi_conjugates_pi1_to_pi2`: `[propext]`
    - `twisted_a_compl_subset_E`, `twisted_b_E_disjoint_E`, `twisted_b2_E_disjoint_E`, `twisted_b_E_disjoint_b2_E`: `[propext, Quot.sound]`
    - `paradoxical_lower_bound`, `unitary_conjugation_obstruction_in_N`, `no_unitary_in_ultrapower_conjugates`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python Verification (`verify_all.py`, stdlib only):**
  - Verifies Lean hygiene, Lean compilation and axiom audit, exhaustive combinatorial verification of the paradoxical decomposition on $\mathbb{F}_2$ up to word length $7$ ($4373$ reduced words) and on $\mathbb{F}_3$ up to word length $5$ ($4687$ reduced words), numerical verification of the $1/18$ lower bound on $200$ random unit vectors in $\ell^2(\mathbb{F}_2)$, and `REPORT.md` hygiene.
  - Run `python -B verify_all.py` (exits `0`).
