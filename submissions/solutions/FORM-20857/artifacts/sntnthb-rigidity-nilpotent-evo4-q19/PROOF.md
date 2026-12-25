# Technical Report: Resolution of the Dimension-4 Rigidity Subquestion of Question 19 (`arXiv:2610.22248`)

## 1. Verdict and Problem Statement

- **Verdict:** `SOLVED_PART` (complete resolution of the explicit yes/no subquestion in Question 19; the open-ended classification of rigid algebras and degeneration diagrams in dimension $`\ge 5`$ remains open as a separate part of Question 19).
- **Source paper:** I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026).
- **Question number & label:** **Question 19** (`q:degen`, *Degenerations and rigidity*).
- **Verbatim statement of Question 19:**

  > *"Determine the rigid evolution algebras and the degeneration diagrams of (nilpotent) evolution algebras in dimension at least 5. **Is the generic nilpotent evolution algebra of Proposition 20 rigid within $`\mathcal{N}_n`$ when $`n = 4`$?**"*

- **Answer to the explicit yes/no subquestion:** **YES** — both **geometrically** (in all characteristics, including $`\operatorname{char} \mathbb{k} = 2`$) and **formally** (in all characteristics $`\neq 2`$).

---

## 2. Novelty Audit (through December 2026)

A systematic web search was performed across `arXiv.org` and `Zenodo.org` through December 2026:

1. Queries for `"2610.22248" "Question 19" OR "rigid" site:zenodo.org` and `"nilpotent evolution" "rigid" site:zenodo.org` returned **zero** prior resolutions of Question 19's rigidity subquestion on Zenodo.
2. Queries for `"Is the generic nilpotent evolution algebra" OR "rigid within" "evolution" site:zenodo.org OR site:arxiv.org` returned only the survey `arXiv:2610.22248` itself, where the question is posed as open.
3. Queries for Makhlouf and Pérez-Rodríguez (`arXiv:2512.07002`, *"On formal deformations and degenerations of evolution algebras"*, cited in Question 19) confirmed that they studied formal deformations inside the full class of evolution algebras and computed Hasse diagrams of degenerations in dimensions up to 4, without resolving geometric or formal rigidity of the generic algebra $`A_0`$ within $`\mathcal{N}_4`$.
4. Question 19 is absent from the exclusion list of previously resolved problems in `arXiv:2610.22248`.

---

## 3. Mathematical Proof

Let $`\mathcal{N}_4(\mathbb{k})`$ denote the variety of 4-dimensional nilpotent evolution algebra structures on $`\mathbb{k}^4`$. By Casas–Ladra–Omirov–Rozikov (`CLOR14`, cited in Proposition 20 of `arXiv:2610.22248`), every $`A \in \mathcal{N}_4(\mathbb{k})`$ has a natural basis $`(e_1, e_2, e_3, e_4)`$ in which the structure matrix is strictly upper triangular:

$$
e_1^2 = a_{12} e_2 + a_{13} e_3 + a_{14} e_4, \qquad
e_2^2 = a_{23} e_3 + a_{24} e_4, \qquad
e_3^2 = a_{34} e_4, \qquad
e_4^2 = 0, \qquad
e_i e_j = 0 \ (i \neq j).
$$

Let $`A_0`$ be the canonical representative of the generic 4-dimensional nilpotent evolution algebra, with $`(a_{12}, a_{13}, a_{14}, a_{23}, a_{24}, a_{34}) = (1, 1, 0, 1, 0, 1)`$:

$$
e_1^2 = e_2 + e_3, \qquad e_2^2 = e_3, \qquad e_3^2 = e_4, \qquad e_4^2 = 0.
$$

(In `iso_A0_allOnes`, we also verify that $`A_0`$ is isomorphic over **every** field $`\mathbb{k}`$ to the algebra $`M_{\mathrm{all1}}`$ with all six strictly upper triangular entries equal to $`1`$, matching the hypothesis $`\omega_{ij} \neq 0`$ for all $`i < j`$ in Proposition 20(3).)

### 3.1. Master Characteristic-Free Degree-6 Polynomial Obstruction

For any 4-dimensional algebra $`A`$ over any commutative ring $`R`$ and any $`x \in A`$, define

$$
P_A(x) := (x^2)^2 \cdot x^2 - (x \cdot x^2)^2.
$$

**Theorem 1 (`polyObstruction_SUT4`).** For every strictly upper triangular structure matrix $`M = (a_{12}, a_{13}, a_{14}, a_{23}, a_{24}, a_{34})`$ over any commutative ring $`R`$ and every $`x = (x_1, x_2, x_3, x_4) \in R^4`$:

$$
P_M(x) = \bigl(0,\; 0,\; 0,\; a_{12}^2 \, a_{13} \, a_{23} \, a_{34} \, x_1^6\bigr).
$$

*Proof sketch.* Computing directly in the natural basis:
- $`x^2 = (0,\; a_{12} x_1^2,\; a_{13} x_1^2 + a_{23} x_2^2,\; \dots)`$,
- $`(x^2)^2 = (0,\; 0,\; a_{23} a_{12}^2 x_1^4,\; \dots)`$,
- $`(x^2)^2 \cdot x^2 = (0,\; 0,\; 0,\; a_{34} a_{23} a_{12}^2 x_1^4 (a_{13} x_1^2 + a_{23} x_2^2))`$,
- $`x \cdot x^2 = (0,\; 0,\; a_{23} a_{12} x_1^2 x_2,\; \dots)`$,
- $`(x \cdot x^2)^2 = (0,\; 0,\; 0,\; a_{34} a_{23}^2 a_{12}^2 x_1^4 x_2^2)`$.

Subtracting cancels the $`x_1^4 x_2^2`$ term identically over $`\mathbb{Z}`$, leaving $`a_{12}^2 a_{13} a_{23} a_{34} x_1^6 e_4`$.

Consequently, over any field $`\mathbb{k}`$, $`\exists x \in M,\; P_M(x) \neq 0`$ holds if and only if $`a_{12}, a_{13}, a_{23}, a_{34}`$ are all non-zero (`exists_polyObstruction_SUT4_iff`).

### 3.2. Universal Normalization and Geometric Rigidity (All Characteristics)

For any commutative ring $`R`$ and $`M \in T_4(R)`$, a linear map

$$
\varphi(x_1, x_2, x_3, x_4) = (u_1 x_1,\; u_2 x_2,\; u_3 x_3,\; d_2 x_2 + d_3 x_3 + u_4 x_4)
$$

with units $`u_1, u_2, u_3, u_4 \in R^\times`$ is an $`R`$-algebra isomorphism $`M \xrightarrow{\sim} A_0`$ whenever:

$$
u_2 a_{12} = u_1^2, \quad u_3 a_{13} = u_1^2, \quad u_3 a_{23} = u_2^2, \quad u_4 a_{34} = u_3^2, \quad d_3 a_{23} + u_4 a_{24} = 0, \quad d_2 a_{12} + d_3 a_{13} + u_4 a_{14} = 0.
$$

When $`a_{12}, a_{13}, a_{23}, a_{34} \in R^\times`$ and $`u_1 \in R^\times`$ satisfies $`u_1^2 = a_{12}^2 a_{23} a_{13}^{-1}`$, setting

$$
u_2 = u_1^2 a_{12}^{-1}, \quad u_3 = u_1^2 a_{13}^{-1}, \quad u_4 = u_3^2 a_{34}^{-1}, \quad d_3 = -u_4 a_{24} a_{23}^{-1}, \quad d_2 = -(d_3 a_{13} + u_4 a_{14}) a_{12}^{-1}
$$

solves all six equations identically (`SUT4.mkIsoA0`).

**Theorem 2 (`orbit_A0_eq_open_locus` — Geometric Rigidity).** Over any quadratically closed field $`\mathbb{k}`$ (in particular, any algebraically closed field of **any** characteristic, including $`\operatorname{char} \mathbb{k} = 2`$), for every $`A \in \mathcal{N}_4(\mathbb{k})`$:

$$
A \cong A_0 \iff \exists x \in A,\quad (x^2)^2 \cdot x^2 \neq (x \cdot x^2)^2.
$$

Thus the $`\mathrm{GL}_4(\mathbb{k})`$-orbit $`O(A_0)`$ is **Zariski-open in $`\mathcal{N}_4(\mathbb{k})`$**: it is the exact intersection of $`\mathcal{N}_4(\mathbb{k})`$ with the Zariski-open complement of the closed polynomial-identity subvariety $`\{A \in \mathrm{Alg}_4(\mathbb{k}) : \forall x,\; P_A(x) = 0\}`$. No algebra in $`\mathcal{N}_4(\mathbb{k}) \setminus O(A_0)`$ degenerates to $`A_0`$.

**Theorem 3 (`universal_degeneration` — Zariski-Density & Uniqueness).** Over any quadratically closed field $`\mathbb{k}`$, every $`M \in \mathcal{N}_4(\mathbb{k})`$ is the $`t = 0`$ specialization of the explicit 1-parameter family

$$
M_t = (a_{12} + t,\; a_{13} + t,\; a_{14},\; a_{23} + t,\; a_{24},\; a_{34} + t),
$$

which satisfies $`M_t \cong A_0`$ for all $`t \notin \{-a_{12}, -a_{13}, -a_{23}, -a_{34}\}`$. Hence $`O(A_0)`$ is Zariski-dense in $`\mathcal{N}_4(\mathbb{k})`$, $`A_0`$ degenerates to every algebra in $`\mathcal{N}_4(\mathbb{k})`$, and $`A_0`$ is the **unique** rigid algebra in $`\mathcal{N}_4(\mathbb{k})`$.

### 3.3. Formal Rigidity within $`\mathcal{N}_4`$

Over any field $`\mathbb{k}`$ with $`\operatorname{char} \mathbb{k} \neq 2`$, we formalize the ring of formal power series $`\mathbb{k}[[t]]`$ (`FPS K`), construct explicit recursive series inversion (`invSeries`, `mul_invSeries`) for units with $`u(0) \neq 0`$, and prove Hensel's lemma for square roots (`sqrtSeries`, `sqrtSeries_sq`) for series with $`u(0) = 1`$:

$$
s_0 = 1, \qquad s_{n+1} = \frac{1}{2}\left(u_{n+1} - \sum_{i=0}^{n-1} s_{i+1} s_{n-i}\right).
$$

**Theorem 4 (`formal_rigidity_A0_in_N4` — Formal Rigidity).** Over any field $`\mathbb{k}`$ with $`\operatorname{char} \mathbb{k} \neq 2`$, for every formal deformation $`M_t \in T_4(\mathbb{k}[[t]])`$ reducing to $`A_0`$ modulo $`t`$, the target series $`W(t) = a_{12}(t)^2 a_{23}(t) a_{13}(t)^{-1}`$ satisfies $`W(0) = 1`$, so $`u_1(t) = \sqrt{W(t)} \in \mathbb{k}[[t]]^\times`$ has $`u_1(0) = 1`$, and `SUT4.mkIsoA0` produces an explicit $`\mathbb{k}[[t]]`$-algebra isomorphism $`\Phi : M_t \xrightarrow{\sim} A_0[[t]]`$ whose reduction modulo $`t`$ is the identity map on $`\mathbb{k}^4`$.

---

## 4. Formalization and Verification Summary

- **Lean 4 file:** `RigidityNilpotentEvo4.lean` (**1,331 lines**, standalone `Init`-only, zero external imports, Lean `v4.36.0`).
- **Verification script:** `verify_all.py` (Python standard library only).
- **Compilation & Axiom Audit Output:**

```text
[1/5] Checking master degree-6 polynomial identity over Q, GF(2), GF(3)...
      PASSED (exact over Q and exhaustive over GF(2)).
[2/5] Checking explicit SUT4 -> A0 isomorphisms...
      PASSED.
[3/5] Checking formal deformation trivialization over Q[[t]] mod t^8...
      PASSED.
[4/5] Compiling RigidityNilpotentEvo4.lean with Lean 4 (v4.36.0)...
      'RigidityNilpotentEvo4.polyObstruction_SUT4' depends on axioms: [propext]
      'RigidityNilpotentEvo4.iso_A0_allOnes' does not depend on any axioms
      'RigidityNilpotentEvo4.orbit_A0_eq_open_locus' depends on axioms: [propext]
      'RigidityNilpotentEvo4.universal_degeneration' does not depend on any axioms
      'RigidityNilpotentEvo4.formal_rigidity_A0_in_N4' depends on axioms: [propext, Quot.sound]
      PASSED (zero errors, standard axioms only).
[5/5] Running hygiene check across deliverables...
      PASSED.

ALL CHECKS PASSED SUCCESSFULLY.
```
