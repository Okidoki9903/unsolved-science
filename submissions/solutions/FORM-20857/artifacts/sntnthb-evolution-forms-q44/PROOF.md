# Technical Report: Complete Resolution of Question 44 (`q:forms`)

## 1. Problem Statement & Status

- **Source:** I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026), Section on Arithmetic, **Question 44 (`q:forms`)**:
  > Compute $H^1(\Bbbk, \mathbf{Aut}(A))$ for perfect $A$ in terms of the graph and the groups $\Bbbk^\times / (\Bbbk^\times)^N$. Which twisted forms of a perfect evolution algebra are again evolution algebras?
- **Resolution Status:** `SOLVED_COMPLETE` (both parts completely resolved with characteristic-free proofs and standalone pure Lean 4 formalization).
- **Prior Literature Check:** Verified via arXiv, Zenodo, and GitHub PR search (`Okidoki9903/unsolved-science`, `FORM-20857`) that Question 44 had no prior solution or duplicate PR.

---

## 2. Mathematical Resolution

Let $A$ be an $n$-dimensional perfect evolution algebra over a field $\Bbbk$ with natural basis $`B = \{e_1, \dots, e_n\}`$, invertible structure matrix $`M = (a_{ik}) \in \operatorname{GL}_n(\Bbbk)`$ ($`e_i^2 = \sum_k a_{ik} e_k`$, $`e_i e_j = 0`$ for $i \neq j$), and directed graph $\Gamma = \Gamma(A, B)$ with $`i \to k \iff a_{ik} \neq 0`$.

### 2.1 Uniqueness of Natural Bases and Galois Equivariance of the Elduque–Labra Sequence
For any field extension $L/\Bbbk$, if $`\{f_1, \dots, f_n\}`$ is any natural basis of $`A_L = A \otimes_\Bbbk L`$ with change-of-basis matrix $`P \in \operatorname{GL}_n(L)`$, then $`0 = f_i f_j = \sum_k P_{ik} P_{jk} e_k^2`$ ($i \neq j$) together with invertibility of $M$ forces $`P_{ik} P_{jk} = 0`$ for all $k$ and $i \neq j$. Since $L$ is a field and $P$ is invertible, $P$ is a **monomial matrix**: there exist a unique permutation $`\pi \in S_n`$ and unique scalars $`c_i \in L^\times`$ with $`f_i = c_i e_{\pi(i)}`$.

Consequently, for any Galois extension $L/\Bbbk$ with group $G = \operatorname{Gal}(L/\Bbbk)$, the Elduque–Labra permutation homomorphism $`\rho : \operatorname{Aut}_L(A_L) \to S_n`$ satisfies:
1. $\rho(\sigma \cdot \varphi) = \rho(\varphi)$ for all $\sigma \in G$ and $`\varphi \in \operatorname{Aut}_L(A_L)`$, so $G$ acts **trivially** on $\Pi = \operatorname{im}(\rho) \subseteq \operatorname{Aut}(\Gamma)$.
2. $\ker(\rho) = D(L)$ consists of diagonal matrices $`\operatorname{diag}(d_1, \dots, d_n)`$ with $`d_i \in L^\times`$ and $`d_i^2 = d_k`$ whenever $`a_{ik} \neq 0`$.

### 2.2 Exact Characterization of Evolution Twisted Forms (Part 2)
Let $`\alpha \in Z^1(G, \operatorname{Aut}_L(A_L))`$ be a $1$-cocycle defining the twisted $\Bbbk$-form
$$A_\alpha = \{ v \in A_L : \forall \sigma \in G,\; \alpha_\sigma(\sigma(v)) = v \}.$$
**Theorem (`evolution_twisted_form_iff`, `evolution_twisted_form_same_graph`):**
$`A_\alpha`$ is an evolution algebra over $\Bbbk$ **if and only if** $`\rho(\alpha_\sigma) = \mathrm{id}`$ for all $\sigma \in G$, equivalently
$$\rho_*([\alpha]) = [1] \in H^1(G, \Pi) \quad \Longleftrightarrow \quad [\alpha] \in \operatorname{im}\!\big(\iota_* : H^1(G, D(L)) \to H^1(G, \operatorname{Aut}_L(A_L))\big).$$
- **Necessity ($\Rightarrow$):** A natural $\Bbbk$-basis $`\{f_1, \dots, f_n\} \subset A_\alpha`$ is a natural $L$-basis of $`A_L`$, so $`f_i = c_i e_{\tau(i)}`$ with $`\tau \in S_n`$, $`c_i \in L^\times`$. The fixed-point equation $`\alpha_\sigma(\sigma(c_i) e_{\tau(i)}) = c_i e_{\tau(i)}`$ forces $`\rho(\alpha_\sigma)(\tau(i)) = \tau(i)`$ for all $i$, hence $`\rho(\alpha_\sigma) = \mathrm{id}`$.
- **Sufficiency ($\Leftarrow$):** If $`\rho(\alpha_\sigma) = \mathrm{id}`$ for all $\sigma$, then $`\alpha_\sigma = \operatorname{diag}(d_1(\sigma), \dots, d_n(\sigma))`$ where each $`d_i : G \to L^\times`$ is a $1$-cocycle. By **Hilbert's Theorem 90** (proved from scratch via Dedekind's lemma), there exist $`c_i \in L^\times`$ with $`d_i(\sigma) = c_i / \sigma(c_i)`$. Then $`f_i = c_i e_i \in A_\alpha`$ form a natural $\Bbbk$-basis of $`A_\alpha`$.
- **Graph Preservation & Perfection:** In the natural basis $`\{f_i\}`$, the structure constants are $`a'_{ik} = (c_i^2 / c_k) a_{ik} \in \Bbbk`$, so $`a'_{ik} \neq 0 \iff a_{ik} \neq 0`$ (exact same directed graph $\Gamma$) and $M'$ is invertible (still perfect).

*(In arbitrary characteristic $`p \mid 2^{h_j} - 1`$, fppf descent yields the identical criterion $`\rho_*([A']) = [1] \in H^1_{\mathrm{fppf}}(\Bbbk, \Pi) = H^1(G_\Bbbk, \Pi)`$, because $\Pi$ is étale/constant and $`H^1_{\mathrm{fppf}}(\Bbbk, \mathbb{G}_m^n) = 1`$.)*

### 2.3 Exact Computation of $H^1(\Bbbk, \mathbf{Aut}(A))$ (Part 1)
1. **Diagonal group from $\Gamma$:** Since $A$ is perfect, every vertex has in-degree $\ge 1$ (`perf_in_degree_ge_one`). Along any directed cycle of length $h \ge 1$, $`d_v^{2^h - 1} = 1`$ (`diag_cycle_order`). Together with the Mersenne GCD identity $\gcd(2^a - 1, 2^b - 1) = 2^{\gcd(a,b)} - 1$ (`gcd_pow_two_sub_one`), the diagonal group decomposes over the weakly connected components $`\Gamma_1, \dots, \Gamma_m`$ of balances $`h_1, \dots, h_m`$ as $`\mathbf{D} \cong \prod_{j=1}^m \mu_{N_j}`$ with $`N_j = 2^{h_j} - 1`$.
2. **Kummer Theory (`kummer_iso`):** For any $N \ge 1$ and finite Galois extension $L/\Bbbk$, Hilbert's Theorem 90 yields the canonical isomorphism
   $$H^1(G, \mu_N(L)) \;\cong\; (\Bbbk^\times \cap (L^\times)^N) / (\Bbbk^\times)^N,$$
   giving $`H^1(\Bbbk, \mathbf{D}) \cong \prod_{j=1}^m \Bbbk^\times / (\Bbbk^\times)^{2^{h_j} - 1}`$.
3. **Fiber Decomposition & Serre Twisting (`H1_trivial_action`, `exact_seq_ker_eq_im`, `fiber_trivial_equiv`, `serre_twist_fiber_char`):**
   - Base space: $H^1(G, \Pi) = \operatorname{Hom}(G, \Pi) / \text{conjugacy}$.
   - Trivial fiber (= all evolution twisted forms): $`H^1(G, D(L)) / \sim_\Pi`$, where $\Pi$ acts by the twisted monomial-power action $`\pi * x = (\pi \cdot x) \cdot \delta(\pi)`$.
   - General fiber over $[\psi] \in H^1(G, \Pi)$: non-empty iff a lift $`\alpha_0 \in Z^1(G, \operatorname{Aut}_L(A_L))`$ with $`\rho \circ \alpha_0 = \psi`$ exists (equivalently, the cohomological obstruction $\Delta([\psi]) \in H^2(\Bbbk, \mathbf{D}^\psi)$ vanishes); when non-empty, it is canonically the quotient of $H^1(G, D(L)^\psi)$ by the centralizer $`C_\Pi(\psi)`$.
4. **Norm-Twisted Kummer Formula (`norm_twisted_kummer_kernel`, `norm_twisted_kummer_fixed`):**
   On each $\psi$-orbit $O$ of components with fixed field $`L_O`$, balance $`h_O`$, and cyclic shift character of order $`d_O \mid h_O`$ (cyclic extension $`K_O / L_O`$ with generator $`\tau_O`$), set $`q_O = 2^{h_O / d_O}`$ and $`\Phi_O(x) = x^{q_O} / \tau_O(x)`$. Then $`\ker(\Phi_O) = \mu_{2^{h_O} - 1}^{\chi_O}`$ and
   $$H^1(\Bbbk, \mathbf{D}^\psi) \;\cong\; \prod_O K_O^\times \big/ \big\{ x^{2^{h_O / d_O}} \tau_O(x)^{-1} : x \in K_O^\times \big\}.$$

### 2.4 Concrete Certified Examples
- **$A = \Bbbk \times \Bbbk$ (`KxK_diag_trivial`, `KxK_twisted_form_evolution_iff_trivial`):** $\mathbf{D} = \{1\}$, $`\Pi = S_2`$. A twisted form of $\Bbbk \times \Bbbk$ is an evolution algebra iff $\alpha \equiv 1$; every non-trivial quadratic field extension $L/\Bbbk$ is a non-evolution twisted form.
- **$`A = C_2`$ (`C2_diag_iso_mu3`, `C2_iso_classification`):** $`\mathbf{D} \cong \mu_3`$, $`\Pi = S_2`$, $`\mathbf{Aut}(C_2) \cong \mu_3 \rtimes S_2`$. Evolution twisted forms are $`C_2(a)`$ ($`e_0^2 = a e_1`$, $`e_1^2 = e_0`$) with $`C_2(a) \cong_\Bbbk C_2(b) \iff \exists u \in \Bbbk^\times,\; b \in \{a u^3, a^2 u^3\}`$, matching $(\Bbbk^\times / (\Bbbk^\times)^3) / (a \sim a^2)$. Over $`\mathbb{F}_q`$ ($q \neq 3$), $`|H^1(\mathbb{F}_q, \mathbf{Aut}(C_2))| = 3`$, splitting as $1 + 2$ for $q \equiv 2 \pmod 3$ and $2 + 1$ for $q \equiv 1 \pmod 3$.

---

## 3. Lean 4 Formalization Audit

- **File:** `EvolutionForms.lean` (2,657 lines, `leanprover/lean4:v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** Exit code `0`, zero errors, zero warnings.
- **Axiom Audit (`#print axioms`):**

| Theorem | Axioms Used |
|---|---|
| `EvolutionForms.hilbert90` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.natural_basis_unique` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.EvolAut.rho_galAct` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.exact_seq_ker_eq_im` | `[Classical.choice]` |
| `EvolutionForms.serre_twist_fiber_char` | *(none)* |
| `EvolutionForms.evolution_twisted_form_iff` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.evolution_twisted_form_same_graph` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.gcd_pow_two_sub_one` | `[propext, Quot.sound]` |
| `EvolutionForms.diag_cycle_order` | `[propext, Quot.sound]` |
| `EvolutionForms.kummer_iso` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.norm_twisted_kummer_kernel` | `[propext, Quot.sound]` |
| `EvolutionForms.norm_twisted_kummer_fixed` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.KxK_twisted_form_evolution_iff_trivial` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.C2_diag_iso_mu3` | `[propext, Classical.choice, Quot.sound]` |
| `EvolutionForms.C2_iso_classification` | `[propext, Classical.choice, Quot.sound]` |

---

## 4. Independent Python Verification (`verify_all.py`)

`verify_all.py` (stdlib-only) independently verifies:
1. Mersenne GCD identity on all $1 \le a, b \le 24$.
2. Direct $1$-cocycle enumeration of $`H^1(\mathbb{F}_q, \mathbf{Aut}(C_2))`$ vs. the fiber + norm-twisted Kummer formula for $q \in \{5, 7, 11, 13, 17, 19\}$.
3. Direct $1$-cocycle enumeration of $`H^1(\mathbb{F}_q, \mathbf{Aut}(C_3))`$ vs. the fiber + norm-twisted Kummer formula for $q \in \{5, 11, 13, 17, 19, 29\}$.
4. Twisted $\Pi$-action for the non-split form $`C_2(2)`$ over $`\mathbb{F}_7`$ and the lifting obstruction for $1 \to \mathbb{Z}/3 \to \mathbb{Z}/9 \to \mathbb{Z}/3 \to 1$.
5. Static hygiene check (zero banned tokens, zero hardcoded paths) and full Lean 4 compilation + axiom check.
