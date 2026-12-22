# FORM-20223: Complete Resolution of Open Problems 25, 28, and 29 (Inner Products, Cauchy–Schwarz Dichotomy, and Parseval's Identity in $`n`$-Cyclic Refined Neutrosophic Vector Spaces)

## 1. Target Problem Specification

- **Source:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, *Journal of Neutrosophic and Fuzzy Systems* (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Resolved Open Problems (strictly outside all previously resolved problems):**
  - **Open Problem 25:** Define inner products on an $`n`$-cyclic refined neutrosophic vector space.
  - **Open Problem 28:** Does the Cauchy–Schwarz inequality still hold true in $`n`$-cyclic refined neutrosophic vector spaces?
  - **Open Problem 29:** Does Parseval's identity still hold true in $`n`$-cyclic refined neutrosophic vector spaces?
- **Prior-Literature & Repository Verification (through December 2026):**
  - Literature searches across `arxiv.org`, `zenodo.org`, `americaspg.com`, and `digitalrepository.unm.edu` confirmed that prior work covered only standard/non-cyclic refined inner products (Abobala, *NSS* 2021) and a specialized 3-cyclic classification (Abobala & Sankari, *JNFS*), with zero general-$`n`$ resolution of Open Problems 25, 28, and 29.
  - Repository audit on `Okidoki9903/unsolved-science` confirmed zero duplicate PRs covering Open Problems 25, 28, or 29.

---

## 2. Main Mathematical Results

Let $`F`$ be any linearly ordered integral domain (in particular $`F = \mathbb{Z}, \mathbb{Q}, \mathbb{R}`$, or any ordered field), let $`n \ge 1`$, and let $`d \ge 0`$.

### 2.1. The Commutative $`*`$-Ring Structure of $`F_n(I)`$ and the Faithful Trace

The $`n`$-cyclic refined neutrosophic ring $`F_n(I) = \{a_0 + \sum_{j=1}^n a_j I_j \mid a_j \in F\}`$ (with $`I_i I_j = I_{(i+j)\bmod n}`$, where $`0 \bmod n`$ denotes the cyclic identity $`I_n`$) is canonically isomorphic via $`\Phi : F_n(I) \xrightarrow{\sim} F \times F[C_n]`$ to the direct product of $`F`$ and the cyclic group ring $`F[C_n]`$:
$$`\Phi\left(a_0 + \sum_{j=1}^n a_j I_j\right) = \left(a_0,\; (a_0 + a_n) g^0 + \sum_{j=1}^{n-1} a_j g^j\right).`$$

We equip $`F_n(I)`$ with the **canonical cyclic-reversal involution** $`* : F_n(I) \to F_n(I)`$:
$$`\left(a_0 + \sum_{j=1}^{n-1} a_j I_j + a_n I_n\right)^* = a_0 + \sum_{j=1}^{n-1} a_{n-j} I_j + a_n I_n.`$$
Under $`\Phi`$, $`*`$ acts as the identity on $`F`$ and as the standard group-algebra involution $`g^j \mapsto g^{-j}`$ on $`F[C_n]`$ (which coincides with complex conjugation on every $`\mathbb{C}`$-factor of $`\mathbb{R}[C_n]`$ when $`F = \mathbb{R}`$).

Define the $`F`$-linear **trace functional** $`\operatorname{tr}(a_0 + \sum_{j=1}^n a_j I_j) := 2 a_0 + a_n = a_0 + (\Phi_{\mathrm{cyc}}(z))_0`$. For every $`z \in F_n(I)`$, we prove the **Fundamental Trace Identity**:
$$`\operatorname{tr}(z z^*) = a_0^2 + (a_0 + a_n)^2 + \sum_{j=1}^{n-1} a_j^2 \ge 0, \qquad \operatorname{tr}(z z^*) = 0 \iff z = 0.`$$

Consequently, the **Hermitian-square positive cone**
$$`\mathcal{P}_n(F) := \left\{\sum_{k=1}^M z_k z_k^* \;\middle|\; z_k \in F_n(I)\right\}`$$
is closed under addition and multiplication, consists of self-adjoint elements ($`p^* = p`$), is trace-positive and trace-faithful, and is **pointed**: $`p \in \mathcal{P}_n(F) \wedge (-p) \in \mathcal{P}_n(F) \implies p = 0`$. Thus $`x \le_{\mathcal{P}} y :\iff y - x \in \mathcal{P}_n(F)`$ is a genuine ring-compatible partial order on $`F_n(I)`$.

### 2.2. Resolution of Open Problem 25 (Inner Products on $`V_n(I)`$)

On the $`n`$-cyclic refined neutrosophic vector space $`V_n(I) = F_n(I)^d`$, we compare two natural $`F_n(I)`$-valued pairings:
- **Canonical $`*`$-Hermitian inner product:** $`\langle X, Y \rangle_* := \sum_{i=1}^d X_i Y_i^*`$.
- **Naive bilinear pairing:** $`\langle X, Y \rangle_{\mathrm{bil}} := \sum_{i=1}^d X_i Y_i`$.

**Theorem (`open_problem_25_resolution`):** For every ordered integral domain $`F`$, every $`n \ge 1`$, and every dimension $`d`$:
1. $`\langle \cdot, \cdot \rangle_*`$ is $`F_n(I)`$-linear in the first variable, $`*`$-antilinear in the second, $`*`$-Hermitian symmetric ($`\langle Y, X \rangle_* = \langle X, Y \rangle_*^*`$), positive in $`\mathcal{P}_n(F)`$, and **strictly positive definite**: $`\langle X, X \rangle_* = 0 \iff X = 0`$.
2. For $`n \in \{1, 2\}`$, the involution $`*`$ is the identity, so $`\langle \cdot, \cdot \rangle_{\mathrm{bil}} = \langle \cdot, \cdot \rangle_*`$.
3. For **every** $`n \ge 3`$ and $`d \ge 1`$, $`\langle \cdot, \cdot \rangle_{\mathrm{bil}}`$ **fails positivity**: the nonzero vector $`X = (I_1 - I_{n-1}, 0, \dots, 0)`$ satisfies $`\operatorname{tr}(\langle X, X \rangle_{\mathrm{bil}}) = -2 < 0`$, hence $`\langle X, X \rangle_{\mathrm{bil}} \notin \mathcal{P}_n(F)`$.

### 2.3. Resolution of Open Problem 28 (Cauchy–Schwarz Inequality Dichotomy)

**Theorem (`lagrange_identity`, `open_problem_28_resolution`):** For every ordered integral domain $`F`$, every $`n \ge 1`$, and every dimension $`d`$:
1. **Exact Lagrange Identity in $`F_n(I)`$:** For all $`X, Y \in V_n(I)`$,
   $$`\langle X, X \rangle_* \langle Y, Y \rangle_* - \langle X, Y \rangle_* \langle Y, X \rangle_* = \sum_{1 \le i < j \le d} (X_i Y_j - X_j Y_i)(X_i Y_j - X_j Y_i)^* \in \mathcal{P}_n(F).`$$
2. **Universal $`*`$-Hermitian Cauchy–Schwarz Inequality:** For all $`X, Y \in V_n(I)`$,
   $$`\langle X, Y \rangle_* \langle X, Y \rangle_*^* \le_{\mathcal{P}} \langle X, X \rangle_* \langle Y, Y \rangle_*,`$$
   and hence in trace: $`\operatorname{tr}(\langle X, Y \rangle_* \langle X, Y \rangle_*^*) \le \operatorname{tr}(\langle X, X \rangle_* \langle Y, Y \rangle_*)`$.
3. **Exact Equality Characterization:** Equality holds if and only if all $`2 \times 2`$ minors vanish: $`X_i Y_j = X_j Y_i`$ for all $`i, j`$.
4. **Sharp $`n \le 2`$ vs. $`n \ge 3`$ Dichotomy for Naive Bilinear Cauchy–Schwarz:**
   - For $`n \in \{1, 2\}`$: $`\langle X, Y \rangle_{\mathrm{bil}}^2 \le_{\mathcal{P}} \langle X, X \rangle_{\mathrm{bil}} \langle Y, Y \rangle_{\mathrm{bil}}`$ holds universally.
   - For **every** $`n \ge 3`$ and $`d \ge 2`$: taking $`X = (1, 0, \dots, 0)`$ and $`Y = (0, I_1 - I_{n-1}, 0, \dots, 0)`$ gives $`\operatorname{tr}(\langle X, X \rangle_{\mathrm{bil}} \langle Y, Y \rangle_{\mathrm{bil}} - \langle X, Y \rangle_{\mathrm{bil}}^2) = -2 < 0`$, so naive bilinear Cauchy–Schwarz **fails**.

### 2.4. Resolution of Open Problem 29 (Parseval's Identity, Plancherel, and Bessel)

**Theorem (`bessel_identity`, `bessel_inequality`, `bessel_eq_iff`, `plancherel_identity`, `parseval_identity`, `parseval_identity_bil`, `open_problem_29_resolution`):** For every ordered integral domain $`F`$, every $`n \ge 1`$, every dimension $`d`$, and every $`F_n(I)`$-orthonormal family $`E = \{E_1, \dots, E_m\}`$:
1. **Bessel's Identity & Inequality:** Letting $`R := X - \sum_{p=1}^m \langle X, E_p \rangle_* E_p`$,
   $$`\langle X, X \rangle_* - \sum_{p=1}^m \langle X, E_p \rangle_* \langle X, E_p \rangle_*^* = \langle R, R \rangle_* \in \mathcal{P}_n(F),`$$
   with equality if and only if $`X = \sum_{p=1}^m \langle X, E_p \rangle_* E_p`$.
2. **Plancherel's & Parseval's Identities:** Whenever $`E`$ spans $`V_n(I)`$ (in particular, for every orthonormal basis such as the standard basis),
   $$`\langle X, Y \rangle_* = \sum_{p=1}^m \langle X, E_p \rangle_* \langle Y, E_p \rangle_*^*, \qquad \langle X, X \rangle_* = \sum_{p=1}^m \langle X, E_p \rangle_* \langle X, E_p \rangle_*^*.`$$
3. **Bilinear Parseval Contrast:** Algebraic Parseval's identity $`\langle X, X \rangle_{\mathrm{bil}} = \sum_{p=1}^m \langle X, E_p \rangle_{\mathrm{bil}}^2`$ still holds for all $`n \ge 1`$ under the naive bilinear pairing, revealing the exact structural separation between purely algebraic identities (Parseval) and order-theoretic inequalities (positivity, Bessel, Cauchy–Schwarz).

---

## 3. Formal Verification & Axiom Audit

- **Lean 4 file:** `NeutrosophicInnerProduct.lean` (`leanprover/lean4:v4.36.0`, `Init`-only, zero external imports, 0 errors, 0 warnings).
- **Verified Axioms (`#print axioms`):**
  - `NeutrosophicInnerProduct.open_problem_25_resolution`: `[propext, Quot.sound]`
  - `NeutrosophicInnerProduct.open_problem_28_resolution`: `[propext, Quot.sound]`
  - `NeutrosophicInnerProduct.open_problem_29_resolution`: `[propext, Quot.sound]`
- **Independent Python Verification:** `verify_all.py` passes all static audits, Lean compilation/axiom checks, and exact rational tests for $`n = 1, \dots, 7`$ and $`d = 1, \dots, 4`$.
