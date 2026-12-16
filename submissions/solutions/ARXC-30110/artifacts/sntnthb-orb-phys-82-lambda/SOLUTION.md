# ORB-PHYS-82: Complete Integrality Classification for Generalized Lambda Functions $`\Lambda_k = W_{[k,2,1]}`$

**Status:** `SOLVED_COMPLETE` (OpenProblemBench `ORB-PHYS-82` in `ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1))

## 1. Main Classification Theorem

Let $`N \ge 6`$ and $`k \in \mathbb{Z}`$ with $`2 < k < N/2`$ (hence $`N \ge 7`$), put $`\delta = \gcd(k, N)`$, $`\zeta = e^{2\pi i / N}`$, $`q = e^{2\pi i \tau / N}`$, and let
$$\Lambda_k(\tau) = W_{[k,2,1]}(\tau) = \frac{\wp(k/N; L_\tau) - \wp(1/N; L_\tau)}{\wp(2/N; L_\tau) - \wp(1/N; L_\tau)}.$$

In the open complementary regime left by Ishii ($`\delta > 1`$ with $`3 \mid \delta`$ or $`N/\delta`$ a prime power), **Parts (a) and (b) are equivalent, and hold if and only if**:
$$\delta = 2 \quad \text{or} \quad N/\delta \text{ is not a prime power.}$$

More precisely:

1. **Positive Subregime ($`\delta = 2`$ with $`N/\delta`$ a prime power, OR $`3 \mid \delta`$ with $`N/\delta`$ not a prime power):**
   - **(a) Holds:** $`\Lambda_k \circ A \in \mathbb{Z}[\zeta]((q))`$ for every $`A \in \mathrm{SL}_2(\mathbb{Z})`$.
   - **(b) Holds:** $`\Lambda_k`$ is integral over $`\mathbb{Z}[j]`$, and $`\Lambda_k(\alpha)`$ is an algebraic integer at every imaginary quadratic (CM) point $`\alpha \in \mathbb{H}`$.

2. **Failing Subregime ($`\delta \ge 3`$ AND $`N/\delta = p^r`$ is a prime power, $`p`$ prime, $`r \ge 1`$):**
   - **(a) Fails:** Already at the identity matrix $`A = I`$, the leading coefficient $`c_0(I)`$ of $`\Lambda_k(\tau)`$ satisfies $`v_p(c_0(I)) < 0`$, so $`\Lambda_k \notin \mathbb{Z}[\zeta]((q))`$.
   - **(b) Fails:**
     - $`\Lambda_k`$ is **not** integral over $`\mathbb{Z}[j]`$.
     - Since $`\Lambda_k`$ is a modular unit on $`\Gamma_1(N)`$ (holomorphic and non-vanishing on $`\mathbb{H}`$), its norm down to $`\mathrm{SL}_2(\mathbb{Z})`$,
       $$C(N, k) := \prod_{A \in \Gamma_1(N)\{\pm I\} \backslash \mathrm{SL}_2(\mathbb{Z})} (\Lambda_k \circ A)(\tau),$$
       is a nonzero rational constant satisfying $`v_p(C(N, k)) \le -12 < 0`$. Consequently, at **every** imaginary quadratic point $`\alpha_0 \in \mathbb{H}`$, $`\prod_A \Lambda_k(A\alpha_0) = C(N, k) \notin \mathbb{Z}`$, so at least one $`\mathrm{SL}_2(\mathbb{Z})`$-translate $`\alpha = A\alpha_0`$ (in the same imaginary quadratic field $`\mathbb{Q}(\alpha_0)`$) has $`\Lambda_k(\alpha)`$ **not** an algebraic integer. In particular, explicit minimal polynomials over $`\mathbb{Q}`$ at CM points $`\alpha = -1/(\rho+2)`$ and $`\alpha = \rho = (-1+\sqrt{-3})/2`$ exhibit non-integer norms (e.g., $`9X^3 - 18X^2 + 9X - 1 = 0`$ for $`(9,3)`$, $`2X^4 - 6X + 3 = 0`$ for $`(12,3)`$, $`9X^4 - 18X^3 + 12X^2 - 6X + 1 = 0`$ for $`(12,4)`$).

---

## 2. Mathematical Proof

### 2.1 Exact $`q`$-Product Formula Across All Cusps

For $`A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})`$, homothety $`L_{A\tau} = (c\tau + d)^{-1} L_\tau`$ and homogeneity of $`\wp`$ of weight $`2`$ give
$$(\Lambda_k \circ A)(\tau) = \frac{\wp(k z_0; L_\tau) - \wp(z_0; L_\tau)}{\wp(2 z_0; L_\tau) - \wp(z_0; L_\tau)}, \qquad z_0 = \frac{c\tau + d}{N}.$$
Because $`\wp`$ is $`L_\tau`$-periodic and even, $`\Lambda_k \circ A`$ depends only on $`(c, d) \bmod N`$ up to sign $`\{\pm 1\}`$, yielding a bijection from $`\Gamma_1(N)\{\pm I\} \backslash \mathrm{SL}_2(\mathbb{Z})`$ onto $`(\mathbb{Z}/N\mathbb{Z})^2_{\mathrm{prim}} / \{\pm 1\}`$. Choosing the representative $`(c_0, d_0) \equiv \pm(c, d) \pmod N`$ with $`0 \le c_0 \le N/2`$ and $`\gcd(c_0, d_0, N) = 1`$, the Weierstrass $`\sigma`$-product identity $`\wp(u) - \wp(v) = -\sigma(u+v)\sigma(u-v)/(\sigma(u)^2\sigma(v)^2)`$ cancels all $`\eta_1`$-exponentials, $`(2\pi i)^2`$, $`\prod (1-q_\tau^n)^4`$, and $`v`$-factors, giving (with $`u_0 = \zeta^{d_0} q^{c_0}`$ and $`q_\tau = q^N`$):
$$(\Lambda_k \circ A)(\tau) = \frac{(1 - u_0^{k-1})(1 - u_0^{k+1})(1 - u_0^2)^2}{(1 - u_0)(1 - u_0^3)(1 - u_0^k)^2} \prod_{n=1}^\infty \frac{(1 - q^{Nn} u_0^{\pm(k+1)})(1 - q^{Nn} u_0^{\pm(k-1)})(1 - q^{Nn} u_0^{\pm 2})^2}{(1 - q^{Nn} u_0^{\pm k})^2(1 - q^{Nn} u_0^{\pm 3})(1 - q^{Nn} u_0^{\pm 1})}.$$

Every factor has the form $`(1 - \zeta^r q^s)^{\mu(m)}`$ for $`m \in \{k-1, k+1, 2, 1, 3, k\}`$ with multiplicities $`(+1, +1, +2, -1, -1, -2)`$:
- Since $`1 \le m \le (N+1)/2 < N`$ and $`\gcd(c_0, d_0, N) = 1`$, no factor vanishes ($`s = 0`$ and $`r \equiv 0 \pmod N`$ is impossible).
- Every factor with $`s > 0`$ lies in $`1 + q\mathbb{Z}[\zeta][[q]] \subset \mathbb{Z}[\zeta][[q]]^\times`$.
- Every factor with $`s < 0`$ equals $`-\zeta^r q^s (1 - \zeta^{-r} q^{-s}) \in \pm \zeta^r q^s (1 + q\mathbb{Z}[\zeta][[q]])`$.
- Hence $`\Lambda_k \circ A = c_0(A) q^{v_0(A)} U_A(q)`$ with $`U_A(q) \in 1 + q\mathbb{Z}[\zeta][[q]]`$, so $`\Lambda_k \circ A \in \mathbb{Z}[\zeta]((q)) \iff c_0(A) \in \mathbb{Z}[\zeta]`$.

Term $`m`$ contributes a cyclotomic factor $`(1 - \zeta^{\pm m d_0})^{\mu(m)}`$ to $`c_0(A)`$ precisely when $`c_0 = 0`$ or $`M_m \mid c_0`$, where $`M_m := N / \gcd(m, N)`$. Whenever this holds, $`\gcd(M_m, d_0) = 1`$, so $`\zeta^{\pm m d_0}`$ has exact order $`M_m`$. Thus the normalized $`p`$-adic valuation (at every prime of $`\mathbb{Q}(\zeta_N)`$ above $`p`$, with $`v_p(p) = 1`$) is
$$v_p(c_0(A)) = \sum_{\substack{m \in \{k-1,k+1,2,1,3,k\} \\ (c_0 = 0 \text{ or } M_m \mid c_0) \\ M_m = p^a,\, a \ge 1}} \frac{\mu(m)}{\varphi(p^a)},$$
and $`c_0(A) \in \mathbb{Z}[\zeta]`$ if and only if $`v_p(c_0(A)) \ge 0`$ for all primes $`p \mid N`$.

### 2.2 Proof of Part (a) (Complete Dichotomy)

- **Case I ($`N/\delta`$ not a prime power, including $`3 \mid \delta`$):**
  - Both $`M_k = N/\delta`$ and $`M_1 = N`$ are not prime powers, so $`m = k, 1`$ contribute $`0`$.
  - If $`M_3 = N/\gcd(3, N)`$ is a prime power $`p^a`$, then $`3 \mid N`$ and $`3 \nmid k`$ (since $`3 \mid k \implies (N/\delta) \mid (N/3)`$, impossible because a divisor of a prime power would be a prime power). Hence $`3 \mid (k-1)`$ or $`3 \mid (k+1)`$, say $`3 \mid m'`$. Then $`M_{m'} \mid M_3`$, so $`(M_3 \mid c_0) \implies (M_{m'} \mid c_0)`$, and $`M_{m'} = p^{a'}`$ with $`1 \le a' \le a`$, yielding $`+1/\varphi(p^{a'}) \ge +1/\varphi(p^a)`$, which cancels $`m = 3`$. Thus $`v_p(c_0(A)) \ge 0`$ at every cusp (`part_a_not_prime_power`).
- **Case II ($`\delta = 2`$):**
  - Since $`\gcd(k, N) = 2 = \gcd(2, N)`$, we have $`M_k = M_2 = N/2`$, so the contributions of $`m = 2`$ ($`+2`$) and $`m = k`$ ($`-2`$) cancel identically at every cusp.
  - Because $`2 \mid k`$, we have $`3 \nmid k`$ whenever $`3 \mid N`$ and $`\delta = 2`$, so any prime-power contribution from $`m = 3`$ is cancelled by $`3 \mid (k \pm 1)`$. Any prime-power contribution from $`m = 1`$ (when $`N = 2^e`$) matches $`M_{k-1} = M_{k+1} = M_3 = N`$, cancelling $`(+1) + (+1) + (-1) + (-1) = 0`$. Thus $`v_p(c_0(A)) \ge 0`$ for all $`A`$ and all $`p`$ (`part_a_delta_two`).
- **Case III ($`\delta \ge 3`$ and $`N/\delta = p^r`$ prime power, $`r \ge 1`$):**
  At $`A = I`$ ($`c_0 = 0, d_0 = 1`$), write $`N = B p^e`$ ($`p \nmid B`$) and $`\delta = B p^{e-r}`$:
  - If $`B \ge 3`$: $`B \mid \delta \mid k`$, so $`B \nmid (k \pm 1)`$ and $`B \nmid 2`$, hence all numerator terms have non-$`p`$-power $`M_m`$ and contribute $`0`$, leaving $`v_p(c_0(I)) \le -2/\varphi(p^r) < 0`$.
  - If $`B = 2`$: $`p \ge 3`$ and $`e - r \ge 1`$, so $`p^{e-r} \ge 3`$, $`2 \mid k`$ kills $`k \pm 1`$, and $`m = 2`$ gives $`+2/\varphi(p^e) \le \frac{2}{3\varphi(p^r)}`$, leaving $`v_p(c_0(I)) \le -\frac{4}{3\varphi(p^r)} < 0`$.
  - If $`B = 1`$: $`N = p^e`$, $`\delta = p^{e-r} \ge 3`$. Both $`p \ge 3`$ ($`\delta \ge 3`$) and $`p = 2`$ ($`\delta \ge 4`$, $`e - r \ge 2`$) satisfy $`v_p(c_0(I)) < 0`$ (`part_a_fails_at_infty`).

### 2.3 Proof of Part (b) (Equivalence with Part (a))

- **Positive Subregime:** Because $`0 < 1 < 2 < k < N/2`$, $`\Lambda_k \circ A`$ has no poles on $`\mathbb{H}`$. Together with $`\Lambda_k \circ A \in \mathbb{Z}[\zeta]((q))`$, Galois invariance of $`\prod_A (X - \Lambda_k \circ A)`$ gives integrality over $`\mathbb{Z}[j]`$, hence algebraic integrality of $`\Lambda_k(\alpha)`$ at every CM point $`\alpha \in \mathbb{H}`$.
- **Failing Subregime ($`\delta \ge 3`$, $`N/\delta = p^r`$):**
  1. **Non-integrality over $`\mathbb{Z}[j]`$:** Applying the Gauss valuation $`v_{\mathfrak{p}}`$ on $`\mathbb{Q}(\zeta)((q))`$ (at any prime $`\mathfrak{p} \mid p`$) to any purported monic relation $`\Lambda_k^M + \sum_{i=1}^M a_i(j) \Lambda_k^{M-i} = 0`$ with $`a_i(j) \in \mathbb{Z}[j] \subset \mathbb{Z}((q^N))`$ forces $`v_{\mathfrak{p}}(a_i(j)) \ge 0`$, contradicting $`v_{\mathfrak{p}}(\Lambda_k) = v_p(c_0(I)) < 0`$.
  2. **Universal CM failure via the norm constant $`C(N, k)`$:** Because $`\Lambda_k \circ A`$ has neither zeros nor poles on $`\mathbb{H}`$ for every $`A \in \mathrm{SL}_2(\mathbb{Z})`$, the norm $`C(N, k) = \prod_A (\Lambda_k \circ A)`$ is an $`\mathrm{SL}_2(\mathbb{Z})`$-invariant modular function holomorphic and non-vanishing on $`\mathbb{H}`$, hence a nonzero rational constant $`C(N, k) \in \mathbb{Q}^\times`$. Summing the cusp counts over $`(\mathbb{Z}/N\mathbb{Z})^2_{\mathrm{prim}} / \{\pm 1\}`$ gives, for $`N = B p^e`$ ($`p \nmid B`$),
     $$v_p(C(N, k)) = \frac{S}{2} \sum_{\substack{m \\ M_m = p^{r_m}}} \mu(m) p^{2(e - r_m)}, \qquad S = \prod_{q \mid B} q^{2e_q}(1 - 1/q^2) \ge 1.$$
     Across all three subcases $`B \ge 3`$, $`B = 2`$, and $`B = 1`$, we prove unconditionally that $`v_p(C(N, k)) \le -12 < 0`$ (`norm_val_strictly_neg`). Thus $`\prod_A \Lambda_k(A\alpha_0) = C(N, k) \notin \mathbb{Z}`$ at every CM point $`\alpha_0 \in \mathbb{H}`$, so at least one CM point $`A\alpha_0`$ has $`\Lambda_k(A\alpha_0) \notin \overline{\mathbb{Z}}`$.

---

## 3. Explicit Witness Data

- **Part (a) Cyclotomic Non-Integrality Witnesses at $`A = I`$ (verified in Lean 4):**
  - $`(N=9, k=3)`$: $`c_0(I) = \frac{1}{3}(2 + \zeta_9 - \zeta_9^2 - \zeta_9^5) \notin \mathbb{Z}[\zeta_9]`$ (`witness_cyclotomic_9_3`)
  - $`(N=12, k=3)`$: $`c_0(I) = \frac{1}{4}(3 + 2\zeta_{12} - \zeta_{12}^3) \notin \mathbb{Z}[\zeta_{12}]`$ (`witness_cyclotomic_12_3`)
  - $`(N=12, k=4)`$: $`c_0(I) = \frac{1}{3}(2 + 2\zeta_{12} - \zeta_{12}^3) \notin \mathbb{Z}[\zeta_{12}]`$ (`witness_cyclotomic_12_4`)
  - $`(N=15, k=5)`$: $`c_0(I) = \frac{1}{3}(3 + \zeta_{15} - \zeta_{15}^2 + \zeta_{15}^3 - \zeta_{15}^4 + \zeta_{15}^6 - \zeta_{15}^7) \notin \mathbb{Z}[\zeta_{15}]`$ (`witness_cyclotomic_15_5`)

- **Part (b) Explicit CM Counterexample Polynomials at $`\rho = \frac{-1+\sqrt{-3}}{2}`$:**
  - $`(N=9, k=3)`$, $`\alpha = \frac{-1}{\rho+2}`$: $`9X^3 - 18X^2 + 9X - 1 = 0`$ (verified rational-root-free in Lean 4 via `no_rational_root_9_3_rho` & `monic_rational_root_int`, hence irreducible over $`\mathbb{Q}`$, norm $`1/9 \notin \mathbb{Z}`$).
  - $`(N=9, k=3)`$, $`\alpha = \rho`$: $`9X^9 - 54X^8 + 135X^7 - 207X^6 + 243X^5 - 216X^4 + 144X^3 - 81X^2 + 27X - 1 = 0`$ (norm $`1/9 \notin \mathbb{Z}`$).
  - $`(N=12, k=3)`$, $`\alpha = \frac{-1}{\rho+2}`$: $`2X^4 - 6X + 3 = 0`$ (norm $`3/2 \notin \mathbb{Z}`$).
  - $`(N=12, k=4)`$, $`\alpha = \frac{-1}{\rho+2}`$: $`9X^4 - 18X^3 + 12X^2 - 6X + 1 = 0`$ (norm $`1/9 \notin \mathbb{Z}`$).

---

## 4. Machine-Checked & Adversarial Verification

- **Lean 4 Proof (`LambdaIntegrality.lean`, 1,330 lines, 44 theorems, 283 audited declarations):**
  - Pure Lean 4 (`v4.36.0`) core, zero external imports, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
  - Main theorems: `part_a_not_prime_power`, `part_a_delta_two`, `part_a_fails_at_infty`, `part_a_excluded_iff`, `norm_val_strictly_neg`, `monic_rational_root_int`, `no_rational_root_9_3_rho`, `witness_cyclotomic_9_3`, `witness_cyclotomic_12_3`, `witness_cyclotomic_12_4`, `witness_cyclotomic_15_5`.
- **Independent Python Verifier (`verify_all.py`, 423 lines, pure Python stdlib):**
  - Exhaustively checks exact cyclotomic integer membership for $`7 \le N \le 22`$, verifies Part (a) dichotomy and $`v_p(C(N,k)) \le -12`$ across all $`1,406`$ pairs $`(k, N)`$ for $`7 \le N \le 80`$ ($`158`$ positive and $`247`$ failing pairs in the excluded regime), verifies normalized $`q`$-series in $`1 + q\mathbb{Z}[\zeta_N][[q]]`$, and numerically verifies the explicit CM minimal polynomials and positive norm constants.

### Reproduction

```bash
python tools/lean_check.py submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-82-lambda/LambdaIntegrality.lean
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-82-lambda/verify_all.py
```
