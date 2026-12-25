# Partial Resolution of Open Question 6 of Bénéteau–Centner (`FORM-20202`): Boundary Convergence of Optimal Polynomial Approximants in Weighted Hardy Spaces

---

## 1. Exact Target, Verbatim Statement, and Primary Source

- **Catalog ID:** `FORM-20202` (`unsolvedscience.org` / `Okidoki9903/unsolved-science`, Mathematics — Analysis & PDEs; umbrella entry for the 2021 Bénéteau–Centner survey — this submission specifically addresses **Open Question 6**)
- **Primary Source:** Catherine Bénéteau and Raymond Centner, *"A survey of optimal polynomial approximants, applications to digital filter design, and related open problems"*, *Complex Analysis and its Synergies* **7** (2021), Article 16, DOI [`10.1007/s40627-021-00068-x`](https://doi.org/10.1007/s40627-021-00068-x), arXiv:[`2102.01725`](https://arxiv.org/abs/2102.01725) (19 citations on OpenAlex / 18 on Semantic Scholar).
- **Exact Target Problem:** **Open Question 6** (`\label{convergence_pols}`, Section 5.2, *"Pointwise convergence"*).

### Standing Setting (Bénéteau–Centner, Section 1, verbatim)

Let $\mathcal{W}$ denote the class of positive weight sequences $\omega = \{\omega_k\}_{k \in \mathbb{N}}$ ($\mathbb{N} = \{0, 1, 2, \dots\}$) satisfying
$$\omega_0 = 1, \qquad \omega_k > 0 \quad (\forall k \in \mathbb{N}), \qquad \lim_{k \to \infty} \frac{\omega_k}{\omega_{k+1}} = 1.$$
The **weighted Hardy space** $H^2_\omega$ is the Hilbert space of analytic functions $g(z) = \sum_{k=0}^\infty a_k z^k$ on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ with norm and inner product
$$\|g\|_\omega^2 = \sum_{k=0}^\infty |a_k|^2 \omega_k < \infty, \qquad \langle g, h \rangle_\omega = \sum_{k=0}^\infty a_k \overline{b_k} \, \omega_k.$$
For $\omega_k = (k+1)^\alpha$ ($\alpha \in \mathbb{R}$), $H^2_\omega = \mathcal{D}_\alpha$ is the scale of Dirichlet-type spaces, including the Hardy space $H^2 = \mathcal{D}_0$, the classical Dirichlet space $\mathcal{D} = \mathcal{D}_1$, and the Bergman space $A^2 = \mathcal{D}_{-1}$.

Given $f \in H^2_\omega \setminus \{0\}$ and $n \in \mathbb{N}$, the **$n$-th optimal polynomial approximant (OPA)** of $1/f$ in $H^2_\omega$ is the unique polynomial $q_n \in \mathcal{P}_n$ (polynomials of degree at most $n$) minimizing $\|p f - 1\|_\omega$ over $p \in \mathcal{P}_n$; equivalently, $q_n f$ is the orthogonal projection of $1$ onto $f \cdot \mathcal{P}_n$ in $H^2_\omega$.

### Verbatim Statement of Open Question 6 (`\label{convergence_pols}`)

> **Open Question 6** (Bénéteau–Centner 2021, Section 5.2): *Suppose $f$ is a polynomial with zeros $Z(f)$ in the complement of $\mathbb{D}$ and let $q_n$ be the $n$-th opa of $1/f$ in $H^2_\omega$. For which weights $\{\omega_k\}_{k \in \mathbb{N}}$ is it true that $1 - q_n f$ converges to $0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$?*

---

## 2. Seven-Layer Prior-Art Clearance Audit

| Layer | Check Performed | Result & Evidence |
| :--- | :--- | :--- |
| **1. Local Git Branches & Submissions** | Inspected all local/remote branches in `D:\conjectures_tmp\unsolved-science-fork` and `C:\Users\s6lem\.t3\projects\conjectures`, plus `submissions/solutions/FORM-20202/`. | Zero branches touch `FORM-20202`. Only one local file exists in `submissions/solutions/FORM-20202/`: `jakeybakeypants-spec-audit-form-20202-exact-norm-substitution.json` (`contribution_type: "spec_audit"`, noting the catalog entry omitted the norm). Zero solution submissions. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | Queried all 3,570 PRs via `gh api` AND searched PR titles/bodies via `gh api search/issues?q=repo:Okidoki9903/unsolved-science+FORM-20202`, inspecting PR file patches. | Exactly 3 PRs mention `FORM-20202`: PR `#3527` (`spec_audit` umbrella), PR `#3084` (`spec_audit` umbrella, closed), and PR `#1803` (umbrella batch whose `FORM-20202` entry is a `spec_audit` by `davegoldblatt` isolating Open Question 4 / Weak Shanks Conjecture). **Zero** PRs address Open Question 6 (`\label{convergence_pols}`). |
| **3. Verbatim Primary Source** | Fetched complete arXiv TeX sources of both Bénéteau–Centner (`arXiv:2102.01725`) and the foundational paper Bénéteau–Manolaki–Seco (`arXiv:1901.00694v2`, *Constr. Approx.* **54** (2021), 157–183). | Verified exact standing assumptions $\omega_0 = 1$, $\omega_k > 0$, $\omega_k / \omega_{k+1} \to 1$, exact numbering (Open Question 6, `\label{convergence_pols}`), and every theorem already proved in `1901.00694v2`. |
| **4. Literature Search (2020–2026)** | Queried Semantic Scholar (all 18 citing papers of Bénéteau–Centner 2021), arXiv API, and web search for 2020–2026 literature on boundary convergence of OPAs and `1 - q_n f`. | Key prior progress: **Acuaviva–Seco** (`arXiv:2110.06788`, *Anal. Math. Phys.* 2022, Thms. 1.2–1.3) proved bounded Wiener norm and uniform convergence on compacta of $\overline{\mathbb{D}} \setminus Z(f)$ for **simple-zero** polynomials (boundary + outer) under monotone weights satisfying $\omega_n/\omega_{n-\sqrt{n}} \to 1$ and $\sum \omega_k^{-1} = \infty$. Other citing works address Weak Shanks Conjecture (`2405.16943`, `2405.02405`, `2508.15938`, `2609.37180`), $H^p / \ell^p_A$ OPAs (`2112.14002`, `2305.16068`, `2310.16010`, `2511.08000`), cyclicity preservation (`2205.04303`), and bidisk zeros (`2611.26723`). None resolves arbitrary multiplicities, non-monotone weights, stretched-exponential phase transitions, or asymptotically isometric instability. |
| **5. DataCite Zenodo Check** | Queried `https://api.datacite.org/dois?prefix=10.5281&query=...` for `"FORM-20202"`, `"optimal polynomial approximants"`, and `"Beneteau Centner"`. | Zero relevant deposits (`Beneteau Centner`: 0 hits; `FORM-20202` and `optimal polynomial approximants`: 0 matching OPA/convergence papers). |
| **6. Separation of Prior Work vs. New Results** | Direct comparison with Fricain–Mashreghi–Seco (2014), Bénéteau–Manolaki–Seco (2021, *Constr. Approx.*), and Acuaviva–Seco (2022, *Anal. Math. Phys.*, `arXiv:2110.06788`). | **Prior work:** Fricain–Mashreghi–Seco (2014) established necessity of $\sum \omega_k^{-1} = \infty$ for cyclicity of $1 - z$ in $H^2_\omega$ (used in `(c) => (d)` of Theorem 1). BMS (2021) proved boundary convergence for simple zeros in $H^2$, $A^2$, and on $\mathbb{T}$ for monotone doubling weights with $\sum \omega_k^{-1} = \infty$, leaving higher multiplicities in $\mathcal{D}_\alpha$ open. Acuaviva–Seco (2022, Thms. 1.2–1.3) extended simple-zero boundary convergence and Wiener-norm boundedness to monotone weights with $\omega_n / \omega_{n - \sqrt{n}} \to 1$ and $\sum \omega_k^{-1} = \infty$. **New here:** (i) Theorem 1 drops both monotonicity and the $\sqrt{n}$-ratio condition, giving the complete simple-zero iff across **all** $\omega \in \mathcal{W}$; (ii) Theorems 2–3 resolve **arbitrary zero multiplicities** for all non-decreasing and all doubling weights (including all $\mathcal{D}_\alpha$, $\alpha \le 1$); (iii) Theorem 4 discovers the sharp $\beta = 1/m$ phase transition for $\omega_k = e^{-k^\beta}$ and universal convergence for $\omega_k = e^{-(\log(k+1))^A}$; (iv) Theorem 5 proves asymptotically isometric instability for $m \ge 2$. **Still open:** a full characterization for multiple zeros across arbitrary non-doubling weights in $\mathcal{W}$. |
| **7. Verification** | Verified every sign, conjugate, error term, Lagrange interpolation constant, outer-zero basis, and global perturbation interval; cross-checked all 5 theorems computationally in `verify.py` (exact `Fraction` arithmetic + multi-scale asymptotics). | Independently cross-model audited; `python -O -W error verify.py` prints `ALL CHECKS PASSED`. |

---

## 3. Summary of Main Results

Throughout, let $\omega \in \mathcal{W}$ ($\omega_0 = 1$, $\omega_k > 0$, $\omega_k / \omega_{k+1} \to 1$), and set
$$v_k := \frac{1}{\omega_k}, \qquad S_N := \sum_{k=0}^N v_k, \qquad \nu_N := \sum_{k=0}^N v_k \delta_k.$$
For a polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$, denote $r_n(z) := 1 - q_n(z) f(z)$. The Wiener-algebra norm of a polynomial $p(z) = \sum c_k z^k$ is $\|p\|_{A(\mathbb{T})} := \sum |c_k|$.

For $m \ge 1$ and $N \ge m$, let $K_{m-1}^{\nu_N}(x, y)$ denote the reproducing kernel of $\mathcal{P}_{m-1}$ in $L^2(\nu_N)$, and define the **Christoffel–total-mass ratio**
$$\Lambda_{N, m}(\omega) := \sqrt{S_N \cdot K_{m-1}^{\nu_N}(0, 0)} = \left( \frac{\sum_{k=0}^N \omega_k^{-1}}{\inf_{\deg Q \le m - 1,\; Q(0) = 1} \sum_{k=0}^N \omega_k^{-1} |Q(k)|^2} \right)^{1/2} \ge 1.$$

| Regime / Weight Class ($\omega \in \mathcal{W}$) | Polynomial Class ($Z(f) \subset \mathbb{C} \setminus \mathbb{D}$) | Exact Condition for $1 - q_n f \to 0$ Uniformly on Compacta of $\overline{\mathbb{D}} \setminus Z(f)$ | Reference |
| :--- | :--- | :--- | :--- |
| **All $\omega \in \mathcal{W}$** | Pure outer zeros ($Z(f) \subset \mathbb{C} \setminus \overline{\mathbb{D}}$, arbitrary mult.) | **Always holds** (exponentially fast on all of $\overline{\mathbb{D}}$) | Thm. 1 (Rem.) |
| **All $\omega \in \mathcal{W}$** | All **simple-zero** polynomials | **If and only if** $\sum_{k=0}^\infty \omega_k^{-1} = \infty$ | **Theorem 1** |
| **All $\omega \in \mathcal{W}$** with $\sup_N \Lambda_{N, m}(\omega) < \infty$ | Boundary multiplicities $\le m$, arbitrary outer zeros | **Always holds** (with $\sup_n \|1 - q_n f\|_{A(\mathbb{T})} < \infty$); invariant under $c \omega_k \le \tilde{\omega}_k \le C \omega_k$ | **Theorem 2** |
| **All non-decreasing** OR **all doubling** $\omega \in \mathcal{W}$ (incl. all $\mathcal{D}_\alpha$, $\alpha \in \mathbb{R}$) | **All** polynomials (arbitrary multiplicities) | **If and only if** $\sum_{k=0}^\infty \omega_k^{-1} = \infty$ (for $\mathcal{D}_\alpha$: **iff $\alpha \le 1$**) | **Theorem 3** |
| **Stretched-exponential** $\omega_k = e^{-k^\beta}$ ($0 < \beta < 1$) | Boundary multiplicities $\le m$, arbitrary outer zeros | **If and only if** $\beta < 1/m$; oscillates to $\frac{1}{m^m (m-1)! |z-1|} > 0$ at $\beta = 1/m$; **blows up** like $n^{m\beta - 1} \to \infty$ for $\beta > 1/m$ | **Theorem 4(a)–(b)** |
| **Sub-stretched-exponential** $\omega_k = e^{-(\log(k+1))^A}$ ($A > 1$) | **All** polynomials (arbitrary multiplicities) | **Always holds** at rate $O((\log n)^{m(A-1)} / n)$, despite $\Lambda_{N, m} \to \infty$ and $\|R_{N, m}\|_{A(\mathbb{T})} \to \infty$ for $m \ge 2$ | **Theorem 4(c)** |
| **Asymptotically equivalent** $\tilde{\omega}_k / e^{-(\log(k+1))^2} \to 1$ | $f(z) = (1 - z)^2$ | **Fails catastrophically:** explicit $\tilde{\omega} \in \mathcal{W}$ with $\tilde{\omega}_k / \omega_k^{(0)} \to 1$ has $\limsup_{n\to\infty} |1 - \tilde{q}_n(-1)(1 - (-1))^2| = +\infty$ | **Theorem 5** |

---

## 4. Reproducing-Kernel Representation and Outer-Zero Decoupling

### Proposition 4.1 (Euler-Operator Gram Representation)
Let $f$ be a polynomial of degree $d \ge 1$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$. Write its distinct zeros on $\mathbb{T} = \partial \mathbb{D}$ as $\zeta_1, \dots, \zeta_r \in \mathbb{T}$ with multiplicities $m_1, \dots, m_r \ge 1$, and its distinct zeros in $\mathbb{C} \setminus \overline{\mathbb{D}}$ as $\alpha_1, \dots, \alpha_s$ ($|\alpha_b| > 1$) with multiplicities $p_1, \dots, p_s \ge 1$, so $d = \sum_{a=1}^r m_a + \sum_{b=1}^s p_b$. Let $n \ge 0$ and $N := n + d$.

Let $\{\pi_{N, 0}, \dots, \pi_{N, m_{\max}-1}\}$ (where $m_{\max} = \max_a m_a$, or $0$ if $r = 0$) be the real orthonormal polynomials of degrees $0, 1, \dots, m_{\max} - 1$ in $L^2(\nu_N)$ (with positive leading coefficients). Define the $d$ elements of $\mathcal{P}_N$:
$$e_{a, j}^{(N)}(z) := \sum_{k=0}^N \pi_{N, j}(k) v_k (\overline{\zeta_a} z)^k \qquad (1 \le a \le r,\; 0 \le j \le m_a - 1),$$
$$\tilde{\Psi}_{b, j}^{(N)}(z) := \frac{1}{\sqrt{v_N} \, \overline{\alpha_b}^N} \sum_{k=0}^N (N - k)^j v_k (\overline{\alpha_b} z)^k \qquad (1 \le b \le s,\; 0 \le j \le p_b - 1).$$
Then these $d$ polynomials form a basis of $(f \cdot \mathcal{P}_n)^\perp$ inside $(\mathcal{P}_N, \langle \cdot, \cdot \rangle_\omega)$, and the unique residual $r_n = 1 - q_n f \in (f \cdot \mathcal{P}_n)^\perp$ is given by
$$r_n(z) = \sum_{a=1}^r \sum_{j=0}^{m_a - 1} \tilde{\lambda}_{a, j} e_{a, j}^{(N)}(z) + \sum_{b=1}^s \sum_{j=0}^{p_b - 1} \tilde{\mu}_{b, j} \tilde{\Psi}_{b, j}^{(N)}(z),$$
where the coefficient vector $(\tilde{\lambda}, \tilde{\mu}) \in \mathbb{C}^d$ is the unique solution of the Hermitian positive-definite linear system $\widetilde{G}_N (\tilde{\lambda}, \tilde{\mu})^T = \tilde{\mathbf{b}}_N$ with entries
$$\widetilde{G}_N[\phi_p, \phi_q] = \langle \phi_q, \phi_p \rangle_\omega, \qquad \tilde{b}_{a, j} = \pi_{N, j}(0), \qquad \tilde{b}_{b, j} = \frac{N^j}{\sqrt{v_N} \, \alpha_b^N}.$$

**Proof.** Since $r_n = 1 - q_n f$ minimizes $\|r\|_\omega$ over the affine space $(1 + f \cdot \mathcal{P}_n) \subset \mathcal{P}_N$, it is the unique element of $(f \cdot \mathcal{P}_n)^\perp \subset \mathcal{P}_N$ satisfying $r_n - 1 \in f \cdot \mathcal{P}_n$. Because $0 \notin Z(f)$, the Euler differential operator $\theta := z \frac{d}{dz}$ satisfies $\theta^j g(z_0) = \sum_{\ell=1}^j S(j, \ell) z_0^\ell g^{(\ell)}(z_0)$ ($j \ge 1$, where $S(j, \ell)$ are the Stirling numbers of the second kind with $S(j, j) = 1$). This lower-triangular transformation is invertible at every $z_0 \neq 0$, so $r - 1$ is divisible by $f$ if and only if
$$r(z_0) = 1 \quad \text{and} \quad (\theta^j r)(z_0) = 0 \quad \text{for } 1 \le j \le \mathrm{mult}_{z_0}(f) - 1, \quad \forall z_0 \in Z(f).$$
For any polynomial $Q(k) = \sum_{j=0}^{m-1} c_j k^j$ and any $r(z) = \sum_{k=0}^N \widehat{r}(k) z^k \in \mathcal{P}_N$, we have
$$\sum_{k=0}^N Q(k) \widehat{r}(k) z_0^k = \sum_{j=0}^{m-1} c_j (\theta^j r)(z_0),$$
which equals $Q(0)$ whenever $r - 1$ vanishes to order $m$ at $z_0$. Since $v_k \omega_k = 1$ and $\pi_{N, j}$ has real coefficients,
$$\langle r, e_{a, j}^{(N)} \rangle_\omega = \sum_{k=0}^N \widehat{r}(k) \pi_{N, j}(k) v_k \zeta_a^k \omega_k = \sum_{k=0}^N \pi_{N, j}(k) \widehat{r}(k) \zeta_a^k = \pi_{N, j}(0),$$
$$\langle r, \tilde{\Psi}_{b, j}^{(N)} \rangle_\omega = \frac{1}{\sqrt{v_N} \, \alpha_b^N} \sum_{k=0}^N (N - k)^j \widehat{r}(k) \alpha_b^k = \frac{(N - 0)^j}{\sqrt{v_N} \, \alpha_b^N} = \frac{N^j}{\sqrt{v_N} \, \alpha_b^N}.$$
The $d$ functionals $\{L_{a,j}, M_{b,j}\}$ are linearly independent on $\mathcal{P}_N$ (since $N \ge d$, by Hermite interpolation) and vanish identically on $f \cdot \mathcal{P}_n$; since $\dim(f \cdot \mathcal{P}_n)^\perp = (N + 1) - (n + 1) = d$, their Riesz representers $\{e_{a,j}^{(N)}, \tilde{\Psi}_{b,j}^{(N)}\}$ span $(f \cdot \mathcal{P}_n)^\perp$ and their Gram matrix $\widetilde{G}_N$ is Hermitian positive definite. Expanding $r_n$ in this basis and taking inner products yields $\widetilde{G}_N (\tilde{\lambda}, \tilde{\mu})^T = \tilde{\mathbf{b}}_N$. $\square$

For the single boundary zero $f(z) = (1 - z)^m$ ($N = n + m$), the Gram matrix is $I_m$, so the canonical multiplicity-$m$ residual is explicitly
$$R_{N, m}(z) := 1 - q_{N - m}(z)(1 - z)^m = \sum_{k=0}^N P_{N, m}(k) v_k z^k, \qquad P_{N, m}(k) := \sum_{j=0}^{m-1} \pi_{N, j}(0) \pi_{N, j}(k) = K_{m-1}^{\nu_N}(k, 0).$$
By the reproducing property, $\|R_{N, m}\|_\omega^2 = P_{N, m}(0) = K_{m-1}^{\nu_N}(0, 0)$, and by Cauchy–Schwarz,
$$K_{m-1}^{\nu_N}(0, 0) = \left( \inf_{\deg Q \le m - 1,\; Q(0) = 1} \sum_{k=0}^N v_k |Q(k)|^2 \right)^{-1}.$$

### Lemma 4.2 (Basic Consequences of $\omega \in \mathcal{W}$)
Let $\omega \in \mathcal{W}$ (so $v_k > 0$ and $v_{k+1} / v_k \to 1$).
1. **Exponential ratio control:** For every $\varepsilon > 0$, there exists $C_\varepsilon \ge 1$ (depending only on $\omega$ and $\varepsilon$) such that for all $N \ge 0$ and all $0 \le t \le N$,
   $$\frac{v_{N - t}}{v_N} \le C_\varepsilon (1 + \varepsilon)^t, \qquad \frac{v_N}{v_{N - t}} \le C_\varepsilon (1 + \varepsilon)^t.$$
2. **Global step-ratio bound:** $C_\omega := \sup_{k \ge 1} \max(v_k / v_{k-1}, v_{k-1} / v_k) < \infty$.
3. **Vanishing last term:** $\lim_{N \to \infty} \frac{v_N}{S_N} = 0$.
4. **Uniform decay of normalized $m=1$ kernel (when $\sum v_k = \infty$):** If $\sum_{k=0}^\infty v_k = \infty$, then for every compact $K \subset \overline{\mathbb{D}} \setminus \{1\}$,
   $$\lim_{N \to \infty} \sup_{z \in K} \left| \frac{1}{S_N} \sum_{k=0}^N v_k z^k \right| = 0.$$

**Proof.** (1) Choose $K_1$ so that $v_{k-1}/v_k \le 1 + \varepsilon$ for all $k > K_1$, and set $M := \max_{1 \le k \le K_1} \max(1, v_{k-1}/v_k)$. Then $\frac{v_{N-t}}{v_N} = \prod_{k=N-t+1}^N \frac{v_{k-1}}{v_k} \le M^{K_1} (1 + \varepsilon)^t$. The reciprocal bound follows symmetrically. (2) Immediate from $v_{k+1}/v_k \to 1$ and $v_k > 0$. (3) Fix any integer $L \ge 1$. Choose $K_2$ so that $v_{k}/v_{k-1} \le 2^{1/L}$ for all $k > K_2$. For $N > K_2 + L$ and $0 \le j \le L - 1$, $v_{N-j} \ge 2^{-j/L} v_N \ge \frac{1}{2} v_N$, so $S_N \ge \sum_{j=0}^{L-1} v_{N-j} \ge \frac{L}{2} v_N$, giving $v_N / S_N \le 2/L$. Letting $L \to \infty$ gives $v_N / S_N \to 0$. (4) Let $\delta := \inf_{z \in K} |1 - z| > 0$. Summing by parts:
$$(1 - z) \sum_{k=0}^N v_k z^k = v_0 - v_N z^{N+1} + \sum_{k=1}^N (v_k - v_{k-1}) z^k.$$
Hence for all $z \in K$,
$$\left| \frac{1}{S_N} \sum_{k=0}^N v_k z^k \right| \le \frac{1}{\delta} \left( \frac{v_0}{S_N} + \frac{v_N}{S_N} + \frac{1}{S_N} \sum_{k=1}^N \left|\frac{v_k}{v_{k-1}} - 1\right| v_{k-1} \right).$$
Given $\eta > 0$, choose $M$ so that $|v_k/v_{k-1} - 1| < \eta$ for $k > M$. Then the last term is at most $\frac{1}{S_N}\sum_{k=1}^M |v_k - v_{k-1}| + \eta \to \eta$ as $N \to \infty$. Since $S_N \to \infty$, $v_0 / S_N \to 0$, and $v_N / S_N \to 0$ by (3), the limit is $0$. $\square$

### Lemma 4.3 (Outer-Zero Block Convergence and Bound)
Let $\omega \in \mathcal{W}$ (not necessarily satisfying $\sum v_k = \infty$). Let $\alpha_1, \dots, \alpha_s \in \mathbb{C} \setminus \overline{\mathbb{D}}$ be distinct with multiplicities $p_1, \dots, p_s \ge 1$, and set $\beta_b := 1 / \overline{\alpha_b} \in \mathbb{D} \setminus \{0\}$.
1. As $N \to \infty$, the outer Gram block converges entrywise to a constant strictly positive-definite Hermitian matrix $H_\infty^{\mathrm{out}}$:
   $$\lim_{N \to \infty} \langle \tilde{\Psi}_{b', j'}^{(N)}, \tilde{\Psi}_{b, j}^{(N)} \rangle_\omega = \sum_{t=0}^\infty t^{j + j'} (\overline{\alpha_{b'}} \alpha_b)^{-t} = \left\langle \theta^{j'} k_{\beta_{b'}}, \; \theta^j k_{\beta_b} \right\rangle_{H^2},$$
   where $k_\beta(w) = (1 - \overline{\beta} w)^{-1}$ is the Szegő kernel of $H^2$.
2. There exists a constant $C_{\mathrm{out}} > 0$ independent of $N$ such that for all $1 \le b \le s$, $0 \le j \le p_b - 1$, and all $N \ge 0$,
   $$\|\tilde{\Psi}_{b, j}^{(N)}\|_{A(\mathbb{T})} \le C_{\mathrm{out}} \sqrt{v_N}.$$

**Proof.** (1) Changing summation index to $t = N - k$ gives
$$\langle \tilde{\Psi}_{b', j'}^{(N)}, \tilde{\Psi}_{b, j}^{(N)} \rangle_\omega = \sum_{t=0}^N t^{j + j'} \frac{v_{N - t}}{v_N} (\overline{\alpha_{b'}} \alpha_b)^{-t}.$$
Set $\rho := \min_b |\alpha_b| > 1$ and choose $\varepsilon > 0$ with $1 + \varepsilon < \rho^2$. By Lemma 4.2(1), the $t$-th summand is dominated by $C_\varepsilon t^{j + j'} ((1 + \varepsilon)/\rho^2)^t \in \ell^1(\mathbb{N})$, and converges pointwise to $t^{j + j'} (\overline{\alpha_{b'}} \alpha_b)^{-t}$ as $N \to \infty$. By dominated convergence, the limit holds. The limit matrix is the $H^2$-Gram matrix of $\{\theta^j k_{\beta_b}\}$, which is strictly positive definite because $\sum c_{b,j} \theta^j k_{\beta_b} = 0$ implies $\sum \overline{c_{b,j}} (\theta^j h)(\beta_b) = 0$ for all polynomials $h$, forcing $c_{b,j} = 0$ by Hermite interpolation (as $\beta_b \neq 0$ are distinct).
(2) Similarly, choosing $1 + \varepsilon < \rho$,
$$\|\tilde{\Psi}_{b, j}^{(N)}\|_{A(\mathbb{T})} = \sqrt{v_N} \sum_{t=0}^N t^j \frac{v_{N - t}}{v_N} |\alpha_b|^{-t} \le \sqrt{v_N} \, C_\varepsilon \sum_{t=0}^\infty t^j \left(\frac{1 + \varepsilon}{\rho}\right)^t = C_{\mathrm{out}} \sqrt{v_N}. \qquad \square$$

---

## 5. Universal Polynomial Anti-Concentration and Gram Decoupling

### Lemma 5.1 (Elementary Block Lagrange Interpolation Inequalities)
Fix an integer $d \ge 0$, and let $B = \{a, a + 1, \dots, b\} \subset \mathbb{Z}$ be a contiguous block of integers of length $L + 1 := b - a + 1 \ge 2d + 1$. Set $s := \lfloor (L + 1) / (2d + 1) \rfloor \ge 1$. For every polynomial $p \in \mathcal{P}_d$:
1. For any $r \in \mathbb{Z}$ with $\max_{j \in B} |r - j| \le \kappa (L + 1)$ ($\kappa \ge 1$),
   $$|p(r)|^2 \le \frac{C_d(\kappa)}{L + 1} \sum_{j \in B} |p(j)|^2, \qquad C_d(\kappa) := 2(d + 1) (2d + 1) \bigl(2 \kappa (2d + 1)\bigr)^{2d}.$$
   In particular, for $r \in B$ ($\kappa = 1$), $|p(r)|^2 \le \frac{C_d(1)}{L + 1} \sum_{j \in B} |p(j)|^2$.
2. For the discrete difference on $B$,
   $$\sum_{r \in B} |p(r) - p(r - 1)|^2 \le \frac{D_d}{(L + 1)^2} \sum_{j \in B} |p(j)|^2, \qquad D_d := (d + 1) d^2 (2d + 1)^3 \bigl(4(2d + 1)\bigr)^{2d}.$$

**Proof.** Partition the first $(2d + 1) s$ elements of $B$ into $2d + 1$ disjoint contiguous sub-blocks $I_0, I_1, \dots, I_{2d}$ of cardinality $s$ each. Notice $s \ge \frac{L + 1}{2(2d + 1)}$ (since $\lfloor x \rfloor \ge x/2$ for $x \ge 1$). In each of the $d + 1$ even sub-blocks $I_{2\mu}$ ($\mu = 0, \dots, d$), choose an integer $j_\mu \in I_{2\mu}$ minimizing $|p(j)|^2$, so
$$|p(j_\mu)|^2 \le \frac{1}{s} \sum_{j \in I_{2\mu}} |p(j)|^2 \qquad (\mu = 0, \dots, d).$$
For any $\mu \neq \nu$, the odd sub-block between $I_{2\mu}$ and $I_{2\nu}$ guarantees $|j_\mu - j_\nu| \ge s$. By Lagrange interpolation, $p(x) = \sum_{\mu=0}^d p(j_\mu) \ell_\mu(x)$ where $\ell_\mu(x) = \prod_{\nu \neq \mu} \frac{x - j_\nu}{j_\mu - j_\nu}$.
For (1), $|r - j_\nu| \le \kappa (L + 1) \le 2 \kappa (2d + 1) s$, so $|\ell_\mu(r)| \le (2\kappa(2d+1))^d$. By Cauchy–Schwarz,
$$|p(r)|^2 \le (d + 1) \bigl(2 \kappa (2d + 1)\bigr)^{2d} \sum_{\mu=0}^d |p(j_\mu)|^2 \le \frac{(d + 1) (2\kappa(2d+1))^{2d}}{s} \sum_{j \in B} |p(j)|^2,$$
and substituting $1/s \le 2(2d+1)/(L+1)$ gives (1) with $C_d(\kappa) = 2(d+1)(2d+1)(2\kappa(2d+1))^{2d}$.
For (2), for any $r \in B$ and $x \in [r - 1, r]$, $|x - j_\nu| \le L + 1 \le 2(2d + 1) s$. Differentiating $\ell_\mu$:
$$|\ell_\mu'(x)| \le \sum_{\tau \neq \mu} \frac{1}{|j_\mu - j_\tau|} \prod_{\nu \neq \mu, \tau} \frac{|x - j_\nu|}{|j_\mu - j_\nu|} \le \frac{d \bigl(2(2d + 1)\bigr)^{d - 1}}{s}.$$
By the Mean Value Theorem, $|\ell_\mu(r) - \ell_\mu(r - 1)| \le \sup_{x \in [r-1, r]} |\ell_\mu'(x)|$, so Cauchy–Schwarz gives
$$|p(r) - p(r - 1)|^2 \le \frac{(d + 1) d^2 (2(2d + 1))^{2d - 2}}{s^3} \sum_{j \in B} |p(j)|^2.$$
Summing over the $L + 1$ points $r \in B$ and using $\frac{L + 1}{s^3} \le \frac{8(2d+1)^3}{(L+1)^2}$ yields (2) with $D_d = 8 (d+1) d^2 (2d+1)^3 (2(2d+1))^{2d-2} \le (d+1) d^2 (2d+1)^3 (4(2d+1))^{2d}$. $\square$

### Lemma 5.2 (Universal Polynomial Anti-Concentration and Shift-Continuity)
Let $\omega \in \mathcal{W}$ satisfy $\sum_{k=0}^\infty \omega_k^{-1} = \infty$, and fix any integer $d \ge 0$. Then as $N \to \infty$:
1. **Pointwise Christoffel decay (fixed $k$):** For every fixed $k \in \mathbb{N}$, $\lim_{N \to \infty} K_d^{\nu_N}(k, k) = 0$.
2. **Uniform anti-concentration:**
   $$\lim_{N \to \infty} \max_{0 \le k \le N} K_d^{\nu_N}(k, k) v_k = 0.$$
3. **Shift-continuity on $\mathcal{P}_d$:**
   $$\lim_{N \to \infty} \sup_{p \in \mathcal{P}_d \setminus \{0\}} \frac{\|p(\cdot) - p(\cdot - 1)\|_{L^2(\nu_N)}}{\|p\|_{L^2(\nu_N)}} = 0,$$
   where the norm in the numerator sums over $k = 1, \dots, N$.

**Proof.** (1) Fix $k_0 \in \mathbb{N}$. We have $K_d^{\nu_N}(k_0, k_0)^{-1} = \inf_{Q \in \mathcal{P}_d,\; Q(k_0) = 1} \sum_{k=0}^N v_k |Q(k)|^2$. Suppose for contradiction that this infimum stays bounded above by $C < \infty$ along a subsequence $N_s \to \infty$, achieved by $Q_s \in \mathcal{P}_d$ with $Q_s(k_0) = 1$. Fix $M := \max(k_0, d)$. For all $N_s \ge M$, $\sum_{k=0}^M v_k |Q_s(k)|^2 \le C$. Since $M \ge d$ and $v_k > 0$, this finite sum is a norm on the finite-dimensional space $\mathcal{P}_d$, so $\{Q_s\}$ is precompact; passing to a further subsequence, $Q_s \to Q_\infty \in \mathcal{P}_d$ coefficientwise with $Q_\infty(k_0) = 1$. By Fatou's lemma, $\sum_{k=0}^\infty v_k |Q_\infty(k)|^2 \le C < \infty$. Since $Q_\infty \not\equiv 0$ is a polynomial, $|Q_\infty(k)| \ge 1$ for all sufficiently large $k$, contradicting $\sum_{k=0}^\infty v_k = \infty$.

(2) Fix any integer $L \ge 2d + 1$. Since $v_k / v_{k-1} \to 1$, choose $K_0 = K_0(L)$ so that $|\log(v_k / v_{k-1})| \le (\log 2) / L$ for all $k > K_0$. For any $N \ge K_0 + L$ and any $m \in [K_0, N]$, choose a contiguous block $B \subset [K_0, N]$ of length $L + 1$ containing $m$ (namely $[m, m+L]$ if $m + L \le N$, or $[N-L, N]$ otherwise). For every $j \in B$, $|j - m| \le L$, hence $\frac{1}{2} v_m \le v_j \le 2 v_m$. Applying Lemma 5.1(1) (with $\kappa = 1$) to any $p \in \mathcal{P}_d$:
$$|p(m)|^2 v_m \le \frac{C_d}{L + 1} \sum_{j \in B} |p(j)|^2 v_m \le \frac{2 C_d}{L + 1} \sum_{j \in B} |p(j)|^2 v_j \le \frac{2 C_d}{L + 1} \|p\|_{L^2(\nu_N)}^2,$$
where $C_d := 2(d+1)(2d+1)(2(2d+1))^{2d}$. Taking the supremum over $p \in \mathcal{P}_d \setminus \{0\}$ gives $K_d^{\nu_N}(m, m) v_m \le 2 C_d / (L + 1)$ for all $m \in [K_0, N]$. For the finitely many indices $0 \le m < K_0$, (1) gives $\max_{0 \le m < K_0} K_d^{\nu_N}(m, m) v_m \to 0$. Thus $\limsup_{N \to \infty} \max_{0 \le m \le N} K_d^{\nu_N}(m, m) v_m \le 2 C_d / (L + 1)$. Letting $L \to \infty$ proves (2).

(3) With the same $L \ge 2d + 1$ and $K_0(L)$, cover $[K_0, N]$ (for $N \ge K_0 + L$) by contiguous blocks $B_1, \dots, B_q \subset [K_0, N]$ of length $L + 1$ each, pairwise disjoint except possibly the last two overlapping, so every integer in $[K_0, N]$ belongs to at most $2$ blocks. On each block $B_i$, $\max_{j \in B_i} v_j \le 2 \min_{j \in B_i} v_j$. By Lemma 5.1(2),
$$\sum_{r \in B_i} |p(r) - p(r - 1)|^2 v_r \le \frac{2 D_d}{(L + 1)^2} \sum_{j \in B_i} |p(j)|^2 v_j.$$
Summing over $i = 1, \dots, q$ (counting each $j$ at most twice) gives
$$\sum_{k = K_0}^N |p(k) - p(k - 1)|^2 v_k \le \frac{4 D_d}{(L + 1)^2} \|p\|_{L^2(\nu_N)}^2.$$
For the finitely many indices $1 \le k < K_0$, $|p(k) - p(k-1)|^2 v_k \le 2 (K_d^{\nu_N}(k, k) + K_d^{\nu_N}(k-1, k-1)) v_k \|p\|_{L^2(\nu_N)}^2$, whose sum vanishes as $N \to \infty$ by (1). Letting $L \to \infty$ completes the proof. $\square$

### Proposition 5.3 (Universal Gram Decoupling)
Let $\omega \in \mathcal{W}$ satisfy $\sum_{k=0}^\infty \omega_k^{-1} = \infty$, and let $f$ be any polynomial with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$. Then the $d \times d$ Gram matrix $\widetilde{G}_N$ of Proposition 4.1 converges entrywise as $N \to \infty$ to the block-diagonal strictly positive-definite matrix
$$\widetilde{G}_\infty := \mathrm{diag}\bigl(I_{m_1}, \dots, I_{m_r}, H_\infty^{\mathrm{out}}\bigr).$$

**Proof.** By construction, $\langle e_{a, j}^{(N)}, e_{a, j'}^{(N)} \rangle_\omega = \delta_{j, j'}$, and the outer block converges to $H_\infty^{\mathrm{out}}$ by Lemma 4.3(1). It remains to verify that the two off-diagonal block types vanish.

*Boundary–boundary ($a \neq a'$):* Set $\xi := \overline{\zeta_a} \zeta_{a'} \in \mathbb{T} \setminus \{1\}$, $A_k := \pi_{N, j}(k)$, $B_k := \pi_{N, j'}(k)$, and $d_0 := \max(j, j')$. Summing by parts,
$$(1 - \xi) \langle e_{a, j}^{(N)}, e_{a', j'}^{(N)} \rangle_\omega = A_0 B_0 v_0 - A_N B_N v_N \xi^{N+1} + \sum_{k=1}^N \bigl(A_k B_k v_k - A_{k-1} B_{k-1} v_{k-1}\bigr) \xi^k.$$
By Lemma 5.2(2), $|A_0 B_0 v_0| + |A_N B_N v_N| \le K_{d_0}^{\nu_N}(0, 0) v_0 + K_{d_0}^{\nu_N}(N, N) v_N \to 0$. Write the difference as
$$A_k B_k (v_k - v_{k-1}) + (A_k - A_{k-1}) B_k v_{k-1} + A_{k-1} (B_k - B_{k-1}) v_{k-1}.$$
For the first piece, given $\varepsilon \in (0, 1/2)$, pick $K_1$ so $|1 - v_{k-1}/v_k| < \varepsilon$ for $k > K_1$; then $\sum_{k > K_1} |A_k B_k| |v_k - v_{k-1}| \le \varepsilon \|A\|_{L^2(\nu_N)} \|B\|_{L^2(\nu_N)} = \varepsilon$, while the finite sum over $k \le K_1$ vanishes by Lemma 5.2(1). For the second piece, using $v_{k-1} \le C_\omega v_k$ (Lemma 4.2(2)) and Cauchy–Schwarz,
$$\sum_{k=1}^N |A_k - A_{k-1}| |B_k| v_{k-1} \le C_\omega \|A(\cdot) - A(\cdot - 1)\|_{L^2(\nu_N)} \|B\|_{L^2(\nu_N)} \to 0$$
by Lemma 5.2(3). For the third piece, using $v_{k-1} \le C_\omega v_k$ (for the $B_k - B_{k-1}$ factor) and Cauchy–Schwarz in $L^2(\nu_N)$ gives $\sum_{k=1}^N |A_{k-1}| |B_k - B_{k-1}| v_{k-1} \le \sqrt{C_\omega} \|A\|_{L^2(\nu_N)} \|B(\cdot) - B(\cdot - 1)\|_{L^2(\nu_N)} \to 0$ by Lemma 5.2(3) as well. Since $|1 - \xi| > 0$, $\langle e_{a, j}^{(N)}, e_{a', j'}^{(N)} \rangle_\omega \to 0$.

*Boundary–outer:* Writing $t = N - k$,
$$\langle e_{a, j}^{(N)}, \tilde{\Psi}_{b, j'}^{(N)} \rangle_\omega = \overline{\zeta_a}^N \sum_{t=0}^N t^{j'} \bigl(\pi_{N, j}(N - t) \sqrt{v_{N - t}}\bigr) \sqrt{\frac{v_{N - t}}{v_N}} (\overline{\zeta_a} \alpha_b)^{-t}.$$
Here $|\pi_{N, j}(N - t) \sqrt{v_{N - t}}| \le \sqrt{K_{d_0}^{\nu_N}(N - t, N - t) v_{N - t}} \le 1$, and tends to $0$ uniformly in $t$ by Lemma 5.2(2). Choosing $\varepsilon > 0$ with $\sqrt{1 + \varepsilon} < |\alpha_b|$, Lemma 4.2(1) yields the $\ell^1(\mathbb{N})$ dominator $C_\varepsilon^{1/2} t^{j'} (\sqrt{1 + \varepsilon} / |\alpha_b|)^t$. Thus the sum tends to $0$ as $N \to \infty$. $\square$

---

## 6. Proof of Theorems 1, 2, and 3

### Theorem 1 (Complete Dichotomy for Simple Zeros — All $\omega \in \mathcal{W}$)
Let $\omega \in \mathcal{W}$.
1. If $f$ is any polynomial with $Z(f) \subset \mathbb{C} \setminus \overline{\mathbb{D}}$ (no zeros on $\mathbb{T}$, arbitrary multiplicities), then $1 - q_n f \to 0$ uniformly on all of $\overline{\mathbb{D}}$ at rate $O(n^{p_{\max} - 1} \rho^{-n})$, where $\rho = \min_{\alpha \in Z(f)} |\alpha| > 1$ and $p_{\max} = \max_{\alpha \in Z(f)} \mathrm{mult}_\alpha(f)$, regardless of whether $\sum \omega_k^{-1}$ converges or diverges.
2. Among all weights $\omega \in \mathcal{W}$, the following are equivalent:
   - (a) For every polynomial $f$ with **simple** zeros $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$, $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$.
   - (b) For every polynomial $f$ with simple zeros $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$, $\sup_n \|1 - q_n f\|_{A(\mathbb{T})} < \infty$ and $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$.
   - (c) For $f(z) = 1 - z$, $1 - q_n(0) f(0) \to 0$.
   - (d) $\displaystyle \sum_{k=0}^\infty \frac{1}{\omega_k} = \infty$.

**Proof.** (1) When $r = 0$, Proposition 4.1 gives $\widetilde{G}_N \tilde{\mu} = \tilde{\mathbf{b}}_N$ with $\widetilde{G}_N \to H_\infty^{\mathrm{out}}$ (invertible, Lemma 4.3(1)) and $|\tilde{b}_{b, j}| \le N^{p_{\max}-1} \rho^{-N} v_N^{-1/2}$. Thus $|\tilde{\mu}_{b, j}| = O(N^{p_{\max}-1} \rho^{-N} v_N^{-1/2})$. By Lemma 4.3(2), $\|\tilde{\Psi}_{b, j}^{(N)}\|_{A(\mathbb{T})} \le C_{\mathrm{out}} \sqrt{v_N}$, so the factor $\sqrt{v_N}$ cancels and $\|1 - q_n f\|_{A(\mathbb{T})} = O(N^{p_{\max}-1} \rho^{-N}) \to 0$, giving uniform convergence on $\overline{\mathbb{D}}$.

(2) Clearly (b) $\implies$ (a) $\implies$ (c). For (c) $\implies$ (d), for $f(z) = 1 - z$ we have $R_{n+1, 1}(0) = v_0 / S_{n+1} = 1 / S_{n+1} \to 0$, forcing $S_{n+1} \to \infty$. Finally, (d) $\implies$ (b) is the special case $m = 1$ of Theorem 2 below, since $\Lambda_{N, 1}(\omega) = \sqrt{S_N \cdot (1/S_N)} \equiv 1$ identically for every $\omega \in \mathcal{W}$. $\square$

### Theorem 2 (Christoffel–Total-Mass Sufficiency for Arbitrary Multiplicities)
Let $\omega \in \mathcal{W}$ satisfy $\sum_{k=0}^\infty \omega_k^{-1} = \infty$, and fix an integer $m \ge 1$. Suppose
$$M_m(\omega) := \sup_{N \ge m} \Lambda_{N, m}(\omega) < \infty.$$
Then for **every** weight $\tilde{\omega} \in \mathcal{W}$ equivalent to $\omega$ (i.e., $c \omega_k \le \tilde{\omega}_k \le C \omega_k$ for constants $0 < c \le C < \infty$) and **every** polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$ whose zeros on $\mathbb{T}$ have multiplicity at most $m$ (and arbitrary outer zeros of arbitrary multiplicity):
1. $\sup_n \|1 - q_n f\|_{A(\mathbb{T})} < \infty$, and
2. $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$.

**Proof.** First note the equivalence invariance: if $c \omega_k \le \tilde{\omega}_k \le C \omega_k$, then $C^{-1} v_k \le \tilde{v}_k \le c^{-1} v_k$, so $\sum \tilde{v}_k = \infty$ and $\Lambda_{N, m}(\tilde{\omega}) \le \sqrt{C/c} \, \Lambda_{N, m}(\omega) \le \sqrt{C/c} \, M_m(\omega) < \infty$. Thus it suffices to prove (1) and (2) for $\omega$ itself.

Write $r_n = \sum_{a, j} \tilde{\lambda}_{a, j} e_{a, j}^{(N)} + \sum_{b, j} \tilde{\mu}_{b, j} \tilde{\Psi}_{b, j}^{(N)}$ as in Proposition 4.1, with $m_a \le m$ for all $a$. By Proposition 5.3, $\widetilde{G}_N \to \widetilde{G}_\infty$ (invertible), so $\|\widetilde{G}_N^{-1}\| \le C_0$ for all large $N$.

*Step 1: Coefficient bounds.* For every boundary mode $(a, j)$ ($0 \le j \le m_a - 1 \le m - 1$),
$$|\tilde{b}_{a, j}| = |\pi_{N, j}(0)| \le \sqrt{K_{m-1}^{\nu_N}(0, 0)} = \frac{\Lambda_{N, m}(\omega)}{\sqrt{S_N}} \le \frac{M_m(\omega)}{\sqrt{S_N}}.$$
For every outer mode $(b, j)$, let $\rho := \min_b |\alpha_b| > 1$ and pick $\varepsilon > 0$ with $1 + \varepsilon < \rho^2$. By Lemma 4.2(1), $S_N = \sum_{t=0}^N v_{N-t} \le C_\varepsilon v_N \sum_{t=0}^N (1 + \varepsilon)^t \le C'_\varepsilon (1 + \varepsilon)^N v_N$. Hence
$$|\tilde{b}_{b, j}| \sqrt{S_N} \le \frac{N^{p_{\max}-1}}{\sqrt{v_N} \rho^N} \sqrt{C'_\varepsilon (1 + \varepsilon)^N v_N} = \sqrt{C'_\varepsilon} \, N^{p_{\max}-1} \left(\frac{\sqrt{1 + \varepsilon}}{\rho}\right)^N \longrightarrow 0.$$
Therefore $\|\tilde{\mathbf{b}}_N\|_2 = O(S_N^{-1/2})$, which gives $|\tilde{\lambda}_{a, j}| = O(S_N^{-1/2})$ and $|\tilde{\mu}_{b, j}| = O(S_N^{-1/2})$.

*Step 2: Outer contributions vanish in $A(\mathbb{T})$.* By Lemma 4.3(2) and Lemma 4.2(3),
$$\left\| \tilde{\mu}_{b, j} \tilde{\Psi}_{b, j}^{(N)} \right\|_{A(\mathbb{T})} \le O(S_N^{-1/2}) \cdot C_{\mathrm{out}} \sqrt{v_N} = O\left(\sqrt{\frac{v_N}{S_N}}\right) \longrightarrow 0.$$

*Step 3: Boundary contributions are bounded in $A(\mathbb{T})$ and vanish uniformly on compacta of $\overline{\mathbb{D}} \setminus Z(f)$.* By Cauchy–Schwarz,
$$\|e_{a, j}^{(N)}\|_{A(\mathbb{T})} = \sum_{k=0}^N |\pi_{N, j}(k)| v_k \le \|\pi_{N, j}\|_{L^2(\nu_N)} \sqrt{S_N} = \sqrt{S_N},$$
so $\|\tilde{\lambda}_{a, j} e_{a, j}^{(N)}\|_{A(\mathbb{T})} = O(1)$, establishing (1). For (2), let $K \subset \overline{\mathbb{D}} \setminus Z(f)$ be compact and $\delta := \inf_{z \in K,\; a} |1 - \overline{\zeta_a} z| > 0$. Summing by parts for $z \in K$:
$$(1 - \overline{\zeta_a} z) e_{a, j}^{(N)}(z) = \pi_{N, j}(0) v_0 - \pi_{N, j}(N) v_N (\overline{\zeta_a} z)^{N+1} + \sum_{k=1}^N \bigl(\pi_{N, j}(k) v_k - \pi_{N, j}(k - 1) v_{k-1}\bigr) (\overline{\zeta_a} z)^k.$$
Divide by $\sqrt{S_N}$ and bound each term on $|z| \le 1$:
- $\frac{|\pi_{N, j}(0)| v_0}{\sqrt{S_N}} \le \sqrt{K_{m-1}^{\nu_N}(0, 0) v_0} \sqrt{\frac{v_0}{S_N}} \to 0$ and $\frac{|\pi_{N, j}(N)| v_N}{\sqrt{S_N}} \le \sqrt{K_{m-1}^{\nu_N}(N, N) v_N} \sqrt{\frac{v_N}{S_N}} \to 0$ by Lemma 5.2(2) and Lemma 4.2(3).
- Writing $\pi_{N, j}(k) v_k - \pi_{N, j}(k-1) v_{k-1} = \pi_{N, j}(k)(v_k - v_{k-1}) + (\pi_{N, j}(k) - \pi_{N, j}(k-1)) v_{k-1}$:
  - Given $\varepsilon \in (0, 1/2)$, pick $K_1$ with $|1 - v_{k-1}/v_k| < \varepsilon$ for $k > K_1$. Then $\frac{1}{\sqrt{S_N}} \sum_{k > K_1} |\pi_{N, j}(k)| |v_k - v_{k-1}| \le \frac{\varepsilon}{\sqrt{S_N}} \|\pi_{N, j}\|_{L^2(\nu_N)} \sqrt{S_N} = \varepsilon$, while the finite sum over $k \le K_1$ tends to $0$ by Lemma 5.2(1).
  - By Lemma 4.2(2), Cauchy–Schwarz, and Lemma 5.2(3),
    $$\frac{1}{\sqrt{S_N}} \sum_{k=1}^N |\pi_{N, j}(k) - \pi_{N, j}(k - 1)| v_{k-1} \le C_\omega \|\pi_{N, j}(\cdot) - \pi_{N, j}(\cdot - 1)\|_{L^2(\nu_N)} \longrightarrow 0.$$
Thus $\sup_{z \in K} |e_{a, j}^{(N)}(z)| / \sqrt{S_N} \to 0$, and multiplying by $|\tilde{\lambda}_{a, j}| = O(S_N^{-1/2})$ yields $\sup_{z \in K} |\tilde{\lambda}_{a, j} e_{a, j}^{(N)}(z)| \to 0$. Combining Steps 2 and 3 proves (2). $\square$

### Theorem 3 (Complete Characterization for Non-Decreasing and Doubling Weights)
Let $\omega \in \mathcal{W}$ be either:
- **(a) non-decreasing** ($\omega_0 \le \omega_1 \le \omega_2 \le \dots$), or
- **(b) doubling**, i.e., there exists $C \ge 1$ such that $C^{-1} \omega_k \le \omega_{k + t} \le C \omega_k$ for all $k \ge 0$ and $0 \le t \le k$ (no monotonicity required).

Then $\sup_{N \ge m} \Lambda_{N, m}(\omega) < \infty$ for **every** $m \ge 1$. Consequently, the following are equivalent:
1. For **every** polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$ (of arbitrary zero multiplicities), $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$.
2. For **every** polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$, $\sup_n \|1 - q_n f\|_{A(\mathbb{T})} < \infty$ and $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$.
3. $\displaystyle \sum_{k=0}^\infty \frac{1}{\omega_k} = \infty$.

In particular, for the Dirichlet-type spaces $\mathcal{D}_\alpha$ ($\omega_k = (k+1)^\alpha$, $\alpha \in \mathbb{R}$), (1) and (2) hold for all polynomials $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$ (of arbitrary multiplicities) **if and only if $\alpha \le 1$**.

**Proof.** By Theorems 1 and 2, it suffices to prove $\sup_{N \ge m} \Lambda_{N, m}(\omega) < \infty$ for every fixed $m \ge 1$ in both cases (a) and (b). Set $d := m - 1$, and let $Q \in \mathcal{P}_d$ satisfy $Q(0) = 1$.

*Case (a): $\omega$ non-decreasing ($v_0 \ge v_1 \ge \dots > 0$).* Write $v_k = \sum_{j=k}^N \delta_j$ with $\delta_j := v_j - v_{j+1} \ge 0$ ($0 \le j < N$) and $\delta_N := v_N > 0$. For every $j \ge 2d$: Lemma 5.1(1) applied to $B = [0, j]$ with $r = 0$ ($\kappa = 1$) gives $\sum_{k=0}^j |Q(k)|^2 \ge C_d(1)^{-1} (j + 1)$. For $0 \le j < 2d$: $\sum_{k=0}^j |Q(k)|^2 \ge |Q(0)|^2 = 1 \ge \frac{j + 1}{2d + 1}$. Setting $c_d := \min(C_d(1)^{-1}, (2d+1)^{-1}) > 0$, we obtain
$$\sum_{k=0}^N v_k |Q(k)|^2 = \sum_{j=0}^N \delta_j \sum_{k=0}^j |Q(k)|^2 \ge c_d \sum_{j=0}^N \delta_j (j + 1) = c_d \sum_{k=0}^N v_k = c_d S_N.$$
Hence $\Lambda_{N, m}(\omega) \le c_d^{-1/2}$ for all $N \ge 0$.

*Case (b): $\omega$ doubling ($C^{-1} v_k \le v_{k+t} \le C v_k$ for $0 \le t \le k$).* Fix $K_0 := 2^p \ge 4m$ (where $p \ge 2$ is minimal with $2^p \ge 4m$). If $N < 2 K_0$, then $\sum_{k=0}^N v_k |Q(k)|^2 \ge v_0 \ge \frac{v_0}{S_{2 K_0}} S_N$. For $N \ge 2 K_0$, let $J \ge p + 1$ be the unique integer with $2^J \le N < 2^{J+1}$, and partition $\{0, 1, \dots, N\}$ into disjoint blocks:
- Initial block $B_0 := [0, K_0 - 1]$: $\sum_{k \in B_0} v_k |Q(k)|^2 \ge v_0 = \frac{v_0}{\sum_{k \in B_0} v_k} \sum_{k \in B_0} v_k$.
- Dyadic shells $B_j := [2^{j-1}, 2^j - 1]$ for $p + 1 \le j \le J - 1$, and final merged block $B_J := [2^{J-1}, N]$.

Every block $B_j = [a, b]$ ($p + 1 \le j \le J$) has length $L + 1 = b - a + 1 \ge 2^p \ge 4m \ge 2d + 1$ and satisfies $b < 4 a \le 4(L + 1)$. Hence $\max_{k \in B_j} |0 - k| = b \le 4(L + 1)$, so Lemma 5.1(1) with $\kappa = 4$ yields $\sum_{k \in B_j} |Q(k)|^2 \ge C_d(4)^{-1} (L + 1)$. Moreover, since $b < 4a$, applying the doubling inequality at most twice gives $\min_{k \in B_j} v_k \ge C^{-2} \max_{k \in B_j} v_k$. Therefore,
$$\sum_{k \in B_j} v_k |Q(k)|^2 \ge C^{-2} \left(\max_{k \in B_j} v_k\right) C_d(4)^{-1} (L + 1) \ge \frac{1}{C^2 C_d(4)} \sum_{k \in B_j} v_k.$$
Summing over $B_0, B_{p+1}, \dots, B_J$ yields $\sum_{k=0}^N v_k |Q(k)|^2 \ge c'_{m, C} S_N$ with $c'_{m, C} := \min\bigl(v_0 / S_{K_0 - 1},\; C^{-2} C_d(4)^{-1}\bigr) > 0$, whence $\Lambda_{N, m}(\omega) \le (c'_{m, C})^{-1/2}$ for all $N$. $\square$

---

## 7. Proof of Theorem 4: Sharp Multiplicity Phase Transition and Sub-Stretched-Exponential Weights

### Theorem 4 (Laguerre Boundary Asymptotics, Phase Transition at $\beta = 1/m$, and Sub-Stretched-Exponential Regime)
1. **Stretched-exponential exact asymptotics:** Let $\omega_k = e^{-k^\beta}$ with $0 < \beta < 1$ (so $\omega \in \mathcal{W}$ and $\sum \omega_k^{-1} = \infty$). Fix $m \ge 1$ and $f(z) = (1 - z)^m$. As $N = n + m \to \infty$, uniformly on every compact subset $K \subset \overline{\mathbb{D}} \setminus \{1\}$,
   $$1 - q_n(z)(1 - z)^m = (-1)^{m-1} \frac{\beta^m}{(m - 1)!} \cdot \frac{z^{N + 1}}{z - 1} \cdot N^{m\beta - 1} \Bigl(1 + O_{m, \beta, K}\bigl(N^{\beta - 1} + N^{-\beta}\bigr)\Bigr) + O_{m, \beta, K}\bigl(N^{2m} e^{-N^\beta}\bigr).$$
2. **Exact multiplicity trichotomy for $\omega_k = e^{-k^\beta}$ ($0 < \beta < 1$):** Fix $m \ge 1$.
   - *(Subcritical, $\beta < 1/m$):* For **every** polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$ whose zeros on $\mathbb{T}$ have multiplicity at most $m$ (and arbitrary outer zeros), $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$, at rate $O_{f, \beta, K}(n^{m\beta - 1})$.
   - *(Critical, $\beta = 1/m$):* For $f(z) = (1 - z)^m$, $1 - q_n f$ remains uniformly bounded on compact subsets of $\overline{\mathbb{D}} \setminus \{1\}$ and tends to $0$ on compacta of $\mathbb{D}$, yet **fails to converge at every point $z \in \mathbb{T} \setminus \{1\}$**, satisfying
     $$\lim_{n \to \infty} |1 - q_n(z)(1 - z)^m| = \frac{1}{m^m (m - 1)! \, |z - 1|} > 0.$$
   - *(Supercritical, $\beta > 1/m$):* For $f(z) = (1 - z)^m$, $|1 - q_n(z)(1 - z)^m| \to +\infty$ **uniformly on compact subsets of $\mathbb{T} \setminus \{1\}$** (like $\frac{\beta^m}{(m-1)! |z-1|} n^{m\beta - 1}$), even though $\|1 - q_n f\|_\omega \to 0$ stretched-exponentially fast ($O(n^{m\beta} e^{-\frac{1}{2} n^\beta})$).
   In particular, **no** stretched-exponential weight $\omega_k = e^{-k^\beta}$ ($0 < \beta < 1$) yields uniform boundary convergence for all polynomials with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$.
3. **Sub-stretched-exponential weights:** Let $\omega_k = \exp\bigl(-(\log(k + 1))^A\bigr)$ with $A > 1$. Then $\omega \in \mathcal{W}$ is neither non-decreasing nor doubling, and $\Lambda_{N, m}(\omega) \to \infty$ and $\|R_{N, m}\|_{A(\mathbb{T})} \to \infty$ for every $m \ge 2$; **nevertheless**, for **every** polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$ (of arbitrary multiplicity $m = \max_{\zeta \in Z(f) \cap \mathbb{T}} \mathrm{mult}_\zeta(f)$), $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$, at rate $O_{f, A, K}\bigl((\log n)^{m(A - 1)} / n\bigr)$.

**Proof.** We treat both smooth log-concave families simultaneously via a unified Laguerre scaling lemma. Let $v_k = \exp(h(k))$ where either:
- **Family I:** $h(x) = x^\beta$ ($0 < \beta < 1$), $\Delta_N := \frac{1}{h'(N)} = \frac{1}{\beta} N^{1 - \beta}$, $x_N := \frac{N}{\Delta_N} = \beta N^\beta$, $x_0 := 0$; or
- **Family II:** $h(x) = (\log(x + 1))^A$ ($A > 1$), $\Delta_N := \frac{1}{h'(N)} = \frac{N + 1}{A (\log(N + 1))^{A - 1}}$, $x_N := \frac{N}{\Delta_N} \sim A (\log N)^{A - 1}$, $x_0 := \lceil e^{A - 1} \rceil$.

In both families, $h''(x) < 0$ on $[x_0, \infty)$ (strictly concave), $\Delta_N \to \infty$, $x_N \to \infty$, and $\eta_N := x_N^{-1} + \Delta_N^{-1} \to 0$ (specifically, $\eta_N \asymp N^{-\beta} + N^{\beta - 1}$ in Family I and $\eta_N \asymp (\log N)^{1 - A}$ in Family II).

*Step 1: Laguerre moment asymptotics.* Let $I_r(N) := \frac{1}{\Delta_N v_N} \sum_{t=0}^N \left(\frac{t}{\Delta_N}\right)^r v_{N - t}$ for fixed $r \ge 0$.
- By concavity of $h$ on $[x_0, N]$, $h(N - t) - h(N) \le -h'(N) t = -t / \Delta_N$ for all $0 \le t \le N - x_0$.
- For $0 \le t \le N / 2$ (and $N \ge 2 x_0$), Taylor's theorem gives
  $$0 \le \frac{t}{\Delta_N} - \bigl(h(N) - h(N - t)\bigr) \le \frac{t^2}{2} \sup_{s \in [N/2, N]} |h''(s)| \le \frac{C_1 t^2}{\Delta_N N} = C_1 \frac{(t/\Delta_N)^2}{x_N},$$
  since $\sup_{[N/2, N]} |h''(s)| \le 2 C_1 / (\Delta_N N)$ in both families (for Family I, $2^{2-\beta}(1-\beta) \beta N^{\beta - 2} = 2^{2-\beta}(1-\beta) / (\Delta_N N)$; for Family II, $4 A (\log(N+1))^{A-1}/(N+1)^2 = 4 / (\Delta_N (N+1))$). Using $0 \le 1 - e^{-y} \le y$ ($y \ge 0$),
  $$0 \le e^{-t/\Delta_N} - \frac{v_{N - t}}{v_N} \le C_1 x_N^{-1} \left(\frac{t}{\Delta_N}\right)^2 e^{-t/\Delta_N} \qquad (0 \le t \le N/2).$$
- For $N/2 < t \le N - x_0$, both $v_{N-t}/v_N$ and $e^{-t/\Delta_N}$ are $\le e^{-t/\Delta_N} \le e^{-x_N / 2}$, so their contribution to $I_r(N)$ is $O_r(x_N^{r+1} e^{-x_N / 2}) = O_r(x_N^{-1})$. For $N - x_0 < t \le N$ (finitely many indices $k < x_0$), $v_k / v_N = O(e^{-h(N)})$, negligible.
- Finally, comparing the Riemann sum $\frac{1}{\Delta_N} \sum_{t=0}^\infty g_r(t / \Delta_N)$ of $g_r(u) := u^r e^{-u}$ against $\int_0^\infty u^r e^{-u} du = r!$ via the Mean Value Theorem on each interval $[t/\Delta_N, (t+1)/\Delta_N]$ gives error at most $\Delta_N^{-1} \int_0^\infty |g_r'(u)| du = O_r(\Delta_N^{-1})$.
Combining these three bounds yields
$$I_r(N) = r! + O_r(\eta_N) \qquad (\forall r \ge 0).$$

*Step 2: Exact polynomial asymptotics for $R_{N, m}$ (proving Part 1).* Expand $P_{N, m}(N - t) = \frac{1}{\Delta_N v_N} \sum_{j=0}^{m-1} \gamma_{N, j} (t/\Delta_N)^j$. The $m$ constraints $\sum_{k=0}^N ((N - k)/\Delta_N)^i P_{N, m}(k) v_k = (N/\Delta_N)^i = x_N^i$ ($0 \le i \le m - 1$) take the matrix form $H_N \boldsymbol{\gamma}_N = (1, x_N, \dots, x_N^{m-1})^T$, where $(H_N)_{i, j} = I_{i + j}(N) = (i + j)! + O(\eta_N)$. The limit matrix $H_\infty = ((i + j)!)_{0 \le i, j \le m - 1}$ is the Gram matrix of $\{1, u, \dots, u^{m-1}\}$ in $L^2([0, \infty), e^{-u} du)$, hence strictly positive definite. Thus $H_N^{-1} = H_\infty^{-1} + O(\eta_N)$, and
$$\boldsymbol{\gamma}_N = x_N^{m-1} \Bigl( H_\infty^{-1} \mathbf{e}_{m-1} + O(\eta_N) \Bigr),$$
where $\mathbf{e}_{m-1} = (0, \dots, 0, 1)^T$. Let $Q_\infty(u) := \sum_{j=0}^{m-1} (H_\infty^{-1} \mathbf{e}_{m-1})_j u^j$. By definition, $\int_0^\infty u^i Q_\infty(u) e^{-u} du = \delta_{i, m-1}$ for $0 \le i \le m - 1$, so $Q_\infty$ is a scalar multiple of the orthonormal Laguerre polynomial $L_{m-1}(u) = \frac{(-1)^{m-1}}{(m-1)!} u^{m-1} + \cdots$ (normalized by $L_{m-1}(0) = 1$, $\|L_{m-1}\|_{L^2(e^{-u})} = 1$). Since $\int_0^\infty u^{m-1} L_{m-1}(u) e^{-u} du = (-1)^{m-1} (m - 1)!$, we obtain
$$Q_\infty(u) = \frac{(-1)^{m-1}}{(m - 1)!} L_{m-1}(u), \qquad Q_\infty(0) = \frac{(-1)^{m-1}}{(m - 1)!}.$$
Evaluating at $t = 0$ ($k = N$) gives the leading coefficient of $R_{N, m}$:
$$c_{N, N} = P_{N, m}(N) v_N = \frac{\gamma_{N, 0}}{\Delta_N} = (-1)^{m-1} \frac{x_N^{m-1}}{(m - 1)! \, \Delta_N} \bigl(1 + O(\eta_N)\bigr).$$
In Family I, $\frac{x_N^{m-1}}{\Delta_N} = \beta^m N^{m\beta - 1}$.

Now sum $R_{N, m}(z) = \sum_{k=0}^N c_{N, k} z^k$ by parts twice on any compact $K \subset \overline{\mathbb{D}} \setminus \{1\}$ ($\delta := \inf_{z \in K} |1 - z| > 0$). Setting $d_k := c_{N, k} - c_{N, k-1}$:
$$(1 - z) R_{N, m}(z) = c_{N, 0} - c_{N, N} z^{N+1} + \frac{d_1 z - d_N z^{N+1} + \sum_{k=2}^N (d_k - d_{k-1}) z^k}{1 - z}.$$
Write $c_{N, N - t} = g_N(t) := \frac{x_N^{m-1}}{\Delta_N} q_N(t / \Delta_N) \exp(h(N - t) - h(N))$, where $q_N(u) = Q_\infty(u) + O(\eta_N)(1 + u^{m-1})$. On $0 \le t \le N/2$, we have $|h'(N - t)| \le C_2 / \Delta_N$ and $|h''(N - t)| \le C_2 / (\Delta_N N) \le C_2 / \Delta_N^2$ (for large $N$, since $\Delta_N \le N$ in both families). Differentiating $g_N(t)$ twice gives on $[0, N/2]$:
$$|g_N'(t)| \le C_3 \frac{x_N^{m-1}}{\Delta_N^2} (1 + (t/\Delta_N)^{m-1}) e^{-t/\Delta_N}, \qquad |g_N''(t)| \le C_3 \frac{x_N^{m-1}}{\Delta_N^3} (1 + (t/\Delta_N)^{m-1}) e^{-t/\Delta_N}.$$
By the Mean Value Theorem, $|d_N| = |g_N(0) - g_N(1)| = O(x_N^{m-1} / \Delta_N^2)$, and $\sum_{t=0}^{\lfloor N/2 \rfloor - 2} |g_N(t) - 2 g_N(t+1) + g_N(t+2)| \le \sum_{t=0}^{\lfloor N/2 \rfloor} \sup_{[t, t+2]} |g_N''| = O(x_N^{m-1} / \Delta_N^2)$. For $t > N/2 - 2$, $|g_N(t)| = O(N^{2m} e^{-h(N)/2})$ (and $|c_{N, 0}| + |d_1| = O(N^{2m} e^{-h(N)})$). Dividing by $(1 - z)$ yields
$$R_{N, m}(z) = \frac{c_{N, N} z^{N+1}}{z - 1} + O_K\left(\frac{x_N^{m-1}}{\Delta_N^2} + N^{2m} e^{-h(N)}\right),$$
which in Family I gives Part 1 immediately (and also immediately yields the critical $\beta = 1/m$ and supercritical $\beta > 1/m$ cases of Part 2; note $\|R_{N, m}\|_\omega^2 = P_{N, m}(0) = O(N^{2m\beta} e^{-N^\beta}) \to 0$).

*Step 3: General polynomials $f$ in the subcritical Family I ($\beta < 1/m$) and all of Family II ($A > 1$).*
Let $f$ have distinct boundary zeros $\zeta_1, \dots, \zeta_r \in \mathbb{T}$ of multiplicities $m_a \le m$ and distinct outer zeros $\alpha_1, \dots, \alpha_s \in \mathbb{C} \setminus \overline{\mathbb{D}}$ of multiplicities $p_b \ge 1$. Instead of the orthonormal polynomials $\pi_{N, j}$, use the Laguerre-scaled basis of $(f \cdot \mathcal{P}_n)^\perp$:
$$\widehat{e}_{a, j}^{(N)}(z) := \frac{1}{\sqrt{\Delta_N v_N}} \sum_{k=0}^N \left(\frac{N - k}{\Delta_N}\right)^j v_k (\overline{\zeta_a} z)^k \qquad (1 \le a \le r,\; 0 \le j \le m_a - 1),$$
together with $\tilde{\Psi}_{b, j}^{(N)}$ from Proposition 4.1. Let $\widehat{G}_N$ be their Gram matrix:
- *Diagonal boundary blocks ($a = a'$):* $\langle \widehat{e}_{a, j'}^{(N)}, \widehat{e}_{a, j}^{(N)} \rangle_\omega = I_{j + j'}(N) \to (j + j')!$ by Step 1 (the strictly positive-definite Laguerre moment matrix $H_\infty^{(m_a)}$).
- *Off-diagonal boundary blocks ($a \neq a'$, $\xi = \overline{\zeta_a} \zeta_{a'} \in \mathbb{T} \setminus \{1\}$):* Summing by parts once on $\frac{1}{\Delta_N v_N} \sum_{t=0}^N (t/\Delta_N)^{j+j'} v_{N-t} \xi^{N-t}$ and using the derivative bound on $(t/\Delta_N)^{j+j'} v_{N-t}/v_N$ from Step 2 gives $|\langle \widehat{e}_{a, j'}^{(N)}, \widehat{e}_{a', j}^{(N)} \rangle_\omega| = O(\Delta_N^{-1}) \to 0$.
- *Cross blocks:* Writing $t = N - k$,
  $$\left|\langle \widehat{e}_{a, j}^{(N)}, \tilde{\Psi}_{b, j'}^{(N)} \rangle_\omega\right| = \frac{1}{\sqrt{\Delta_N}} \left|\sum_{t=0}^N \left(\frac{t}{\Delta_N}\right)^j t^{j'} \frac{v_{N - t}}{v_N} (\overline{\zeta_a} \alpha_b)^{-t}\right| = O(\Delta_N^{-1/2}) \longrightarrow 0.$$
- *Outer block:* Converges to $H_\infty^{\mathrm{out}}$ by Lemma 4.3(1).

Hence $\widehat{G}_N \to \mathrm{diag}(H_\infty^{(m_1)}, \dots, H_\infty^{(m_r)}, H_\infty^{\mathrm{out}})$ has uniformly bounded inverse. The right-hand side entries are $\widehat{b}_{a, j} = \frac{x_N^j}{\sqrt{\Delta_N v_N}} = O(x_N^{m-1} (\Delta_N v_N)^{-1/2})$ and $\tilde{b}_{b, j} = \frac{N^j}{\sqrt{v_N} \alpha_b^N}$. Using the block structure of $\widehat{G}_N$ (specifically, the cross block has norm $O(\Delta_N^{-1/2})$), solving $\widehat{G}_N (\widehat{\lambda}, \tilde{\mu})^T = (\widehat{\mathbf{b}}, \tilde{\mathbf{b}})^T$ yields:
$$|\widehat{\lambda}_{a, j}| = O\left(\frac{x_N^{m-1}}{\sqrt{\Delta_N v_N}}\right), \qquad |\tilde{\mu}_{b, j}| = O\left(\frac{N^{p_{\max}-1}}{\sqrt{v_N} \rho^N} + \frac{1}{\sqrt{\Delta_N}} \cdot \frac{x_N^{m-1}}{\sqrt{\Delta_N v_N}}\right) = O\left(\frac{x_N^{m-1}}{\Delta_N \sqrt{v_N}}\right).$$
Now evaluate on any compact $K \subset \overline{\mathbb{D}} \setminus Z(f)$:
- For each boundary mode, summing by parts once on $\widehat{e}_{a, j}^{(N)}(z)$ gives $\sup_{z \in K} |\widehat{e}_{a, j}^{(N)}(z)| = O_K(\sqrt{v_N / \Delta_N})$. Multiplying by $|\widehat{\lambda}_{a, j}|$ yields $O_K(x_N^{m-1} / \Delta_N)$.
- For each outer mode, Lemma 4.3(2) gives $\|\tilde{\Psi}_{b, j}^{(N)}\|_{A(\mathbb{T})} \le C_{\mathrm{out}} \sqrt{v_N}$. Multiplying by $|\tilde{\mu}_{b, j}|$ again yields $O(x_N^{m-1} / \Delta_N)$.

Thus $\sup_{z \in K} |1 - q_n(z) f(z)| = O_{f, K}(x_N^{m-1} / \Delta_N)$. In Family I, $x_N^{m-1}/\Delta_N = \beta^m N^{m\beta - 1} \to 0$ whenever $\beta < 1/m$. In Family II, $x_N^{m-1}/\Delta_N \asymp (\log N)^{m(A-1)} / N \to 0$ for **every** $m \ge 1$ and $A > 1$. Finally, in Family II for $m \ge 2$, $\|R_{N, m}\|_{A(\mathbb{T})} \ge c_m x_N^{m-1} \asymp (\log N)^{(m-1)(A-1)} \to \infty$ (and $\Lambda_{N, m}(\omega) \ge \|R_{N, m}\|_{A(\mathbb{T})} \to \infty$, since $\|R_{N, m}\|_{A(\mathbb{T})} = \sum |P_{N, m}(k)| v_k \le \|P_{N, m}\|_{L^2(\nu_N)} \sqrt{S_N} = \Lambda_{N, m}(\omega)$). $\square$

---

## 8. Proof of Theorem 5: Asymptotically Isometric Instability

### Theorem 5 (Failure of Norm-Equivalence Invariance for Multiple Zeros)
Let $\omega_k^{(0)} := \exp\bigl(-(\log(k + 1))^2\bigr) \in \mathcal{W}$ (for which $1 - q_n f \to 0$ uniformly on compact subsets of $\overline{\mathbb{D}} \setminus Z(f)$ for **every** polynomial $f$ with $Z(f) \subset \mathbb{C} \setminus \mathbb{D}$ by Theorem 4(3)). There exists an explicit weight sequence $\tilde{\omega} \in \mathcal{W}$ satisfying
$$\lim_{k \to \infty} \frac{\tilde{\omega}_k}{\omega_k^{(0)}} = 1$$
(so $H^2_{\tilde{\omega}} = H^2_{\omega^{(0)}}$ as sets with asymptotically isometric norms) such that for $f(z) = (1 - z)^2$, the OPAs $\tilde{q}_n$ of $1/f$ in $H^2_{\tilde{\omega}}$ satisfy
$$\limsup_{n \to \infty} |1 - \tilde{q}_n(-1)(1 - (-1))^2| = +\infty.$$

**Proof.** Set $v_k^{(0)} := 1 / \omega_k^{(0)} = \exp((\log(k + 1))^2)$. For any integer $N \ge 100$, let $\Delta(N) := \frac{N + 1}{2 \log(N + 1)}$, $x(N) := \frac{N}{\Delta(N)}$, $M(N) := \lceil N - 10 \Delta(N) \rceil$, $k^*(N) := \lfloor N - \Delta(N) \rfloor$, and $\varepsilon(N) := (\log(N + 1))^{-1/2}$.

Choose an increasing sequence of integers $N_1 < N_2 < N_3 < \dots$ recursively such that $N_1 \ge e^{16}$ (so $\varepsilon(N_r) \le 1/4$ and $M(N_r) > N_r / 2$ for all $r \ge 1$) and for every $r \ge 2$:
1. $N_{r - 1} < M(N_r)$ (so the intervals $J_r := [M(N_r), N_r]$ are pairwise disjoint and avoid $0$), and
2. $\sum_{k=0}^{N_{r - 1}} v_k^{(0)} \le N_r^{-4} v_{N_r}^{(0)}$ (possible because $v_N^{(0)}$ grows faster than every power of $N$).

Define the explicit perturbation sequence
$$\eta_k := \begin{cases} -\varepsilon(N_r) & \text{if } k \in (k^*(N_r), N_r] \text{ for some } r \ge 1, \\ +\varepsilon(N_r) & \text{if } k \in [M(N_r), k^*(N_r)] \text{ for some } r \ge 1, \\ 0 & \text{otherwise,} \end{cases}$$
and set $\tilde{v}_k := v_k^{(0)} \bigl(1 + \eta_k (-1)^k\bigr)$, $\tilde{\omega}_k := 1 / \tilde{v}_k$.

*Step 1: Standing assumptions and asymptotic equivalence.* Since $0 \notin \bigcup J_r$, $\eta_0 = 0$ and $\tilde{\omega}_0 = 1$. Since $|\eta_k| \le 1/4$, $\tilde{\omega}_k > 0$ for all $k$. Because $\sup_{k \ge M(N_r)} |\eta_k| = \varepsilon(N_r) \to 0$, we have $\tilde{\omega}_k / \omega_k^{(0)} = (1 + \eta_k (-1)^k)^{-1} \to 1$. Consequently, $\tilde{\omega}_k / \tilde{\omega}_{k+1} = (\omega_k^{(0)} / \omega_{k+1}^{(0)}) \cdot \frac{\tilde{\omega}_k / \omega_k^{(0)}}{\tilde{\omega}_{k+1} / \omega_{k+1}^{(0)}} \to 1$, so $\tilde{\omega} \in \mathcal{W}$.

*Step 2: Moment perturbation at $N = N_r$.* Abbreviate $\Delta_r := \Delta(N_r)$, $x_r := x(N_r) \sim 2 \log N_r$, $\varepsilon_r := \varepsilon(N_r)$, $M_r := M(N_r)$, $k_r^* := k^*(N_r)$, and $u_k := (N_r - k)/\Delta_r$. For each $j \in \{0, 1, 2\}$, let $\tilde{I}_j(N_r)$ and $I_j^{(0)}(N_r)$ be the scaled moments of $\tilde{v}$ and $v^{(0)}$. Their difference splits as
$$\tilde{I}_j(N_r) - I_j^{(0)}(N_r) = \frac{1}{\Delta_r v_{N_r}^{(0)}} \left( \sum_{k=0}^{N_{r-1}} + \sum_{k=M_r}^{k_r^*} + \sum_{k=k_r^*+1}^{N_r} \right) u_k^j v_k^{(0)} \eta_k (-1)^k.$$
- By property (2), the first sum is bounded in magnitude by $\frac{x_r^2}{\Delta_r v_{N_r}^{(0)}} \sum_{k=0}^{N_{r-1}} v_k^{(0)} \le \frac{x_r^2}{\Delta_r N_r^4} = O(N_r^{-4})$.
- On each of the two sub-intervals $[M_r, k_r^*]$ and $[k_r^* + 1, N_r]$, $\eta_k$ is constant ($\pm \varepsilon_r$). For $j \in \{0, 1, 2\}$, the sequence $w_k := u_k^j v_k^{(0)}$ on $J_r$ has total variation $\sum_{k = M_r + 1}^{N_r} |w_k - w_{k-1}| = O(v_{N_r}^{(0)})$ (since $|(d/dt)((t/\Delta_r)^j e^{h(N_r - t) - h(N_r)})| \le C \Delta_r^{-1} (1 + (t/\Delta_r)^2) e^{-t/\Delta_r}$). By alternating summation by parts, $\left|\sum_{k=a}^b w_k (-1)^k\right| \le \frac{1}{2}(|w_a| + |w_b| + \sum_{k=a+1}^b |w_k - w_{k-1}|) = O(v_{N_r}^{(0)})$. Multiplying by $\varepsilon_r / (\Delta_r v_{N_r}^{(0)})$ bounds both sums by $O(\varepsilon_r / \Delta_r) = O(\sqrt{\log N_r} / N_r)$.

Therefore $\|\tilde{H}_{N_r} - H_{N_r}^{(0)}\| = O(\sqrt{\log N_r} / N_r)$. Combining with Step 1 of Theorem 4 ($H_{N_r}^{(0)} = H_\infty + O((\log N_r)^{-1})$, where $H_\infty = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$ and $H_\infty^{-1} \mathbf{e}_1 = (-1, 1)^T$), the perturbed polynomial $\tilde{P}_{N_r, 2}(N_r - \Delta_r u)$ satisfies
$$\tilde{P}_{N_r, 2}(N_r - \Delta_r u) = \frac{x_r}{\Delta_r v_{N_r}^{(0)}} \Bigl( (u - 1) + O\bigl((\log N_r)^{-1}\bigr)(1 + u) \Bigr).$$

*Step 3: Blow-up at $z = -1$.* Expanding $\tilde{v}_k (-1)^k = v_k^{(0)} (-1)^k + v_k^{(0)} \eta_k$:
$$\tilde{R}_{N_r, 2}(-1) = \sum_{k=0}^{N_r} \tilde{P}_{N_r, 2}(k) v_k^{(0)} (-1)^k + \sum_{k=0}^{N_r} \tilde{P}_{N_r, 2}(k) v_k^{(0)} \eta_k.$$
- By summation by parts once (exactly as in Step 2 of Theorem 4), the first sum is $O(x_r / \Delta_r) = O((\log N_r)^2 / N_r) \to 0$.
- In the second sum, the contribution of $k \le N_{r-1}$ is bounded by $O(x_r N_r / (\Delta_r N_r^4)) = O(N_r^{-3}) \to 0$. On $J_r = [M_r, N_r]$, we have $u_k < 1$ on $(k_r^*, N_r]$ (where $\eta_k = -\varepsilon_r$) and $u_k \ge 1$ on $[M_r, k_r^*]$ (where $\eta_k = +\varepsilon_r$), so $\eta_k (u_k - 1) = \varepsilon_r |u_k - 1| \ge 0$ everywhere on $J_r$! Therefore, approximating the Riemann sum on $[0, 10]$ (using the same concavity/Taylor estimate as Theorem 4, Step 1):
  $$\sum_{k \in J_r} \tilde{P}_{N_r, 2}(k) v_k^{(0)} \eta_k = \varepsilon_r x_r \left( \int_0^{10} |u - 1| e^{-u} \, du + O\bigl((\log N_r)^{-1}\bigr) \right).$$
Evaluating the elementary integral:
$$\int_0^{10} |u - 1| e^{-u} \, du = \int_0^1 (1 - u) e^{-u} \, du + \int_1^{10} (u - 1) e^{-u} \, du = \frac{1}{e} + \left(\frac{1}{e} - 10 e^{-10}\right) = \frac{2}{e} - 10 e^{-10} > 0.735.$$
Since $\varepsilon_r x_r = \frac{N_r}{\Delta_r \sqrt{\log(N_r + 1)}} = 2 \sqrt{\log(N_r + 1)} \bigl(1 + O(N_r^{-1})\bigr)$, we conclude
$$\tilde{R}_{N_r, 2}(-1) = 2 \left(\frac{2}{e} - 10 e^{-10}\right) \sqrt{\log(N_r + 1)} \, \Bigl(1 + O\bigl((\log N_r)^{-1}\bigr)\Bigr) \longrightarrow +\infty$$
as $r \to \infty$. $\square$

---

## 9. Computational Verification & Honest Scope

### Computational Verification (`verify.py`)
The standalone standard-library script `verify.py` passes `python -O -W error` with zero `assert` statements and confirms:
1. **Check 1 (Exact Rational Identity):** Using `fractions.Fraction`, verifies that the Euler-operator Riesz-representer Gram formula (Proposition 4.1) reproduces the exact OPA normal-equation residual $1 - q_n f$ to zero error on non-monotone rational weights for both $f(z) = (1 - z)^2 (1 - z/2)$ and $f(z) = (1 - z)(1 + z)$.
2. **Check 2 (Theorem 1):** Confirms uniform decay and bounded Wiener norm for simple zeros (boundary + outer) on non-monotone oscillating and stretched-exponential weights, confirms $r_n(0) \to 6/\pi^2$ on $\mathcal{D}_2$ ($\sum \omega_k^{-1} < \infty$), and confirms exponential decay on $\overline{\mathbb{D}}$ for pure outer zeros on $\mathcal{D}_2$.
3. **Check 3 (Theorems 2 & 3):** Confirms uniform boundedness of $\Lambda_{N, 3}(\omega)$, off-diagonal Gram decoupling, bounded Wiener norm, and uniform boundary decay for $f(z) = (1 - z)^3 (1 + z)^2 (1 - z/2)^2$ across $\mathcal{D}_1$, $H^2$, $A^2$, $\mathcal{D}_{-2}$, and a non-monotone doubling weight.
4. **Check 4 (Theorem 4):** Confirms the exact Laguerre asymptotic formula of Theorem 4(1) to within $2\text{--}4\%$ at $N = 6000$ across $(m, \beta) \in \{(1, 0.5), (2, 0.5), (2, 0.7), (3, 0.5)\}$ (note that relative convergence near the critical exponent $\beta = 1/m$ is slow, e.g., still $\approx 19\%$ at $N = 64{,}000$ for $m = 3, \beta = 1/3$, as predicted by the $O(N^{-\beta})$ error term), verifies the critical limit $1/(4|z - 1|)$ at $\beta = 1/2, m = 2$, verifies supercritical blow-up on $\mathbb{T} \setminus \{1\}$ alongside $H^2_\omega$-norm $< 10^{-40}$, verifies subcritical multi-zero convergence for $\beta = 1/3 < 1/2$, and verifies $m = 1, 2, 3$ convergence for $\omega_k = e^{-(\log(k+1))^2}$ despite growing Wiener norm $\|R_{N, 2}\|_{A(\mathbb{T})} \to \infty$.
5. **Check 5 (Theorem 5, illustrative scales):** Constructs one single global perturbed weight $\tilde{\omega}$ on illustrative disjoint scales $N \in \{600, 3000, 15000, 75000\}$ (smaller than the asymptotic proof thresholds $N_1 \ge e^{16}$ and condition (2), confirming that the predicted growth mechanism already manifests at practical degrees) with $\tilde{\omega}_0 = 1$ and decaying $\max_{k \ge M_r} |\tilde{\omega}_k / \omega_k^{(0)} - 1|$, verifying unperturbed $|R_{N_r, 2}^{(0)}(-1)| \to 0$ ($< 4 \times 10^{-3}$) while globally perturbed $\tilde{R}_{N_r, 2}(-1)$ grows monotonically past $+5.2$ matching $2(2/e - 10 e^{-10})\sqrt{\log(N_r + 1)}$.

### Scope & Remaining Open Question
- **Completely resolved here:**
  1. All **simple-zero** polynomials ($Z(f) \subset \mathbb{C} \setminus \mathbb{D}$) across **all** weights $\omega \in \mathcal{W}$ ($\iff \sum \omega_k^{-1} = \infty$, removing both monotonicity and the $\sqrt{n}$-ratio condition of Acuaviva–Seco 2022; necessity credits Fricain–Mashreghi–Seco 2014).
  2. All **arbitrary-multiplicity** polynomials ($Z(f) \subset \mathbb{C} \setminus \mathbb{D}$) across all **non-decreasing** and all **doubling** weights $\omega \in \mathcal{W}$ ($\iff \sum \omega_k^{-1} = \infty$, in particular all $\mathcal{D}_\alpha$ iff $\alpha \le 1$, resolving the higher-multiplicity case left open by Bénéteau–Manolaki–Seco 2021).
  3. Exact stretched-exponential multiplicity trichotomy at $\beta = 1/m$ for $\omega_k = e^{-k^\beta}$, universal convergence for $\omega_k = e^{-(\log(k+1))^A}$ ($A > 1$), and asymptotically isometric instability for $m \ge 2$ (Theorem 5).
- **Remaining open question:** A general necessary-and-sufficient characterization of all weights $\omega \in \mathcal{W}$ (including non-doubling weights with unbounded Wiener norm) yielding uniform boundary convergence for polynomials with multiple boundary zeros ($m \ge 2$) remains open; Theorem 5 shows that no purely growth-rate or renorming-invariant condition can capture it.
