# Tightness Bounds for Volume Sampling vs. Optimal Column Subset Selection (`FORM-21771`, Problem 4.7)

## 1. Problem Identification and Verbatim Primary Source

- **Catalog ID:** `FORM-21771` (`unsolvedscience.org` / `Okidoki9903/unsolved-science`)
- **Primary Source:** N. Amsel, T. Chen, A. Damle, D. Kressner, M. Lindsey, R. A. Meyer, C. Musco, Y. Nakatsukasa, R. Peng, A. Townsend, J. A. Tropp, et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394 (February 2026), Section 4.3 (*Clarifying relations between volume sampling and optimal subset selection*, Problem 4.7; scribe: Mark Fornace).
- **Verbatim Statement (from `working_c.tex` of arXiv:2602.05394):**
  > Consider $n$ positive real numbers $\lambda$, and consider the set of all $n \times n$ orthonormal matrices $S$. Prove a tightness bound(s) between the (1) trace error of the optimal column subset selection of the worst case matrix $K$ possessing eigenvalues $\lambda$:
  > $$
  > x_k(\lambda) := \max_{V \in S} \min_{\mathcal{I} \subset [n],\, |\mathcal{I}| = k} \mathrm{Tr}\!\left[K - K_{:,\mathcal{I}} K_{\mathcal{I},\mathcal{I}}^{-1} K_{\mathcal{I},:} \Big|_{K = V^\top \mathrm{diag}(\lambda) V}\right]
  > $$
  > and (2) the objective yielded by volume sampling any such $K$:
  > $$
  > y_k(\lambda) := \left(\mathbb{E}_{\mathcal{I} \sim k\text{-}\mathrm{DPP}(K)} \mathrm{Tr}\!\left[K - K_{:,\mathcal{I}} K_{\mathcal{I},\mathcal{I}}^{-1} K_{\mathcal{I},:}\right]\right)\Big|_{K = \mathrm{diag}(\lambda)} = (k+1)\frac{e_{k+1}(\lambda)}{e_k(\lambda)}
  > $$
  > which is dependent on $\lambda$ alone in terms of the elementary symmetric polynomials $e_k$ [Guruswami–Sinop 2012].

Fornace notes in the accompanying motivation that for $k = n - 1$, Schur–Horn on $L = K^{-1}$ gives $x_{n-1}(\lambda) = y_{n-1}(\lambda)$ for every $\lambda \in \mathbb{R}_{>0}^n$, and adds: *"However, what happens for other $k$ is unclear, although limited empirical investigation indicates that the two quantities are usually quite close."*

---

## 2. Seven-Layer Prior-Art Audit

1. **Local repository branches (`D:\conjectures_tmp\unsolved-science-fork`):** Checked `git branch --list` (56 branches); zero branches reference `FORM-21771` or Fornace.
2. **GitHub PR search on `Okidoki9903/unsolved-science`:** Checked `FORM-21771`, `Fornace`, `volume sampling`, `2602.05394`. Two PRs match `FORM-21771`: `#1853` (bulk catalog ingestion) and `#2329` (solution to an unrelated matrix-sign-function equioscillation problem in Section 6). Zero PRs touch Problem 4.7.
3. **Verbatim source verification (`arXiv:2602.05394`):** Downloaded LaTeX source (`working_c.tex`), which maintains inline `\begin{update}` blocks through mid/late 2026 (including arXiv:2607.19282 solving Problem 4.6 and arXiv:2607.053xx). Problem 4.7 carries **no** `\begin{update}` block.
4. **arXiv literature check (2012–2026):** Checked Deshpande–Rademacher (2010), Guruswami–Sinop (SODA 2012), Avron–Boutsidis (SIAM J. Matrix Anal. Appl. 2013, arXiv:1201.0127), Cortinovis–Kressner (SIMAX 2020), Fornace–Lindsey (2024–2025). The classical existential upper bound for $\min_{|\mathcal{I}|=k} \|U_{\mathcal{I}}^{-1}\|_F^2$ over $U \in V_{n,k}$ has remained $k(n - k + 1)$ since Avron–Boutsidis (2013); no general $(n, k, \lambda)$ improvement or equality dichotomy for $x_k(\lambda)/y_k(\lambda)$ exists in the arXiv literature.
5. **Zenodo / DataCite check (`10.5281` prefix):** Queried `Fornace volume sampling`, `volume sampling optimal subset selection Nystrom`, and `2602.05394`. Found F. Zampaglione (`10.5281/zenodo.24409674`, v3, Nov 21, 2026; earliest record Aug 13, 2026), whose Note 3 (*"Volume sampling and optimal column selection for $k=1$"*) proves $x_1(\lambda) = y_1(\lambda)$ for all $n \ge 2$ and $\lambda > 0$ by the same trace-zero Schur–Horn argument on $K^2 - c K$. We explicitly credit Zampaglione for the $k = 1$ equality (and Amsel et al. for $k = n - 1$).
6. **OpenAlex / Crossref / Web check (2015–2026):** Confirmed (including Kozyrev–Osinsky, `arXiv:2610.08576`, Oct 2026, which still describes $k(n-k+1)$ as the tightest known achievable upper bound) that no prior proof exists for the universal lower bound $\frac{n}{(k+1)(n-k)}$, the strict interior separation $2 \le k \le n - 2$, the $\frac{2}{3} k(n-k) + \frac{1}{3}\min(k, n-k)$ Grassmannian–Johnson Rayleigh bound beating Avron–Boutsidis (2013), or the exact value $F(4, 2) = 3 + \sqrt{5}$.
7. **Conclusion:** While the boundary equalities $k = n - 1$ (Amsel et al.) and $k = 1$ (Zampaglione, `zenodo.24409674`) are known, our main new contributions are the general-$(n, k, \lambda)$ lower bound (Theorem 1), the strict interior separation for all $2 \le k \le n - 2$ completing the equality dichotomy (Theorem 2), the sharp Grassmannian–Johnson Rayleigh bound improving $k(n-k+1)$ by an asymptotic factor of $2/3$ (Theorem 3), and the spiked-limit analysis, exact infinite families $F(3m,2) = 4m$, $F(3m, 3m-2) = 7m-4$, and exact optimum $F(4,2) = 3 + \sqrt{5}$ (Theorem 4).

---

## 3. Notation and Main Results

Fix integers $n \ge 2$ and $1 \le k \le n - 1$, and let $\lambda = (\lambda_1, \dots, \lambda_n) \in \mathbb{R}_{>0}^n$ ordered $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n > 0$. Let $O(n)$ denote the group of $n \times n$ real orthogonal matrices and $V_{n,k} = \{U \in \mathbb{R}^{n \times k} : U^\top U = I_k\}$ the real Stiefel manifold. For $K \in \mathrm{SPD}_n(\mathbb{R})$ and $\mathcal{I} \subset [n]$ with $|\mathcal{I}| = k$, write
$$
E_K(\mathcal{I}) := \mathrm{Tr}\!\left(K - K_{:,\mathcal{I}} K_{\mathcal{I},\mathcal{I}}^{-1} K_{\mathcal{I},:}\right).
$$
Let $J(n, k)$ denote the Johnson graph with vertex set $\binom{[n]}{k}$, edges $\mathcal{I} \sim \mathcal{I}' \iff |\mathcal{I} \cap \mathcal{I}'| = k - 1$, and adjacency matrix $A_{J(n,k)}$ (which is $k(n-k)$-regular). Define the Stiefel minimax constant and its shifted Johnson-graph counterpart:
$$
F(n, k) := \max_{U \in V_{n,k}} \min_{|\mathcal{I}| = k} \|U_{\mathcal{I}}^{-1}\|_F^2, \qquad G(n, k) := F(n, k) - k,
$$
where $\|U_{\mathcal{I}}^{-1}\|_F^2 := +\infty$ whenever $\det(U_{\mathcal{I}}) = 0$. For $U \in V_{n,k}$, define its squared Plücker vector $w_U \in \mathbb{R}_{\ge 0}^{\binom{n}{k}}$ by $w_U(\mathcal{I}) := \det(U_{\mathcal{I}})^2$. Let $H_m(\lambda_1, \dots, \lambda_m) := m / \sum_{i=1}^m \lambda_i^{-1}$ denote the harmonic mean of the $m$ largest eigenvalues.

### Summary of Main Theorems

- **Theorem 1 (Universal Two-Sided Tightness Bound for All $(n, k, \lambda)$).** For all $n \ge 2$, $1 \le k \le n - 1$, and $\lambda_1 \ge \dots \ge \lambda_n > 0$,
  $$
  \frac{n}{(k + 1)(n - k)}\, y_k(\lambda) \;\le\; H_{k+1}(\lambda_1, \dots, \lambda_{k+1}) + \sum_{j = k + 2}^n \lambda_j \;\le\; x_k(\lambda) \;\le\; y_k(\lambda).
  $$
  This strictly improves the trivial Eckart–Young lower bound $\frac{1}{k+1} y_k(\lambda)$ by the factor $\frac{n}{n-k}$ for every $n, k, \lambda$ (a $\Theta(n)$-fold improvement when $n - k = O(1)$), and collapses to exact equality $x_{n-1}(\lambda) = y_{n-1}(\lambda)$ at $k = n - 1$.

- **Theorem 2 (Complete Equality Dichotomy).** For every $n \ge 2$ and $1 \le k \le n - 1$,
  $$
  \Big(\forall \lambda \in \mathbb{R}_{>0}^n,\; x_k(\lambda) = y_k(\lambda)\Big) \iff k \in \{1,\; n - 1\}.
  $$
  Here $x_{n-1}(\lambda) = y_{n-1}(\lambda)$ is noted in Amsel et al. (`arXiv:2602.05394`), and $x_1(\lambda) = y_1(\lambda)$ was proved by F. Zampaglione (`10.5281/zenodo.24409674`, Note 3, Aug 2026; a self-contained proof is included below for completeness); the new content is the universal strict separation below $1$ for every interior $2 \le k \le n - 2$ (Theorem 4(2)), completing the dichotomy.

- **Theorem 3 (Sharp Grassmannian–Johnson Rayleigh Bound — Universal Improvement over Avron–Boutsidis).**
  1. *(Exact $k = 2$ Rayleigh maximum.)* For every $m \ge 3$ and every rank-$2$ matrix $U \in \mathbb{R}^{m \times 2}$,
     $$
     \frac{w_U^\top A_{J(m,2)} w_U}{\|w_U\|_2^2} \;\le\; \frac{4}{3} m - 2,
     $$
     with equality attained for every $m \ge 3$ by the equispaced tight frame $u_j = \sqrt{2/m}(\cos(j\pi/m), \sin(j\pi/m))$, $j = 0, \dots, m - 1$ (and for $3 \mid m$ also by the $(m/3)$-fold repeated regular $3$-simplex).
  2. *(General $(n, k)$ Grassmannian–Johnson bound and duality.)* For all $n \ge 4$ and $2 \le k \le n - 2$, we have the exact duality $G(n, k) = G(n, n - k)$, and for every $U \in V_{n,k}$,
     $$
     \min_{|\mathcal{I}| = k} \|U_{\mathcal{I}}^{-1}\|_F^2 \;\le\; k + \frac{w_U^\top A_{J(n,k)} w_U}{\|w_U\|_2^2} \;\le\; k + \frac{2}{3} k(n - k) + \frac{1}{3}\min(k, n - k).
     $$
     This strictly improves the classical volume-sampling / max-volume bound $k(n - k + 1) = k + k(n - k)$ (Deshpande–Rademacher 2010; Avron–Boutsidis 2013) by an asymptotic factor of $2/3$ for every $2 \le k \le n - 2$. Moreover, the Rayleigh quotient bound $\frac{2}{3} k(n - k) + \frac{1}{3}\min(k, n - k)$ is **exact** for all $(n, 2)$, all $(n, n - 2)$, and also at $(n, k) = (6, 3)$, where the $6$-line icosahedral equiangular tight frame attains Rayleigh quotient $7$.

- **Theorem 4 (Spiked-Spectrum Limit, Universal Strict Gap $< 1$, Exact Infinite Families, and $(4, 2)$ Extremizer).** Let $\lambda^{(M+1)} = (\underbrace{M + 1, \dots, M + 1}_k, \underbrace{1, \dots, 1}_{n - k})$ for $M > 0$. Then:
  1. For every $M > 0$, $x_k(\lambda^{(M+1)}) \le (n - 2k) + F(n, k) = (n - k) + G(n, k)$, and
     $$
     \lim_{M \to \infty} x_k(\lambda^{(M+1)}) = (n - k) + G(n, k), \qquad \lim_{M \to \infty} y_k(\lambda^{(M+1)}) = (k + 1)(n - k).
     $$
  2. For every $n \ge 4$ and $2 \le k \le n - 2$,
     $$
     \inf_{\lambda \in \mathbb{R}_{>0}^n} \frac{x_k(\lambda)}{y_k(\lambda)} \;\le\; \lim_{M \to \infty} \frac{x_k(\lambda^{(M+1)})}{y_k(\lambda^{(M+1)})} \;\le\; \frac{2}{3} + \frac{1}{3(k + 1)} + \frac{\min(k, n - k)}{3(k + 1)(n - k)} \;\le\; \frac{2}{3} + \frac{2}{3(k + 1)} \;\le\; \frac{8}{9} < 1.
     $$
  3. *(Balanced repeated-simplex lower bound and exact infinite families.)* For all $n \ge k + 1$,
     $$
     F(n, k) \ge 2\left(n - \left\lceil \frac{n}{k + 1} \right\rceil\right), \qquad G(n, k) \ge \max\!\left\{2n - k - 2\left\lceil \frac{n}{k + 1} \right\rceil,\; n + k - 2\left\lceil \frac{n}{n - k + 1} \right\rceil\right\}.
     $$
     In particular, for every integer $m \ge 2$,
     $$
     F(3m, 2) = 4m, \qquad F(3m, 3m - 2) = 7m - 4,
     $$
     yielding exact spiked-limit Fornace ratios
     $$
     \lim_{M \to \infty} \frac{x_2(\lambda^{(M+1)})}{y_2(\lambda^{(M+1)})} = \frac{7m - 4}{9m - 6} \;\xrightarrow{m\to\infty}\; \frac{7}{9}, \qquad \lim_{M \to \infty} \frac{x_{3m-2}(\lambda^{(M+1)})}{y_{3m-2}(\lambda^{(M+1)})} = \frac{2m}{3m - 1} \;\xrightarrow{m\to\infty}\; \frac{2}{3}.
     $$
  4. *(Exact $(4, 2)$ golden-ratio optimum.)* $F(4, 2) = 3 + \sqrt{5}$ and $\lim_{M \to \infty} \frac{x_2(\lambda^{(M+1)})}{y_2(\lambda^{(M+1)})} = \frac{3 + \sqrt{5}}{6} \approx 0.872678$.

---

## 4. Complete Proofs

### 4.1. Preliminaries: Exact Schur-Complement Identities and Attainment

**Lemma 1 (Schur-Complement Identities and Attainment).** Let $K \in \mathrm{SPD}_n(\mathbb{R})$ with $L := K^{-1}$, and let $\mathcal{I} \subset [n]$ with $|\mathcal{I}| = k$ and $\mathcal{J} := [n] \setminus \mathcal{I}$.
1. $E_K(\mathcal{I}) = \mathrm{Tr}\!\left((L_{\mathcal{J},\mathcal{J}})^{-1}\right) = \sum_{j \in \mathcal{J}} \frac{\det(K_{\mathcal{I} \cup \{j\}, \mathcal{I} \cup \{j\}})}{\det(K_{\mathcal{I},\mathcal{I}})}$.
2. For every $\mathcal{I}$, $E_K(\mathcal{I}) \ge \sum_{j \in \mathcal{J}} (L_{jj})^{-1}$.
3. For every $\lambda \in \mathbb{R}_{>0}^n$, $x_k(\lambda)$ is attained by some $V \in O(n)$ and satisfies $x_k(\lambda) \le y_k(\lambda)$.
4. For every $n \ge 2$ and $1 \le k \le n - 1$, $F(n, k)$ is attained by some $U \in V_{n,k}$.

*Proof.*
(1) Partition $K = \begin{pmatrix} K_{\mathcal{I},\mathcal{I}} & K_{\mathcal{I},\mathcal{J}} \\ K_{\mathcal{J},\mathcal{I}} & K_{\mathcal{J},\mathcal{J}} \end{pmatrix}$ after permuting indices. The Nyström residual $S := K - K_{:,\mathcal{I}} K_{\mathcal{I},\mathcal{I}}^{-1} K_{\mathcal{I},:}$ vanishes on rows/columns in $\mathcal{I}$ and equals the Schur complement $S_{\mathcal{J},\mathcal{J}} = K_{\mathcal{J},\mathcal{J}} - K_{\mathcal{J},\mathcal{I}} K_{\mathcal{I},\mathcal{I}}^{-1} K_{\mathcal{I},\mathcal{J}}$ on $\mathcal{J}$. By block matrix inversion, $S_{\mathcal{J},\mathcal{J}} = (L_{\mathcal{J},\mathcal{J}})^{-1}$, so $E_K(\mathcal{I}) = \mathrm{Tr}(S_{\mathcal{J},\mathcal{J}}) = \mathrm{Tr}((L_{\mathcal{J},\mathcal{J}})^{-1})$. Moreover, the $j$-th diagonal entry of $S_{\mathcal{J},\mathcal{J}}$ is the $1 \times 1$ Schur complement $K_{jj} - K_{j,\mathcal{I}} K_{\mathcal{I},\mathcal{I}}^{-1} K_{\mathcal{I},j} = \det(K_{\mathcal{I}\cup\{j\},\mathcal{I}\cup\{j\}}) / \det(K_{\mathcal{I},\mathcal{I}})$; summing over $j \in \mathcal{J}$ yields the second identity.

(2) For any $A \in \mathrm{SPD}_r(\mathbb{R})$ and any coordinate $a \in [r]$, applying block inversion to the $1 \times 1$ block $\{a\}$ gives $(A^{-1})_{aa} = (A_{aa} - A_{a,\bar{a}} A_{\bar{a},\bar{a}}^{-1} A_{\bar{a},a})^{-1} \ge A_{aa}^{-1}$ since $A_{\bar{a},\bar{a}} \succ 0$. Applying this to $A = L_{\mathcal{J},\mathcal{J}}$ and summing over $j \in \mathcal{J}$ gives $E_K(\mathcal{I}) = \sum_{j \in \mathcal{J}} ((L_{\mathcal{J},\mathcal{J}})^{-1})_{jj} \ge \sum_{j \in \mathcal{J}} L_{jj}^{-1}$.

(3) On the compact group $O(n)$, each $V \mapsto E_{V^\top \mathrm{diag}(\lambda) V}(\mathcal{I})$ is continuous (since $K_{\mathcal{I},\mathcal{I}} \succeq \lambda_n I_k \succ 0$), so the finite minimum $\min_{|\mathcal{I}|=k} E_{V^\top \mathrm{diag}(\lambda) V}(\mathcal{I})$ is continuous and attains its maximum $x_k(\lambda)$. By Cauchy–Binet, $\sum_{|\mathcal{I}|=k} \det(K_{\mathcal{I},\mathcal{I}}) = e_k(\lambda)$ and
$$
\sum_{|\mathcal{I}|=k} \det(K_{\mathcal{I},\mathcal{I}}) E_K(\mathcal{I}) = \sum_{|\mathcal{I}|=k} \sum_{j \notin \mathcal{I}} \det(K_{\mathcal{I}\cup\{j\},\mathcal{I}\cup\{j\}}) = (k+1) \sum_{|\mathcal{T}|=k+1} \det(K_{\mathcal{T},\mathcal{T}}) = (k+1) e_{k+1}(\lambda).
$$
Since $\det(K_{\mathcal{I},\mathcal{I}}) > 0$, the minimum over $|\mathcal{I}| = k$ is at most the weighted average $y_k(\lambda) = (k+1) e_{k+1}(\lambda) / e_k(\lambda)$, giving $x_k(\lambda) \le y_k(\lambda)$.

(4) For every $U \in V_{n,k}$, Cauchy–Binet gives $\sum_{|\mathcal{I}|=k} \det(U_{\mathcal{I}})^2 = \det(U^\top U) = 1$, so there exists $\mathcal{I}$ with $\det(U_{\mathcal{I}})^2 \ge \binom{n}{k}^{-1} > 0$, whence $\min_{|\mathcal{I}|=k} \|U_{\mathcal{I}}^{-1}\|_F^2 \le k(n-k+1) < \infty$ (see Lemma 3 below). As each $U \mapsto \|U_{\mathcal{I}}^{-1}\|_F^2$ is continuous as a map $V_{n,k} \to (0, +\infty]$, the finite minimum $U \mapsto \min_{|\mathcal{I}|=k} \|U_{\mathcal{I}}^{-1}\|_F^2$ is continuous on the compact Stiefel manifold $V_{n,k}$ and attains its maximum $F(n, k)$. $\square$

---

### 4.2. Proof of Theorem 1 (Universal Block Schur–Horn Lower Bound)

We first prove the core symmetric-polynomial inequality by induction on $n$.

**Lemma 2 (Sharp Symmetric-Polynomial Inequality).** For all integers $n > k \ge 1$ and all real numbers $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n > 0$,
$$
\frac{n}{n - k} \frac{e_{k+1}(\lambda_1, \dots, \lambda_n)}{e_k(\lambda_1, \dots, \lambda_n)} \;\le\; H_{k+1}(\lambda_1, \dots, \lambda_{k+1}) + \sum_{j = k + 2}^n \lambda_j.
$$

*Proof.* Fix $k \ge 1$ and induct on $n \ge k + 1$.

*Base case $n = k + 1$:* Both sides equal $H_{k+1}(\lambda_1, \dots, \lambda_{k+1})$, since
$$
\frac{k+1}{1} \frac{e_{k+1}(\lambda_1, \dots, \lambda_{k+1})}{e_k(\lambda_1, \dots, \lambda_{k+1})} = \frac{k+1}{\sum_{i=1}^{k+1} \lambda_i^{-1}} = H_{k+1}(\lambda_1, \dots, \lambda_{k+1}).
$$

*Inductive step ($n - 1 \to n$, where $n \ge k + 2$):* Let $\mu := (\lambda_1, \dots, \lambda_{n-1})$, $t := \lambda_n > 0$, $H := H_{k+1}(\lambda_1, \dots, \lambda_{k+1})$, $R := \sum_{j=k+2}^{n-1} \lambda_j$ (empty sum $0$ if $n = k + 2$), and $S_{n-1} := H + R$. Since $\lambda_{k+1} \ge \dots \ge \lambda_{n-1} \ge t$, we have $H \ge \lambda_{k+1} \ge t$ and $R \ge (n - k - 2) t$.

By the induction hypothesis on $\mu$,
$$
\frac{e_{k+1}(\mu)}{e_k(\mu)} \le \frac{n - k - 1}{n - 1} S_{n-1}.
$$
By Pascal's identities $e_{k+1}(\mu, t) = e_{k+1}(\mu) + t e_k(\mu)$ and $e_k(\mu, t) = e_k(\mu) + t e_{k-1}(\mu)$,
$$
\frac{e_{k+1}(\lambda)}{e_k(\lambda)} = \frac{\frac{e_{k+1}(\mu)}{e_k(\mu)} + t}{1 + t \frac{e_{k-1}(\mu)}{e_k(\mu)}} \;\le\; \frac{\frac{n - k - 1}{n - 1} S_{n-1} + t}{1 + t \frac{e_{k-1}(\mu)}{e_k(\mu)}}.
$$
We distinguish two cases according to the size of $H$ relative to $(k + 1) t$.

*Case 1: $H \ge (k + 1) t$.* Using only $e_{k-1}(\mu)/e_k(\mu) \ge 0$, we obtain
$$
\frac{n - k}{n}(S_{n-1} + t) - \left(\frac{n - k - 1}{n - 1} S_{n-1} + t\right) = \frac{k}{n(n - 1)}\big(S_{n-1} - (n - 1) t\big).
$$
Since $S_{n-1} = H + R \ge (k + 1) t + (n - k - 2) t = (n - 1) t$, the right-hand side is nonnegative, so $\frac{e_{k+1}(\lambda)}{e_k(\lambda)} \le \frac{n - k}{n}(S_{n-1} + t)$, completing Case 1.

*Case 2: $t \le H < (k + 1) t$.* For every $k$-subset $S \subset \{1, \dots, n - 1\}$, monotonicity $\lambda_1^{-1} \le \lambda_2^{-1} \le \dots \le \lambda_{n-1}^{-1}$ gives $\sum_{i \in S} \lambda_i^{-1} \ge \sum_{i=1}^k \lambda_i^{-1}$. Multiplying by $\prod_{j \in S} \lambda_j$ and summing over all $k$-subsets $S \subset [n - 1]$, each $(k-1)$-subset appears in exactly $(n - 1) - (k - 1) = n - k$ terms on the left-hand side, giving
$$
(n - k) e_{k-1}(\mu) \ge \left(\sum_{i=1}^k \lambda_i^{-1}\right) e_k(\mu) = \left(\frac{k + 1}{H} - \frac{1}{\lambda_{k+1}}\right) e_k(\mu) \ge \left(\frac{k + 1}{H} - \frac{1}{t}\right) e_k(\mu),
$$
where the last inequality uses $\lambda_{k+1} \ge t$. Hence
$$
1 + t \frac{e_{k-1}(\mu)}{e_k(\mu)} \ge 1 + \frac{1}{n - k}\left(\frac{(k + 1) t}{H} - 1\right) = \frac{1}{n - k}\left(n - k - 1 + \frac{(k + 1) t}{H}\right) > 0.
$$
Therefore it suffices to show $\Delta \ge 0$, where
$$
\Delta := \frac{n - k}{n}(S_{n-1} + t) \cdot \frac{1}{n - k}\left(n - k - 1 + \frac{(k + 1) t}{H}\right) - \left(\frac{n - k - 1}{n - 1} S_{n-1} + t\right).
$$
Multiplying by $n$ and substituting $S_{n-1} = H + R$, the terms $(k + 1) t$ cancel identically:
$$
n \Delta = (k + 1) t \frac{R + t}{H} - \frac{n - k - 1}{n - 1}(H + R).
$$
As a linear function of $R$, the coefficient of $R$ is $\frac{(k + 1) t}{H} - \frac{n - k - 1}{n - 1} > 1 - \frac{n - k - 1}{n - 1} = \frac{k}{n - 1} > 0$, because $H < (k + 1) t$. Thus $n \Delta$ is minimized over $R \ge (n - k - 2) t$ at $R = (n - k - 2) t$, where
$$
n \Delta \;\ge\; \frac{(k + 1)(n - k - 1) t^2}{H} - \frac{n - k - 1}{n - 1}\big(H + (n - k - 2) t\big)
$$
$$
= \frac{n - k - 1}{(n - 1) H}\Big((k + 1)(n - 1) t^2 - (n - k - 2) t H - H^2\Big)
$$
$$
= \frac{n - k - 1}{(n - 1) H}\big((k + 1) t - H\big)\big((n - 1) t + H\big) \;>\; 0.
$$
Hence $\frac{e_{k+1}(\lambda)}{e_k(\lambda)} \le \frac{n - k}{n}(S_{n-1} + t)$, completing the induction. $\square$

*Proof of Theorem 1.* Let $\lambda_1 \ge \dots \ge \lambda_n > 0$. By the real symmetric Schur–Horn theorem (Horn 1954), since the constant vector $(H_{k+1}^{-1}, \dots, H_{k+1}^{-1}) \in \mathbb{R}^{k+1}$ is majorized by $(\lambda_1^{-1}, \dots, \lambda_{k+1}^{-1})$, there exists $V_1 \in O(k + 1)$ such that $L_1 := V_1^\top \mathrm{diag}(\lambda_1^{-1}, \dots, \lambda_{k+1}^{-1}) V_1$ has constant diagonal $(L_1)_{ii} = H_{k+1}^{-1}$ for all $1 \le i \le k + 1$. Set $V := V_1 \oplus I_{n - k - 1} \in O(n)$, so that
$$
K := V^\top \mathrm{diag}(\lambda) V = K_1 \oplus \mathrm{diag}(\lambda_{k+2}, \dots, \lambda_n), \qquad K_1 = L_1^{-1}.
$$
Take any $\mathcal{I} \subset [n]$ with $|\mathcal{I}| = k$, and write $\mathcal{I}_1 := \mathcal{I} \cap \{1, \dots, k + 1\}$, $\mathcal{I}_2 := \mathcal{I} \cap \{k + 2, \dots, n\}$, $s := |\mathcal{I}_2| \in \{0, \dots, \min(k, n - k - 1)\}$, so $|\mathcal{I}_1| = k - s$ and $|\{1, \dots, k + 1\} \setminus \mathcal{I}_1| = s + 1$. By block additivity of Nyström trace error and Lemma 1(2) applied to $K_1$,
$$
E_K(\mathcal{I}) = E_{K_1}(\mathcal{I}_1) + \sum_{j \in \{k + 2, \dots, n\} \setminus \mathcal{I}_2} \lambda_j \;\ge\; (s + 1) H_{k+1} + \sum_{j = k + 2 + s}^n \lambda_j.
$$
Because $H_{k+1} \ge \lambda_{k+1} \ge \lambda_{k+2} \ge \dots \ge \lambda_n$, we have
$$
(s + 1) H_{k+1} + \sum_{j = k + 2 + s}^n \lambda_j - \left(H_{k+1} + \sum_{j = k + 2}^n \lambda_j\right) = s H_{k+1} - \sum_{j = k + 2}^{k + 1 + s} \lambda_j \ge s(H_{k+1} - \lambda_{k+2}) \ge 0.
$$
Hence $E_K(\mathcal{I}) \ge H_{k+1} + \sum_{j = k + 2}^n \lambda_j$ for every $|\mathcal{I}| = k$, giving $x_k(\lambda) \ge H_{k+1} + \sum_{j = k + 2}^n \lambda_j$. Applying Lemma 2 and multiplying by $(k + 1)\frac{n - k}{n}$ yields $\frac{n}{(k+1)(n-k)} y_k(\lambda) \le H_{k+1} + \sum_{j=k+2}^n \lambda_j \le x_k(\lambda)$. The upper bound $x_k(\lambda) \le y_k(\lambda)$ is Lemma 1(3). $\square$

---

### 4.3. Proof of Theorem 2 (Complete Equality Dichotomy)

*Proof of $k = 1$ equality ($x_1(\lambda) = y_1(\lambda)$ for all $n \ge 2$ and $\lambda \in \mathbb{R}_{>0}^n$).* Let $s_1 := \sum_{i=1}^n \lambda_i > 0$ and $s_2 := \sum_{i=1}^n \lambda_i^2 > 0$. Define $\mu_i := \lambda_i^2 - \frac{s_2}{s_1} \lambda_i$ for $1 \le i \le n$. Then $\sum_{i=1}^n \mu_i = s_2 - \frac{s_2}{s_1} s_1 = 0$, so the zero vector $(0, \dots, 0) \in \mathbb{R}^n$ is majorized by $(\mu_1, \dots, \mu_n)$. By the real symmetric Schur–Horn theorem, there exists $V \in O(n)$ such that $M := V^\top \mathrm{diag}(\mu) V$ satisfies $M_{jj} = 0$ for all $j \in [n]$. Let $K := V^\top \mathrm{diag}(\lambda) V \succ 0$; then $M = K^2 - \frac{s_2}{s_1} K$, so $(K^2)_{jj} = \frac{s_2}{s_1} K_{jj}$ for every $j \in [n]$. Since $K_{jj} > 0$, every singleton $\mathcal{I} = \{j\}$ satisfies
$$
E_K(\{j\}) = \mathrm{Tr}(K) - \frac{\|K_{:,j}\|_2^2}{K_{jj}} = s_1 - \frac{(K^2)_{jj}}{K_{jj}} = s_1 - \frac{s_2}{s_1} = \frac{s_1^2 - s_2}{s_1} = \frac{2 e_2(\lambda)}{e_1(\lambda)} = y_1(\lambda).
$$
Therefore $x_1(\lambda) \ge \min_j E_K(\{j\}) = y_1(\lambda)$, and Lemma 1(3) gives $x_1(\lambda) = y_1(\lambda)$.

*Proof of $k = n - 1$ equality:* Immediate from Theorem 1, since $\frac{n}{(n)(1)} = 1$.

*Proof of strict failure for $2 \le k \le n - 2$:* Immediate from Theorem 4(2) below, which yields $\inf_{\lambda \in \mathbb{R}_{>0}^n} \frac{x_k(\lambda)}{y_k(\lambda)} \le \frac{2}{3} + \frac{2}{3(k + 1)} \le \frac{8}{9} < 1$ for every $n \ge 4$ and $2 \le k \le n - 2$. $\square$

---

### 4.4. Proof of Theorem 3 (Sharp Grassmannian–Johnson Rayleigh Bound and Duality)

**Lemma 3 (Johnson-Graph Representation and Grassmannian Duality).** Let $U \in V_{n,k}$ and complete it to an orthogonal matrix $Q = [U,\; U_\perp] \in O(n)$ with $U_\perp \in V_{n, n-k}$. Write $w_U(\mathcal{I}) := \det(U_{\mathcal{I}})^2$ and $w_{U_\perp}(\mathcal{J}) := \det((U_\perp)_{\mathcal{J}})^2$.
1. *(Cramer–Johnson identity).* For every $\mathcal{I} \in \binom{[n]}{k}$ with $w_U(\mathcal{I}) > 0$,
   $$
   \|U_{\mathcal{I}}^{-1}\|_F^2 = k + \frac{(A_{J(n,k)} w_U)(\mathcal{I})}{w_U(\mathcal{I})}.
   $$
   Consequently, $\min_{|\mathcal{I}|=k} \|U_{\mathcal{I}}^{-1}\|_F^2 \le k + \frac{w_U^\top A_{J(n,k)} w_U}{\|w_U\|_2^2}$.
2. *(Jacobi Duality).* For every $\mathcal{I} \in \binom{[n]}{k}$ and $\mathcal{J} = [n] \setminus \mathcal{I}$, $w_U(\mathcal{I}) = w_{U_\perp}(\mathcal{J})$. Consequently,
   $$
   \|U_{\mathcal{I}}^{-1}\|_F^2 - k = \|(U_\perp)_{\mathcal{J}}^{-1}\|_F^2 - (n - k) \quad (\text{when } w_U(\mathcal{I}) > 0), \qquad G(n, k) = G(n, n - k).
   $$

*Proof.*
(1) Set $W := U U_{\mathcal{I}}^{-1} \in \mathbb{R}^{n \times k}$. Since $U^\top U = I_k$, $\|U_{\mathcal{I}}^{-1}\|_F^2 = \mathrm{Tr}((U_{\mathcal{I}}^\top U_{\mathcal{I}})^{-1}) = \mathrm{Tr}(W^\top W) = \|W\|_F^2$. We have $W_{\mathcal{I}} = I_k$ (contributing $k$ to $\|W\|_F^2$), and for $j \notin \mathcal{I}$ and $i \in \mathcal{I}$, Cramer's rule gives $W_{j, i}^2 = \det(U_{(\mathcal{I} \setminus \{i\}) \cup \{j\}})^2 / \det(U_{\mathcal{I}})^2 = w_U(\mathcal{I}') / w_U(\mathcal{I})$, where $\mathcal{I}' = (\mathcal{I} \setminus \{i\}) \cup \{j\}$ ranges over all neighbors of $\mathcal{I}$ in $J(n, k)$. Summing gives $\|U_{\mathcal{I}}^{-1}\|_F^2 = k + (A_{J(n,k)} w_U)(\mathcal{I}) / w_U(\mathcal{I})$. Letting $\mu := \min_{w_U(\mathcal{I}) > 0} (A_{J(n,k)} w_U)(\mathcal{I}) / w_U(\mathcal{I})$, we have $(A_{J(n,k)} w_U)(\mathcal{I}) \ge \mu w_U(\mathcal{I})$ for every $\mathcal{I}$ (trivially if $w_U(\mathcal{I}) = 0$). Multiplying by $w_U(\mathcal{I}) \ge 0$ and summing over all $\mathcal{I}$ yields $w_U^\top A_{J(n,k)} w_U \ge \mu \|w_U\|_2^2$, whence $\min_{|\mathcal{I}|=k} \|U_{\mathcal{I}}^{-1}\|_F^2 = k + \mu \le k + w_U^\top A_{J(n,k)} w_U / \|w_U\|_2^2$.

(2) By Jacobi's complementary minor theorem applied to $Q \in O(n)$ (with $Q^{-1} = Q^\top$ and $|\det Q| = 1$), $|\det(U_{\mathcal{I}})| = |\det((U_\perp)_{\mathcal{J}})|$ for every $\mathcal{I}$ and $\mathcal{J} = [n] \setminus \mathcal{I}$. The map $\mathcal{I} \mapsto [n] \setminus \mathcal{I}$ is a graph isomorphism $J(n, k) \cong J(n, n - k)$ pushing $w_U$ to $w_{U_\perp}$. Applying (1) to both $U$ and $U_\perp$ gives $\|U_{\mathcal{I}}^{-1}\|_F^2 - k = \|(U_\perp)_{\mathcal{J}}^{-1}\|_F^2 - (n - k)$ and hence $G(n, k) = G(n, n - k)$. $\square$

*Proof of Theorem 3(a) (Exact $k = 2$ Rayleigh Maximum).* Let $m \ge 3$ and let $U \in \mathbb{R}^{m \times 2}$ have rank $2$, with rows $u_1, \dots, u_m \in \mathbb{R}^2$. For any $A \in GL_2(\mathbb{R})$, replacing $u_i$ by $\tilde{u}_i = A u_i$ multiplies every $w_{ij} := \det(u_i, u_j)^2$ by $(\det A)^2 > 0$, leaving the Rayleigh quotient $R(U) := w_U^\top A_{J(m,2)} w_U / \|w_U\|_2^2$ invariant.

Consider the continuous functional $\Phi(P) := \sum_{i=1}^m (u_i^\top P u_i)^2$ on the smooth manifold $\mathcal{M} := \{P \in \mathrm{SPD}_2(\mathbb{R}) : \det P = 1\}$. On the unit circle $S^1$, $v \mapsto \max_{1 \le i \le m} \langle u_i, v \rangle^2$ is continuous and strictly positive (since $\mathrm{span}\{u_1, \dots, u_m\} = \mathbb{R}^2$), so its minimum $c_0 > 0$ is strictly positive. For any $P \in \mathcal{M}$ with top eigenpair $(\lambda_{\max}(P), v)$, we have $\Phi(P) \ge c_0^2 \lambda_{\max}(P)^2$, while $\lambda_{\min}(P) = \lambda_{\max}(P)^{-1}$. Hence every sublevel set $\{P \in \mathcal{M} : \Phi(P) \le C\}$ is compact, so $\Phi$ attains a global minimum at some $P^* \in \mathcal{M}$.

Set $\tilde{u}_i := (P^*)^{1/2} u_i$ for $i = 1, \dots, m$. For every trace-zero symmetric $2 \times 2$ matrix $H$, the curve $P(t) = (P^*)^{1/2} \exp(t H) (P^*)^{1/2}$ lies in $\mathcal{M}$ with $P(0) = P^*$. Setting $\left.\frac{d}{dt}\Phi(P(t))\right|_{t=0} = 0$ yields
$$
\mathrm{Tr}\!\left(\left(\sum_{i=1}^m \|\tilde{u}_i\|^2 \tilde{u}_i \tilde{u}_i^\top\right) H\right) = 0 \qquad \forall H = H^\top \in \mathbb{R}^{2 \times 2},\; \mathrm{Tr}(H) = 0.
$$
Therefore $\sum_{i=1}^m \|\tilde{u}_i\|^2 \tilde{u}_i \tilde{u}_i^\top = c I_2$ for some $c > 0$. Applying an orthogonal rotation in $O(2)$ (which preserves both $\sum \|\tilde{u}_i\|^2 \tilde{u}_i \tilde{u}_i^\top = c I_2$ and $R(U)$), we may assume the second-moment matrix $M := \sum_{i=1}^m \tilde{u}_i \tilde{u}_i^\top$ is diagonal: $M = \mathrm{diag}(\mu_1, \mu_2)$ with $\mu_1 = \sum x_i^2 > 0$, $\mu_2 = \sum y_i^2 > 0$, and $\sum x_i y_i = 0$, where $\tilde{u}_i = (x_i, y_i)$.

Write $\alpha := \sum_{i=1}^m x_i^4$, $\alpha' := \sum_{i=1}^m y_i^4$, $\beta := \sum_{i=1}^m x_i^2 y_i^2$. The quartic isotropy condition $\sum_{i=1}^m (x_i^2 + y_i^2) \tilde{u}_i \tilde{u}_i^\top = c I_2$ reads entrywise:
$$
\alpha + \beta = c, \qquad \beta + \alpha' = c, \qquad \sum_{i=1}^m x_i^3 y_i + \sum_{i=1}^m x_i y_i^3 = 0.
$$
Hence $\alpha' = \alpha > 0$, $\beta \le \alpha$ (by Cauchy–Schwarz on $x_i^2$ and $y_i^2$), and $\sum x_i y_i^3 = -\sum x_i^3 y_i$.

Now compute the denominator $2 \|w_{\tilde{U}}\|_2^2 = \sum_{i,j=1}^m (x_i y_j - y_i x_j)^4$:
$$
2 \|w_{\tilde{U}}\|_2^2 = \sum_{i,j=1}^m \left(x_i^4 y_j^4 - 4 x_i^3 y_i x_j y_j^3 + 6 x_i^2 y_i^2 x_j^2 y_j^2 - 4 x_i y_i^3 x_j^3 y_j + y_i^4 x_j^4\right)
$$
$$
= 2 \alpha^2 + 6 \beta^2 - 8 \left(\sum_{i=1}^m x_i^3 y_i\right)\left(\sum_{j=1}^m x_j y_j^3\right) = 2 \alpha^2 + 6 \beta^2 + 8 \left(\sum_{i=1}^m x_i^3 y_i\right)^2 \;\ge\; 2(\alpha^2 + 3 \beta^2),
$$
so $\|w_{\tilde{U}}\|_2^2 \ge \alpha^2 + 3 \beta^2$.

Next compute the numerator $w_{\tilde{U}}^\top A_{J(m,2)} w_{\tilde{U}}$. Let $D_i := \sum_{\ell=1}^m \tilde{w}_{i\ell}$. Using $\sum_\ell x_\ell y_\ell = 0$,
$$
D_i = \sum_{\ell=1}^m (x_i y_\ell - y_i x_\ell)^2 = x_i^2 \sum_{\ell=1}^m y_\ell^2 + y_i^2 \sum_{\ell=1}^m x_\ell^2 = \mu_2 x_i^2 + \mu_1 y_i^2.
$$
Because $\tilde{w}_{ii} = 0$, the neighbor sum in $J(m, 2)$ for $\{i, j\}$ is $(D_i - \tilde{w}_{ij}) + (D_j - \tilde{w}_{ij})$, so
$$
w_{\tilde{U}}^\top A_{J(m,2)} w_{\tilde{U}} = \sum_{1 \le i < j \le m} \tilde{w}_{ij}(D_i + D_j - 2 \tilde{w}_{ij}) = \sum_{i=1}^m D_i \sum_{j=1}^m \tilde{w}_{ij} - 2 \|w_{\tilde{U}}\|_2^2 = \sum_{i=1}^m D_i^2 - 2 \|w_{\tilde{U}}\|_2^2.
$$
Expanding $\sum_{i=1}^m D_i^2$ using $\sum x_i^4 = \sum y_i^4 = \alpha$ and $\sum x_i^2 y_i^2 = \beta$:
$$
\sum_{i=1}^m D_i^2 = (\mu_1^2 + \mu_2^2) \alpha + 2 \mu_1 \mu_2 \beta = \frac{\alpha + \beta}{2}(\mu_1 + \mu_2)^2 + \frac{\alpha - \beta}{2}(\mu_1 - \mu_2)^2.
$$
Define vectors $s, t \in \mathbb{R}_{\ge 0}^m$ by $s_i := x_i^2$ and $t_i := y_i^2$, so $\|s\|_2^2 = \|t\|_2^2 = \alpha$, $\langle s, t \rangle = \beta$, $\langle \mathbf{1}, s \rangle = \mu_1$, and $\langle \mathbf{1}, t \rangle = \mu_2$. Notice that $s + t$ and $s - t$ are **orthogonal**:
$$
\langle s + t,\; s - t \rangle = \|s\|_2^2 - \|t\|_2^2 = \alpha - \alpha = 0,
$$
with $\|s + t\|_2^2 = 2(\alpha + \beta) > 0$ and $\|s - t\|_2^2 = 2(\alpha - \beta) \ge 0$.
- If $\alpha = \beta$, then $\|s - t\|_2 = 0$, so $s = t$ and $\mu_1 = \mu_2$; Cauchy–Schwarz gives $(\mu_1 + \mu_2)^2 = \langle \mathbf{1}, s + t \rangle^2 \le m \|s + t\|_2^2 = 2 m (\alpha + \beta)$, whence $\sum_{i=1}^m D_i^2 = \frac{\alpha+\beta}{2}(\mu_1+\mu_2)^2 \le m(\alpha + \beta)^2$.
- If $\alpha > \beta$, Bessel's inequality for $\mathbf{1} \in \mathbb{R}^m$ with respect to the two nonzero orthogonal vectors $s + t$ and $s - t$ gives
  $$
  X + Y := \frac{(\mu_1 + \mu_2)^2}{2(\alpha + \beta)} + \frac{(\mu_1 - \mu_2)^2}{2(\alpha - \beta)} \;\le\; \|\mathbf{1}\|_2^2 = m.
  $$
  Since $\alpha > \beta \ge 0$, we have $(\alpha + \beta)^2 \ge (\alpha - \beta)^2$, so
  $$
  \sum_{i=1}^m D_i^2 = (\alpha + \beta)^2 X + (\alpha - \beta)^2 Y \;\le\; (\alpha + \beta)^2 (X + Y) \;\le\; m(\alpha + \beta)^2.
  $$

Finally, Cauchy–Schwarz gives $(\alpha + \beta)^2 = \left(1 \cdot \alpha + \frac{1}{\sqrt{3}} \cdot \sqrt{3}\beta\right)^2 \le \left(1 + \frac{1}{3}\right)(\alpha^2 + 3\beta^2) = \frac{4}{3}(\alpha^2 + 3\beta^2)$. Combining all inequalities,
$$
\sum_{i=1}^m D_i^2 \;\le\; m(\alpha + \beta)^2 \;\le\; \frac{4}{3} m (\alpha^2 + 3\beta^2) \;\le\; \frac{4}{3} m \|w_{\tilde{U}}\|_2^2,
$$
and therefore
$$
R(U) = R(\tilde{U}) = \frac{\sum_{i=1}^m D_i^2}{\|w_{\tilde{U}}\|_2^2} - 2 \;\le\; \frac{4}{3} m - 2.
$$

*Attainment for every $m \ge 3$:* Let $u_j = \sqrt{2/m}(\cos\theta_j, \sin\theta_j)$ with $\theta_j = j\pi/m$ ($j = 0, \dots, m - 1$). Because $2 \not\equiv 0 \pmod{m}$ and $4 \not\equiv 0 \pmod{m}$ for $m \ge 5$ (and for $m = 3$, $4\theta_j \equiv -2\theta_j \pmod{2\pi}$; for $m = 4$, $e^{4i\theta_j} = (-1)^j$ sums to $0$), both harmonic sums $\sum_{j=0}^{m-1} e^{2i\theta_j}$ and $\sum_{j=0}^{m-1} e^{4i\theta_j}$ vanish identically for every $m \ge 3$. Thus $\sum u_j u_j^\top = I_2$, $r_j^2 = \|u_j\|^2 = 2/m$, $D_j = 2/m$, $\sum D_j^2 = 4/m$, and using $\sin^4\theta = \frac{3}{8} - \frac{1}{2}\cos(2\theta) + \frac{1}{8}\cos(4\theta)$,
$$
2 \|w_U\|_2^2 = \frac{16}{m^4} \sum_{j,\ell=0}^{m-1} \sin^4(\theta_j - \theta_\ell) = \frac{16}{m^4} \cdot \frac{3}{8} m^2 = \frac{6}{m^2} \implies \|w_U\|_2^2 = \frac{3}{m^2}.
$$
Hence $R(U) = \frac{4/m}{3/m^2} - 2 = \frac{4}{3} m - 2$. $\square$

*Proof of Theorem 3(b) (General $(n, k)$ Bound and Icosahedral Sharpness).* Fix $n \ge 4$, $2 \le k \le n - 2$, and $U \in V_{n,k}$. For each $(k - 2)$-subset $A \subset [n]$, let $B_A := [n] \setminus A$ (so $|B_A| = m := n - k + 2 \ge 4$) and let $J_A \subset J(n, k)$ be the induced subgraph on vertices $\{A \cup P : P \in \binom{B_A}{2}\} \cong J(m, 2)$.
- If $\mathrm{rank}(U_A) < k - 2$, then $w_U(A \cup P) = 0$ for all $P \in \binom{B_A}{2}$, so $w_U|_{J_A}^\top A_{J_A} w_U|_{J_A} = 0 \le (\frac{4}{3} m - 2) \|w_U|_{J_A}\|_2^2$ trivially.
- If $\mathrm{rank}(U_A) = k - 2$, let $Q_A \in V_{k, 2}$ be an orthonormal basis for $\mathrm{rowspan}(U_A)^\perp \subset \mathbb{R}^k$, and define $\widehat{U}_A := U_{B_A} Q_A \in \mathbb{R}^{m \times 2}$. By block determinant factorization, for every $P \in \binom{B_A}{2}$,
  $$
  w_U(A \cup P) = \det(U_{A \cup P})^2 = \det(U_A U_A^\top) \cdot \det((\widehat{U}_A)_P)^2.
  $$
  If $\mathrm{rank}(\widehat{U}_A) < 2$, then $w_U|_{J_A} \equiv 0$; otherwise $\mathrm{rank}(\widehat{U}_A) = 2$ and Theorem 3(a) yields
  $$
  w_U|_{J_A}^\top A_{J_A} w_U|_{J_A} \;\le\; \left(\frac{4}{3}(n - k + 2) - 2\right) \|w_U|_{J_A}\|_2^2 = \left(\frac{4}{3}(n - k) + \frac{2}{3}\right) \|w_U|_{J_A}\|_2^2.
  $$

Now sum this inequality over all $\binom{n}{k-2}$ subsets $A \in \binom{[n]}{k-2}$.
- Every vertex $\mathcal{I} \in \binom{[n]}{k}$ belongs to $N_V = \binom{k}{k-2} = \frac{k(k-1)}{2}$ subgraphs $J_A$ (choosing $A \subset \mathcal{I}$).
- Every edge $\{\mathcal{I}, \mathcal{I}'\}$ of $J(n, k)$ (with $|\mathcal{I} \cap \mathcal{I}'| = k - 1$) belongs to $N_E = \binom{k-1}{k-2} = k - 1$ subgraphs $J_A$ (choosing $A \subset \mathcal{I} \cap \mathcal{I}'$).

Since $N_V / N_E = k / 2$, summing gives
$$
(k - 1) w_U^\top A_{J(n,k)} w_U \;\le\; \frac{k(k - 1)}{2} \left(\frac{4}{3}(n - k) + \frac{2}{3}\right) \|w_U\|_2^2,
$$
and dividing by $(k - 1)\|w_U\|_2^2 > 0$ yields
$$
\frac{w_U^\top A_{J(n,k)} w_U}{\|w_U\|_2^2} \;\le\; \frac{2}{3} k(n - k) + \frac{1}{3} k.
$$
Applying the same bound to the orthogonal complement $U_\perp \in V_{n, n-k}$ and using Lemma 3(2) ($w_{U_\perp}$ on $J(n, n-k)$ has the identical Rayleigh quotient as $w_U$ on $J(n, k)$) gives $\frac{w_U^\top A_{J(n,k)} w_U}{\|w_U\|_2^2} \le \frac{2}{3} k(n - k) + \frac{1}{3}(n - k)$. Taking the minimum of the two bounds and applying Lemma 3(1) proves
$$
\min_{|\mathcal{I}| = k} \|U_{\mathcal{I}}^{-1}\|_F^2 \;\le\; k + \frac{w_U^\top A_{J(n,k)} w_U}{\|w_U\|_2^2} \;\le\; k + \frac{2}{3} k(n - k) + \frac{1}{3}\min(k, n - k).
$$

*Sharpness of the Rayleigh bound at $(n, k) = (6, 3)$:* Take the $6$-line icosahedral equiangular tight frame $U_{\mathrm{icos}} = (5 + \sqrt{5})^{-1/2} V \in V_{6,3}$ whose $6$ unscaled rows in $\mathbb{Z}[\phi]^3$ ($\phi = \frac{1+\sqrt{5}}{2}$) are
$$
(0, 1, \phi),\; (0, -1, \phi),\; (1, \phi, 0),\; (-1, \phi, 0),\; (\phi, 0, 1),\; (\phi, 0, -1).
$$
Direct verification in $\mathbb{Q}(\sqrt{5})$ (checked exactly in `verify.py`) confirms $V^\top V = (5 + \sqrt{5}) I_3$ and $w^\top A_{J(6,3)} w / \|w\|_2^2 = 7 = \frac{2}{3}(3)(3) + \frac{1}{3}(3)$. $\square$

*Remark (Direct Octahedron–Plücker SOS Certificate).* Even without $GL_2$ normalization, on any $J(4, 2)$ octahedron with antipodal pairs $(a, b), (c, d), (e, f) \ge 0$ satisfying the Plücker relation $\sqrt{ef} = \sqrt{ab} + \sqrt{cd}$, setting $p = \sqrt{ab}$, $q = \sqrt{cd}$, $u = a + b = 2p + \alpha$, $v = c + d = 2q + \beta$, $w = e + f = 2(p + q) + \gamma$ ($\alpha, \beta, \gamma \ge 0$) yields the exact polynomial sum-of-squares identity
$$
10(a^2+b^2+c^2+d^2+e^2+f^2) - 6(uv + uw + vw)
= \big(4(p - q) + 3(\alpha - \beta)\big)^2 + (\alpha + \beta - 3\gamma)^2 + \gamma^2 + 10\alpha\beta + 4p\alpha + 4q\beta + 28(p+q)\gamma \ge 0,
$$
which directly proves $\rho_{\mathrm{oct}} = 10/3$ (and via octahedron averaging gives $\frac{5}{6} k(n-k)$). Theorem 3 improves $\frac{5}{6}$ to the sharp constant $\frac{2}{3}$ by analyzing all $J(n - k + 2, 2)$ subgraphs simultaneously.

---

### 4.5. Proof of Theorem 4 (Spiked Limit, Exact Families, and $(4, 2)$ Golden-Ratio Extremizer)

*Proof of Theorem 4(1) and 4(2).* Fix $M > 0$ and $\varepsilon := (M + 1)^{-1} \in (0, 1)$, and let $V^\top = [U,\; U_\perp] \in O(n)$ with $U \in V_{n,k}$ and $U_\perp \in V_{n, n-k}$. Then
$$
K_M := V^\top \mathrm{diag}(\lambda^{(M+1)}) V = I_n + M U U^\top, \qquad L_M := K_M^{-1} = I_n - \frac{M}{M + 1} U U^\top = \varepsilon I_n + (1 - \varepsilon) U_\perp U_\perp^\top.
$$
For any $\mathcal{I} \in \binom{[n]}{k}$ with $\mathcal{J} = [n] \setminus \mathcal{I}$, let $0 \le s_1 \le \dots \le s_{n-k} \le 1$ be the eigenvalues of $(U_\perp)_{\mathcal{J}} (U_\perp)_{\mathcal{J}}^\top$. By Lemma 1(1),
$$
E_{K_M}(\mathcal{I}) = \mathrm{Tr}\!\left(((L_M)_{\mathcal{J},\mathcal{J}})^{-1}\right) = \sum_{a=1}^{n-k} \frac{1}{\varepsilon + (1 - \varepsilon) s_a}.
$$
For every $s \in [0, 1]$, $\varepsilon \mapsto (\varepsilon + (1 - \varepsilon) s)^{-1}$ is non-increasing on $(0, 1]$, so $E_{K_M}(\mathcal{I})$ increases monotonically as $M \to \infty$ ($\varepsilon \to 0^+$) to
$$
L(U, \mathcal{I}) := \begin{cases} \sum_{a=1}^{n-k} s_a^{-1} = \|(U_\perp)_{\mathcal{J}}^{-1}\|_F^2 = (n - 2k) + \|U_{\mathcal{I}}^{-1}\|_F^2 & \text{if } \det(U_{\mathcal{I}}) \neq 0, \\ +\infty & \text{if } \det(U_{\mathcal{I}}) = 0, \end{cases}
$$
where the equality $\|(U_\perp)_{\mathcal{J}}^{-1}\|_F^2 = (n - 2k) + \|U_{\mathcal{I}}^{-1}\|_F^2$ is Lemma 3(2). In particular, for **every** finite $M > 0$ and every $V \in O(n)$,
$$
\min_{|\mathcal{I}| = k} E_{K_M}(\mathcal{I}) \le \min_{|\mathcal{I}| = k} L(U, \mathcal{I}) \le (n - 2k) + F(n, k) = (n - k) + G(n, k),
$$
giving $x_k(\lambda^{(M+1)}) \le (n - k) + G(n, k)$ for every $M > 0$. Conversely, for any fixed $U \in V_{n,k}$ (completed to $V \in O(n)$), taking the minimum over the finite set $\binom{[n]}{k}$ commutes with the monotone limit $M \to \infty$, so
$$
\liminf_{M \to \infty} x_k(\lambda^{(M+1)}) \ge \lim_{M \to \infty} \min_{|\mathcal{I}| = k} E_{K_M}(\mathcal{I}) = (n - 2k) + \min_{|\mathcal{I}| = k} \|U_{\mathcal{I}}^{-1}\|_F^2.
$$
Taking the maximum over $U \in V_{n,k}$ gives $\lim_{M \to \infty} x_k(\lambda^{(M+1)}) = (n - 2k) + F(n, k) = (n - k) + G(n, k)$. Meanwhile, $e_k(\lambda^{(M+1)}) = (M + 1)^k + O(M^{k-1})$ and $e_{k+1}(\lambda^{(M+1)}) = (n - k)(M + 1)^k + O(M^{k-1})$, so $\lim_{M \to \infty} y_k(\lambda^{(M+1)}) = (k + 1)(n - k)$. Combining with Theorem 3(b) yields Theorem 4(2):
$$
\lim_{M \to \infty} \frac{x_k(\lambda^{(M+1)})}{y_k(\lambda^{(M+1)})} = \frac{(n - k) + G(n, k)}{(k + 1)(n - k)} \;\le\; \frac{2}{3} + \frac{1}{3(k + 1)} + \frac{\min(k, n - k)}{3(k + 1)(n - k)} \;\le\; \frac{2}{3} + \frac{2}{3(k + 1)} \;\le\; \frac{8}{9} < 1.
$$

*Proof of Theorem 4(3) (Balanced Repeated-Simplex Construction and Exact Families).* Let $S \in V_{k+1, k}$ be an orthonormal basis for $\mathbf{1}_{k+1}^\perp \subset \mathbb{R}^{k+1}$ (the regular $k$-simplex), so $S S^\top = I_{k+1} - \frac{1}{k+1} \mathbf{1}_{k+1}\mathbf{1}_{k+1}^\top$. Partition $n = \sum_{a=1}^{k+1} m_a$ into $k + 1$ positive integers with $|m_a - m_b| \le 1$, so $\max_a m_a = \lceil n / (k + 1) \rceil$. Construct $U \in \mathbb{R}^{n \times k}$ by placing $m_a$ identical copies of $m_a^{-1/2} s_a^\top$ (where $s_a^\top$ is row $a$ of $S$) for each $a = 1, \dots, k + 1$. Then
$$
U^\top U = \sum_{a=1}^{k+1} m_a \cdot \frac{1}{m_a} s_a s_a^\top = S^\top S = I_k,
$$
so $U \in V_{n,k}$. For any $\mathcal{I} \in \binom{[n]}{k}$, if $\mathcal{I}$ contains two rows from the same group $a$, then $\det(U_{\mathcal{I}}) = 0$ and $\|U_{\mathcal{I}}^{-1}\|_F^2 = +\infty$. Otherwise $\mathcal{I}$ selects one row from each of $k$ distinct groups $[k + 1] \setminus \{b\}$. Writing $D := \mathrm{diag}(m_a : a \neq b)$, we have $U_{\mathcal{I}} U_{\mathcal{I}}^\top = D^{-1/2}(I_k - \frac{1}{k+1}\mathbf{1}_k \mathbf{1}_k^\top) D^{-1/2}$. Since $(I_k - \frac{1}{k+1}\mathbf{1}_k \mathbf{1}_k^\top)^{-1} = I_k + \mathbf{1}_k \mathbf{1}_k^\top$ has every diagonal entry equal to $2$,
$$
\|U_{\mathcal{I}}^{-1}\|_F^2 = \mathrm{Tr}\!\left((U_{\mathcal{I}} U_{\mathcal{I}}^\top)^{-1}\right) = \mathrm{Tr}\!\left(D^{1/2}(I_k + \mathbf{1}_k \mathbf{1}_k^\top) D^{1/2}\right) = 2 \sum_{a \neq b} m_a = 2(n - m_b).
$$
Minimizing over $b \in [k + 1]$ gives $F(n, k) \ge 2(n - \lceil n / (k + 1) \rceil)$, hence $G(n, k) \ge 2n - k - 2\lceil n/(k+1) \rceil$. Applying Lemma 3(2) ($G(n, k) = G(n, n - k)$) gives the second lower bound in the maximum.

For $n = 3m$ ($m \ge 2$) and $k = 2$, the lower bound gives $F(3m, 2) \ge 2(3m - m) = 4m$, while Theorem 3(b) gives $F(3m, 2) \le 2 + \frac{2}{3}\cdot 2(3m - 2) + \frac{1}{3}\cdot 2 = 4m$. Hence $F(3m, 2) = 4m$ and $G(3m, 2) = 4m - 2$. By duality (Lemma 3(2)), $G(3m, 3m - 2) = G(3m, 2) = 4m - 2$, so $F(3m, 3m - 2) = (3m - 2) + (4m - 2) = 7m - 4$. Plugging these exact values into Theorem 4(1) yields:
- at $(3m, 2)$: $\lim_{M\to\infty} \frac{x_2(\lambda^{(M+1)})}{y_2(\lambda^{(M+1)})} = \frac{(3m - 2) + (4m - 2)}{3(3m - 2)} = \frac{7m - 4}{9m - 6} \to \frac{7}{9}$;
- at $(3m, 3m - 2)$: $\lim_{M\to\infty} \frac{x_{3m-2}(\lambda^{(M+1)})}{y_{3m-2}(\lambda^{(M+1)})} = \frac{2 + (4m - 2)}{(3m - 1)\cdot 2} = \frac{2m}{3m - 1} \to \frac{2}{3}$. $\square$

*Proof of Theorem 4(4) (Exact Golden-Ratio Extremizer at $(4, 2)$).* We prove $G(4, 2) = 1 + \sqrt{5}$, i.e., $F(4, 2) = 3 + \sqrt{5}$.

*Upper bound:* Take any $U \in V_{4,2}$ with $w := w_U \in \mathbb{R}_{\ge 0}^6$, $\sum w_i = 1$, and let $\mu := \min_{w(\mathcal{I}) > 0} (A_{J(4,2)} w)(\mathcal{I}) / w(\mathcal{I}) > 0$. Partition the $6$ vertices of the octahedron $J(4, 2)$ into its $3$ antipodal pairs $\{a, b\}, \{c, d\}, \{e, f\}$, ordered so that the $3$-term Plücker identity for $2 \times 2$ minors reads
$$
\sqrt{ef} = \sqrt{ab} + \sqrt{cd}.
$$
Set $x_1 := a + b$, $x_2 := c + d$, $x_3 := e + f$, so $x_1, x_2, x_3 \ge 0$ and $x_1 + x_2 + x_3 = 1$. For every vertex $u$ in a pair $\{u, v\}$ with sum $x = u + v$, the octahedron neighbor sum is $(A_{J(4,2)} w)_u = 1 - x$, so $u \le \frac{1 - x}{\mu}$ holds both when $u > 0$ (by definition of $\mu$) and trivially when $u = 0$. Summing each pair yields $x_r \le \frac{2}{\mu + 2}$ for each $r \in \{1, 2, 3\}$.

Assume for contradiction that $\mu > 1 + \sqrt{5}$. Then $\mu^2 - 2\mu - 4 > 0$, equivalently $\frac{\mu - 2}{\mu + 2} > \frac{1}{\mu + 1}$. Therefore, for every $r \in \{1, 2, 3\}$,
$$
x_r = 1 - \sum_{s \neq r} x_s \;\ge\; 1 - \frac{4}{\mu + 2} = \frac{\mu - 2}{\mu + 2} \;>\; \frac{1}{\mu + 1}.
$$
In particular, $M_1 := \frac{1 - x_1}{\mu}$ satisfies $0 < x_1 - M_1 \le M_1$, and since $a, b \in [x_1 - M_1, M_1]$ with $a + b = x_1$, the concave quadratic $a(x_1 - a)$ is minimized at the endpoints $a \in \{x_1 - M_1, M_1\}$:
$$
a b \ge M_1(x_1 - M_1) = \frac{(1 - x_1)((\mu + 1) x_1 - 1)}{\mu^2} > 0.
$$
The same bound holds for $cd$, while AM–GM gives $\sqrt{ef} \le \frac{x_3}{2}$. Defining $g(x) := \sqrt{(1 - x)((\mu + 1) x - 1)}$ on $\left[\frac{1}{\mu+1}, 1\right]$, the quadratic $q(x) = (1 - x)((\mu + 1) x - 1)$ satisfies $q > 0$ and $q'' = -2(\mu + 1) < 0$ on $\left(\frac{1}{\mu+1}, 1\right)$, so $g'' = \frac{2 q q'' - (q')^2}{4 q^{3/2}} < 0$ and $g$ is strictly concave. For fixed $x_3 \in \left(\frac{1}{\mu+1}, \frac{2}{\mu+2}\right]$, write $S_{12} := 1 - x_3$. Since $S_{12} - \frac{2}{\mu+2} = \frac{\mu}{\mu+2} - x_3 \ge \frac{\mu - 2}{\mu + 2} > \frac{1}{\mu + 1}$, the variable $x_1$ ranges over the closed interval $\left[\frac{\mu}{\mu+2} - x_3,\; \frac{2}{\mu+2}\right]$. By concavity of $x_1 \mapsto g(x_1) + g(S_{12} - x_1)$, its minimum is attained at the endpoints, where $\{x_1, x_2\} = \left\{\frac{2}{\mu+2},\; \frac{\mu}{\mu+2} - x_3\right\}$. Direct substitution gives
$$
g\!\left(\frac{2}{\mu + 2}\right) = \sqrt{\frac{\mu}{\mu + 2} \cdot \frac{\mu}{\mu + 2}} = \frac{\mu}{\mu + 2} \;\ge\; \frac{\mu}{2} x_3,
$$
and since $\frac{1}{\mu+1} < \frac{\mu}{\mu+2} - x_3 < 1$, we have $g\!\left(\frac{\mu}{\mu+2} - x_3\right) > 0$. Therefore
$$
\sqrt{ab} + \sqrt{cd} \;\ge\; \frac{g(x_1) + g(x_2)}{\mu} \;>\; \frac{1}{\mu} \cdot \frac{\mu}{2} x_3 = \frac{x_3}{2} \;\ge\; \sqrt{ef},
$$
contradicting the Plücker identity $\sqrt{ef} = \sqrt{ab} + \sqrt{cd}$. Thus $\mu \le 1 + \sqrt{5}$ and $F(4, 2) \le 3 + \sqrt{5}$.

*Attainment:* Set $a := \frac{3 - \sqrt{5}}{2} = \phi^{-2} \in (0, 1/2)$ and define $U^* \in \mathbb{R}^{4 \times 2}$ with rows
$$
u_1 = (\sqrt{a}, 0), \qquad u_2 = (-\sqrt{a}, 0), \qquad u_3 = \left(\sqrt{\tfrac{1}{2} - a},\; \tfrac{1}{\sqrt{2}}\right), \qquad u_4 = \left(\sqrt{\tfrac{1}{2} - a},\; -\tfrac{1}{\sqrt{2}}\right).
$$
Then $(U^*)^\top U^* = \mathrm{diag}(2a + 2(\frac{1}{2} - a),\; 2 \cdot \frac{1}{2}) = I_2$, so $U^* \in V_{4,2}$, with row squared norms $\|u_1\|^2 = \|u_2\|^2 = a$ and $\|u_3\|^2 = \|u_4\|^2 = 1 - a = \phi^{-1}$. The six squared $2 \times 2$ determinants are $w(\{1, 2\}) = 0$, $w(\{1, 3\}) = w(\{1, 4\}) = w(\{2, 3\}) = w(\{2, 4\}) = \frac{a}{2} = \frac{3 - \sqrt{5}}{4}$, and $w(\{3, 4\}) = 1 - 2a = \sqrt{5} - 2$. For all five nonsingular pairs, $\|U^*_{\mathcal{I}}{}^{-1}\|_F^2 = (\|u_i\|^2 + \|u_j\|^2) / w(\{i, j\})$ equals:
- for $\{1, 3\}, \{1, 4\}, \{2, 3\}, \{2, 4\}$: $\frac{a + (1 - a)}{a/2} = \frac{2}{a} = \frac{4}{3 - \sqrt{5}} = 3 + \sqrt{5}$;
- for $\{3, 4\}$: $\frac{2(1 - a)}{1 - 2a} = \frac{\sqrt{5} - 1}{\sqrt{5} - 2} = 3 + \sqrt{5}$.

Hence $F(4, 2) = 3 + \sqrt{5}$ and $\lim_{M \to \infty} \frac{x_2(\lambda^{(M+1)})}{y_2(\lambda^{(M+1)})} = \frac{3 + \sqrt{5}}{6}$. $\square$

---

## 5. Computational Verification

All exact algebraic identities, sharpness constructions, and numerical stress tests are verified independently by the standalone stdlib-only script `verify.py` (passes `python -O -W error`, zero `assert` statements, prints `ALL CHECKS PASSED`):
1. Exact $\mathbb{Q}(\sqrt{5})$ arithmetic verification of $U^* \in V_{4,2}$ (Theorem 4(4)): $\sum w = 1$, Plücker identity, and $\|U^*_{\mathcal{I}}{}^{-1}\|_F^2 = 3 + \sqrt{5}$ on all $5$ nonsingular $2$-subsets.
2. Exact $\mathbb{Q}(\sqrt{5})$ arithmetic verification of the icosahedral ETF $U_{\mathrm{icos}} \in V_{6,3}$ (Theorem 3(b)): $V^\top V = (5 + \sqrt{5}) I_3$, exact Rayleigh quotient $7$ on $J(6, 3)$, and exact $10 + 10$ split of $\|U_{\mathcal{I}}^{-1}\|_F^2 \in \{15 - 3\sqrt{5},\; 15 + 3\sqrt{5}\}$.
3. Exact rational (`fractions.Fraction`) verification of the Octahedron–Plücker SOS polynomial identity and the balanced repeated-simplex inverse trace formula (including exact matches $F(3m, 2) = 4m$).
4. Verification of Theorem 3(a): equispaced frames attain $\frac{4}{3} m - 2$ for $m = 3, \dots, 14$, and heavy-tailed/random rank-$2$ matrices never exceed $\frac{4}{3} m - 2$; verification of Theorem 3(b) and Jacobi duality across $(n, k) \in \{(4,2),(5,2),(5,3),(6,2),(6,3),(6,4),(7,3)\}$.
5. Exact rational verification of Lemma 2 across boundary and random spectra, plus constructive Givens-rotation Schur–Horn verification of Theorem 2 ($k = 1$, $k = n - 1$) and Theorem 1 (block Schur–Horn lower bound).
6. Direct verification of the finite-$M$ exact duality formula, monotonicity, and analytical remainder bound in Theorem 4(1).

---

## 6. Scope and Limitations

- **What is established unconditionally:**
  1. The universal two-sided tightness envelope $\frac{n}{(k+1)(n-k)} y_k(\lambda) \le x_k(\lambda) \le y_k(\lambda)$ for all $n \ge 2$, $1 \le k \le n - 1$, $\lambda \in \mathbb{R}_{>0}^n$ (Theorem 1).
  2. The complete equality dichotomy $x_k(\lambda) = y_k(\lambda)$ for all $\lambda > 0 \iff k \in \{1, n - 1\}$ (Theorem 2, combining the known boundary cases $k = n - 1$ from Amsel et al. and $k = 1$ from Zampaglione `zenodo.24409674` with our universal interior separation for all $2 \le k \le n - 2$).
  3. The sharp Grassmannian–Johnson Rayleigh bound $\frac{2}{3} k(n-k) + \frac{1}{3}\min(k, n-k)$, strictly improving the classical Avron–Boutsidis (2013) bound $k(n-k+1)$ for all $2 \le k \le n - 2$ and establishing a universal strict gap $\inf_\lambda x_k(\lambda)/y_k(\lambda) \le \frac{2}{3} + \frac{2}{3(k+1)} \le \frac{8}{9} < 1$ (Theorems 3 and 4(2)).
  4. Exact closed-form resolution of $F(n, k)$ and the spiked Fornace ratio for the infinite families $(3m, 2)$ and $(3m, 3m - 2)$ as well as $(4, 2)$ (Theorem 4(3)–(4)).
- **What remains open (not claimed here):**
  1. When both $k$ and $n - k$ grow simultaneously (e.g., $n = 2k$, $k \to \infty$), our unconditional theorems bracket $\lim_{M \to \infty} x_k(\lambda^{(M+1)}) / y_k(\lambda^{(M+1)})$ inside $\left[\frac{2}{k + 1},\; \frac{2}{3} + \frac{2}{3(k + 1)}\right]$ (with the deterministic repeated-simplex lower bound $G(2k, k) \ge 3k - 4$ giving $\sim \frac{4}{k}$). Determining the exact asymptotic exponent of $F(2k, k)$ remains open.
  2. For $(n, k)$ with $2 \le k \le n - 2$, it remains open whether $\inf_{\lambda \in \mathbb{R}_{>0}^n} x_k(\lambda)/y_k(\lambda)$ is always attained in the spiked limit $\lambda^{(M+1)}$ ($M \to \infty$).

---

## 7. References

1. N. Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394 (2026), Section 4.3 (Problem 4.7, M. Fornace).
2. H. Avron and C. Boutsidis, *Faster subset selection for matrices and applications*, SIAM J. Matrix Anal. Appl. 34(4) (2013), 1464–1499 (arXiv:1201.0127).
3. A. Deshpande and L. Rademacher, *Efficient volume sampling for row/column subset selection*, FOCS 2010, 329–338.
4. M. Fornace and M. Lindsey, *Column and row subset selection using nuclear scores*, arXiv:2407.17791 (2024).
5. V. Guruswami and A. K. Sinop, *Optimal column-based low-rank matrix reconstruction*, SODA 2012, 1207–1214.
6. A. Horn, *Doubly stochastic matrices and the diagonal of a rotation matrix*, Amer. J. Math. 76(3) (1954), 620–630.
7. F. Zampaglione, *Smallest cases of Problems 6.3–6.5 and 4.7 of arXiv:2602.05394*, Zenodo (2026), DOI: `10.5281/zenodo.24409674` (Note 3, Aug/Nov 2026).

## Statement, Method, Formal Verification, Limitations, and Reproduction

- **Statement:** Resolution of Problem 4.7 (`FORM-21771`) on volume sampling vs. deterministic Nystrom trace error: exact diagonal volume-sampling identity `y_k = (k+1)e_{k+1}/e_k`, Lemma 2 comparison inequality, Lemma 1(2), `k=1` analysis (`x_1 = y_1`), Theorem 3(a) Johnson-graph Rayleigh bound, Theorem 4(2) spiked-limit ratio arithmetic, and exact `F(4,2) = 3 + sqrt(5)`.
- **Method:** Elementary symmetric polynomial identities, positive-definite inverse-diagonal bounds, Johnson-graph Rayleigh quotient inequalities, and exact algebraic bounds establishing both lower and upper bounds for `F(4,2) = 3 + sqrt(5)`.
- **Formal Verification:** Machine-checked in Lean 4 + Mathlib (`Solution.lean`: 50 public theorems / 64 public declarations, 0 errors/warnings/info, standard axioms `[propext, Classical.choice, Quot.sound]` only) alongside standalone stdlib-only Python verifier `verify.py`.
- **Limitations:** Lean 4 formalizes all definitions, `yk_eq`, `lemma2`, Lemma 1(2), `k=1` identities + `xk_one_le_yk_one` + conditional `xk_one_eq_yk_one_of_witness`, `johnson_two_rayleigh`, `spiked_ratio_bound`, and unconditional `F(4,2) = 3 + sqrt(5)` (`stiefelConst_four_two`, `spiked_ratio_four_two`); Lemma 1(1), Schur-Horn, general-`k` Cauchy-Binet, `GL_2` normalization, Johnson-graph averaging, and the spiked-limit analysis are established in the paper write-up.
- **Reproduction:** Run `python -O -W error verify.py` (prints `ALL CHECKS PASSED`) and compile `Solution.lean` with Lean 4 + Mathlib.
