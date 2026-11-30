# [ARXC-30086] Solution: Complete Resolution of Takeru Matsuda's Section 4 Open Problem (Operator Sinkhorn / Bures Divergence)

## 1. Target Identification & Verbatim Primary Source

- **Catalog ID:** `ARXC-30086` (*Open problems in information geometry: a discussion at FDIG 2025*, eds. Tomonari Sei and Hiroshi Matsuzoe, `arXiv:2509.06989v1`, Sept 2025).
- **Specific Problem:** Section 4 (`_matsuda.tex`), contributed by **Takeru Matsuda** (The University of Tokyo).
- **Historical Lineage:** Originally posed by **Leonid Gurvits** (2004, *Classical complexity and quantum entanglement*, JCSS 69(3), Remark 4.8), highlighted as *"a major open question"* of operator scaling by **Martin Idel** (2016, *A review of matrix scaling and Sinkhorn's normal form for matrices and positive maps*, `arXiv:1609.06349`), investigated via quantum information geometry by **Takeru Matsuda and Tasuku Soma** (2022, *Information geometry of operator scaling*, Linear Algebra Appl. 649:240–267, `arXiv:2005.01453`), and re-posed as an open problem at FDIG 2025 (`arXiv:2509.06989v1`).

### Verbatim Statement (`arXiv:2509.06989v1`, file `_matsuda.tex`)

> \section{Takeru MATSUDA (The University of Tokyo)}
>
> Csisz{\'a}r \cite{Csiszar1975} is one of the early results of {information geometry}.
> He showed that the Sinkhorn algorithm for the matrix scaling problem \citep{Idel2016} can be interpreted as alternating e-projections and minimizes the Kullback--Leibler divergence.
> Recently, a quantum (non-commutative) generalization of {matrix scaling} called {operator scaling} has been found to appear in surprisingly many fields of mathematics, physics and computer science \citep{Idel2016}.
> Gurvits \cite{Gurvits2004} extended the {Sinkhorn algorithm} to operator scaling.
>
> Since the Sinkhorn algorithm for matrix scaling is equivalent to alternating minimization of the Kullback--Leibler divergence, it is natural to ask if some quantum analogue of the Kullback--Leibler divergence yields the same characterization of the operator Sinkhorn algorithm.
> Recently, \cite{MS2022} investigated the operator Sinkhorn algorithm from the viewpoint of {quantum information geometry} and showed that the operator Sinkhorn algorithm is interpreted as alternating e-projections with respect to the {symmetric logarithmic derivative (SLD) metric}.
> However, due to the non-vanishing torsion in the space of density matrices, it is still open whether the operator Sinkhorn algorithm can be written as alternating minimization of some divergence.

### Summary of Complete Resolution

We resolve every dimension of this 22-year-old problem completely and unconditionally for all bipartite dimensions $m, n \ge 2$ (and both doubly stochastic and general faithful target marginals $P \in S(\mathbb{C}^m), Q \in S(\mathbb{C}^n)$):

1. **Theorem 1 (Exact Positive Resolution — Alternating Divergence Minimization):** The answer to Matsuda's question is **YES**. For every strictly decreasing function $\phi : (0, 1] \to [0, \infty)$ with $\phi(1) = 0$ — in particular the **squared Bures distance** $d_B^2(\rho, \sigma) = 2(1 - F(\rho, \sigma))$ (equivalently, the measured Hellinger divergence) and the **sandwiched Rényi divergence of order $1/2$**, $\widetilde{D}_{1/2}(\rho \| \sigma) = -2\log F(\rho, \sigma)$ — the operator Sinkhorn algorithm (for both doubly stochastic and general marginals $P, Q$) is **exact** alternating minimization: simultaneously sequential 1st-argument projection (the exact analogue of Csiszár 1975 / Matsuda–Soma Corollary 2.3) and Csiszár–Tusnády alternating minimization on $\overline{\Pi_1(P)} \times \overline{\Pi_2(Q)}$, with unique global minimizer at every step and strict monotone descent.
2. **Theorem 2 (Metric Rigidity for All $C^2$ Unitarily Invariant Divergences):** Conversely, for all $m, n \ge 2$, any $C^2$ $U(mn)$-invariant divergence $D(\rho \| \sigma)$ realizing even the fixed doubly stochastic operator Sinkhorn projections $P_1, P_2$ must induce a Riemannian metric of the exact form $g_\rho(A, B) = \alpha(\lambda)\, g^{\mathrm{SLD}}_\rho(A, B) + \beta(\lambda)\,\operatorname{Tr}(\rho^{-1}A)\operatorname{Tr}(\rho^{-1}B)$. If $D$ is data-processing monotone (Petz metric), then $\beta \equiv 0$ and $\alpha$ is constant, forcing $g = c \cdot g^{\mathrm{SLD}}$.
3. **Theorem 3 (Complete Classification & Uniqueness Across Standard Quantum Divergences):** In stark contrast to classical matrix scaling (where *every* strictly convex $f$-divergence yields the Sinkhorn algorithm):
   - **(3a)** Across the entire 2-parameter **$\alpha$-$z$ Rényi family** $D_{\alpha, z}(\rho \| \sigma)$ ($\alpha \in (0,\infty)\setminus\{1\}, z > 0$, plus Umegaki $\alpha \to 1$; subsuming all Petz–Rényi and sandwiched Rényi divergences), $D_{\alpha, z}$ realizes operator Sinkhorn **if and only if** $(\alpha, z) = (\frac{1}{2}, \frac{1}{2})$, i.e., $\widetilde{D}_{1/2}(\rho \| \sigma) = -2\log F(\rho, \sigma)$.
   - **(3b)** Across **all** $C^2$ **Petz quantum $f$-divergences** $S_f(\rho \| \sigma)$ ($f(1)=f'(1)=0, f''(1)>0$, even without operator convexity), **none** realizes operator Sinkhorn — even the unique SLD-compatible symmetric candidate $f_{\mathrm{tri}}(t) = (t-1)^2/(t+1)$ fails with an explicit positive rational obstruction at every $m \ge 2$.
   - **(3c)** Across **all** $C^2$ **maximal (Matsumoto) quantum $f$-divergences** $\widehat{S}_f(\rho \| \sigma)$ (including Belavkin–Staszewski), **none** realizes operator Sinkhorn.
4. **Theorem 4 (Unconditional Impossibility of Single-Shot Limit Minimization & Generalized Pythagorean Theorem):** For all $m, n \ge 2$, we construct an explicit rational block-diagonal state $\rho_0^{(n,m)} \in S(\mathbb{C}^{mn})$ for which right-first operator Sinkhorn converges in one step to a diagonal-block fixed point $\rho_*^{(2)}$, while left-first operator Sinkhorn freezes a strictly non-diagonal eigenbasis at step 1 (with exact off-diagonal invariant $E_{01} = 432(5n-8) > 0$ and eigenvalue cross-ratio invariant $49 \neq 1$), proving analytically that $\rho_*^{(1)}(\rho_0^{(n,m)}) \neq \rho_*^{(2)}(\rho_0^{(n,m)})$. Consequently, **no** divergence $D : S(\mathbb{C}^{mn}) \times S(\mathbb{C}^{mn}) \to \mathbb{R}_{\ge 0}$ (with zero regularity assumptions) can satisfy both alternating minimization and the generalized Pythagorean / single-shot limit-projection property. This completely resolves the paradox in Matsuda & Soma (2022, Section 5.2), where $\widetilde{D}_{1/2}$ was numerically dismissed solely because it fails single-shot limit minimization at $\rho_*$, even though it *is* the exact alternating-minimization divergence of the algorithm.

---

## 3. Preliminaries and Notation

Let $m, n \ge 1$ be integers and $d = mn$. Denote by $\mathrm{Herm}(k)$ the real vector space of $k \times k$ Hermitian matrices, $\mathrm{Herm}_0(k) = \{X \in \mathrm{Herm}(k) : \operatorname{Tr} X = 0\}$, $\mathrm{PD}(k) = \{X \in \mathrm{Herm}(k) : X \succ 0\}$, $\mathrm{PSD}(k) = \{X \in \mathrm{Herm}(k) : X \succeq 0\}$, and
$$S(\mathbb{C}^k) := \{ \rho \in \mathrm{PD}(k) : \operatorname{Tr}\rho = 1 \}, \qquad \overline{S(\mathbb{C}^k)} := \{ \rho \in \mathrm{PSD}(k) : \operatorname{Tr}\rho = 1 \}.$$
On $\mathbb{C}^n \otimes \mathbb{C}^m \cong \mathbb{C}^{mn}$, a matrix $M = \sum_{i,j=1}^n E_{ij} \otimes M_{ij}$ ($M_{ij} \in \mathbb{C}^{m \times m}$) has partial traces
$$\operatorname{Tr}_1(M) := \sum_{i=1}^n M_{ii} \in \mathbb{C}^{m \times m}, \qquad \operatorname{Tr}_2(M) := \sum_{i,j=1}^n \operatorname{Tr}(M_{ij})\, E_{ij} \in \mathbb{C}^{n \times n},$$
which satisfy the adjointness identities $\operatorname{Tr}\bigl((I_n \otimes A) M\bigr) = \operatorname{Tr}\bigl(A \operatorname{Tr}_1(M)\bigr)$ and $\operatorname{Tr}\bigl((B \otimes I_m) M\bigr) = \operatorname{Tr}\bigl(B \operatorname{Tr}_2(M)\bigr)$ for all $A \in \mathbb{C}^{m \times m}, B \in \mathbb{C}^{n \times n}$.

For $A, B \in \mathrm{PD}(k)$, their **matrix geometric mean** is
$$A \# B := A^{1/2}\bigl(A^{-1/2} B A^{-1/2}\bigr)^{1/2} A^{1/2} \in \mathrm{PD}(k),$$
which is the unique positive definite solution $X \in \mathrm{PD}(k)$ of the algebraic Riccati equation $X A^{-1} X = B$ (proof of uniqueness: $X A^{-1} X = B \iff (A^{-1/2} X A^{-1/2})^2 = A^{-1/2} B A^{-1/2}$, and every positive definite matrix has a unique positive definite square root). In particular, $(A \# B)^{-1} = A^{-1} \# B^{-1}$ and $A \# B = B \# A$.

Given target marginals $P \in S(\mathbb{C}^m)$ and $Q \in S(\mathbb{C}^n)$, define the marginal submanifolds and their compact closures
$$\Pi_1(P) := \{\rho \in S(\mathbb{C}^{mn}) : \operatorname{Tr}_1 \rho = P\}, \qquad \overline{\Pi_1(P)} := \{\rho \in \overline{S(\mathbb{C}^{mn})} : \operatorname{Tr}_1 \rho = P\},$$
$$\Pi_2(Q) := \{\rho \in S(\mathbb{C}^{mn}) : \operatorname{Tr}_2 \rho = Q\}, \qquad \overline{\Pi_2(Q)} := \{\rho \in \overline{S(\mathbb{C}^{mn})} : \operatorname{Tr}_2 \rho = Q\}.$$
In the standard doubly stochastic case $P = \frac{1}{m} I_m$, $Q = \frac{1}{n} I_n$, we write simply $\Pi_1 := \Pi_1(\frac{1}{m} I_m)$ and $\Pi_2 := \Pi_2(\frac{1}{n} I_n)$.

Following Matsuda & Soma (2022, Sections 3–4), the **operator Sinkhorn projections** $P_{1, P} : S(\mathbb{C}^{mn}) \to \Pi_1(P)$ and $P_{2, Q} : S(\mathbb{C}^{mn}) \to \Pi_2(Q)$ are defined by
$$P_{1, P}(\sigma) := (I_n \otimes L)\,\sigma\,(I_n \otimes L), \qquad L := (\operatorname{Tr}_1 \sigma)^{-1} \# P \in \mathrm{PD}(m),$$
$$P_{2, Q}(\sigma) := (R \otimes I_m)\,\sigma\,(R \otimes I_m), \qquad R := (\operatorname{Tr}_2 \sigma)^{-1} \# Q \in \mathrm{PD}(n).$$
(In the doubly stochastic case, $P_1(\sigma) := P_{1, \frac{1}{m} I_m}(\sigma)$ has $L = \frac{1}{\sqrt{m}}(\operatorname{Tr}_1 \sigma)^{-1/2}$, and $P_2(\sigma) := P_{2, \frac{1}{n} I_n}(\sigma)$ has $R = \frac{1}{\sqrt{n}}(\operatorname{Tr}_2 \sigma)^{-1/2}$.) Indeed, $\operatorname{Tr}_1(P_{1,P}(\sigma)) = L(\operatorname{Tr}_1\sigma)L = P$ by the Riccati equation for $L$, and $\operatorname{Tr}_2(P_{2,Q}(\sigma)) = R(\operatorname{Tr}_2\sigma)R = Q$.

The **Uhlmann–Jozsa fidelity** of $\rho \in \mathrm{PSD}(d)$ and $\sigma \in \mathrm{PD}(d)$ is
$$F(\rho, \sigma) := \operatorname{Tr}\Bigl(\bigl(\sigma^{1/2} \rho \sigma^{1/2}\bigr)^{1/2}\Bigr).$$
The **symmetric logarithmic derivative (SLD) Riemannian metric** on $S(\mathbb{C}^d)$ is $g^{\mathrm{SLD}}_\rho(A, B) := \operatorname{Tr}(L_A B)$ where $L_A \in \mathrm{Herm}_0(d)$ is the unique solution of $L_A \rho + \rho L_A = 2 A$; in an eigenbasis of $\rho = \operatorname{diag}(\lambda_1, \dots, \lambda_d)$,
$$g^{\mathrm{SLD}}_\rho(A, B) = \sum_{p, q=1}^d \frac{2}{\lambda_p + \lambda_q}\, A_{pq} B_{qp}.$$

---

## 4. Complete Rigorous Proofs

### 4.1 Theorem 1: Exact Divergence Characterization of Operator Sinkhorn

We first give a completely self-contained elementary proof of the variational representation of $F(\rho, \sigma)$ together with its sharp equality condition on $\mathrm{PSD}(d) \times \mathrm{PD}(d)$.

**Lemma 1.1 (Variational Formula for Fidelity with Exact Equality Condition).**
Let $\rho \in \mathrm{PSD}(d)$ and $\sigma \in \mathrm{PD}(d)$. Then:
1. For every $Y \in \mathrm{PD}(d)$,
   $$F(\rho, \sigma) \le \frac{1}{2}\Bigl(\operatorname{Tr}(Y\rho) + \operatorname{Tr}(Y^{-1}\sigma)\Bigr),$$
   with equality if and only if $Y \rho Y = \sigma$ (equivalently $\rho = Y^{-1}\sigma Y^{-1}$, which in particular forces $\rho \in \mathrm{PD}(d)$ and $Y = \sigma \# \rho^{-1}$).
2. If $\rho \in \mathrm{PD}(d)$, then $F(\rho, \sigma) = \min_{Y \in \mathrm{PD}(d)} \frac{1}{2}(\operatorname{Tr}(Y\rho) + \operatorname{Tr}(Y^{-1}\sigma)) = F(\sigma, \rho)$.
3. For $\rho \in \overline{S(\mathbb{C}^d)}$ and $\sigma \in S(\mathbb{C}^d)$, $0 \le F(\rho, \sigma) \le 1$, with $F(\rho, \sigma) = 1$ if and only if $\rho = \sigma$.

*Proof.*
Set $M := \sigma^{1/2} \rho^{1/2} \in \mathbb{C}^{d \times d}$. Since $M M^\dagger = \sigma^{1/2} \rho \sigma^{1/2} \succeq 0$, let $M = |M^\dagger| U$ be a polar decomposition with $|M^\dagger| := (M M^\dagger)^{1/2} = (\sigma^{1/2}\rho\sigma^{1/2})^{1/2} \succeq 0$ and $U \in U(d)$ unitary. Then $M^\dagger = U^\dagger |M^\dagger|$, so $U M^\dagger = |M^\dagger|$ and
$$\operatorname{Tr}(M^\dagger U) = \operatorname{Tr}(U M^\dagger) = \operatorname{Tr}(|M^\dagger|) = F(\rho, \sigma) \in \mathbb{R}_{\ge 0}.$$
For any $Y \in \mathrm{PD}(d)$, define $A := Y^{1/2} \rho^{1/2}$ and $B := Y^{-1/2} \sigma^{1/2} U$. Then
$$\operatorname{Tr}(A^\dagger A) = \operatorname{Tr}(\rho^{1/2} Y \rho^{1/2}) = \operatorname{Tr}(Y\rho), \qquad \operatorname{Tr}(B^\dagger B) = \operatorname{Tr}(U^\dagger \sigma^{1/2} Y^{-1} \sigma^{1/2} U) = \operatorname{Tr}(Y^{-1}\sigma),$$
$$A^\dagger B = \rho^{1/2} Y^{1/2} Y^{-1/2} \sigma^{1/2} U = \rho^{1/2} \sigma^{1/2} U = M^\dagger U \implies \operatorname{Tr}(A^\dagger B) = \operatorname{Tr}(B^\dagger A) = F(\rho, \sigma).$$
Therefore
$$0 \le \|A - B\|_F^2 = \operatorname{Tr}\bigl((A - B)^\dagger (A - B)\bigr) = \operatorname{Tr}(Y\rho) + \operatorname{Tr}(Y^{-1}\sigma) - 2 F(\rho, \sigma),$$
yielding $F(\rho, \sigma) \le \frac{1}{2}(\operatorname{Tr}(Y\rho) + \operatorname{Tr}(Y^{-1}\sigma))$.

Equality holds iff $A = B$, i.e., $Y^{1/2}\rho^{1/2} = Y^{-1/2}\sigma^{1/2} U \iff Y\rho^{1/2} = \sigma^{1/2} U$.
- ($\Rightarrow$) If $Y\rho^{1/2} = \sigma^{1/2} U$, multiplying on the right by its adjoint $\rho^{1/2} Y = U^\dagger \sigma^{1/2}$ gives $Y\rho Y = \sigma^{1/2} U U^\dagger \sigma^{1/2} = \sigma$.
- ($\Leftarrow$) Conversely, if $Y\rho Y = \sigma$ with $Y \in \mathrm{PD}(d)$, then $\rho = Y^{-1}\sigma Y^{-1} \in \mathrm{PD}(d)$. Set $V := \sigma^{-1/2} Y \rho^{1/2}$. Then $V V^\dagger = \sigma^{-1/2} Y \rho Y \sigma^{-1/2} = I_d$, so $V \in U(d)$ is unitary, and
  $$M = \sigma^{1/2}\rho^{1/2} = (\sigma^{1/2} Y^{-1} \sigma^{1/2}) V.$$
  Since $\sigma^{1/2} Y^{-1} \sigma^{1/2} \in \mathrm{PD}(d)$ and $M$ is invertible, uniqueness of polar decomposition implies $V = U$, hence $Y\rho^{1/2} = \sigma^{1/2} U$, i.e., $A = B$, giving equality.

For (2), when $\rho \in \mathrm{PD}(d)$, taking $Y = \sigma \# \rho^{-1} \in \mathrm{PD}(d)$ satisfies $Y \rho Y = \sigma$ and attains the minimum; the change of variable $Y \mapsto Y^{-1}$ shows $F(\rho, \sigma) = F(\sigma, \rho)$. For (3), taking $Y = I_d$ gives $F(\rho, \sigma) \le \frac{1}{2}(\operatorname{Tr}\rho + \operatorname{Tr}\sigma) = 1$, with equality iff $I_d \rho I_d = \sigma$. $\square$

---

**Theorem 1 (Exact Alternating Divergence Minimization for Operator Sinkhorn).**
Let $m, n \ge 1$, let $P \in S(\mathbb{C}^m)$ and $Q \in S(\mathbb{C}^n)$, and let $\phi : [0, 1] \to [0, \infty]$ be any strictly decreasing function on $(0, 1]$ with $\phi(1) = 0$. Define the symmetric divergence $D_\phi(\rho \| \sigma) := \phi(F(\rho, \sigma))$ on $\overline{S(\mathbb{C}^{mn})} \times S(\mathbb{C}^{mn})$. Then for every $\sigma \in S(\mathbb{C}^{mn})$:
1. $P_{1, P}(\sigma) = (I_n \otimes L)\,\sigma\,(I_n \otimes L)$ (where $L = (\operatorname{Tr}_1\sigma)^{-1} \# P$) is the **unique** global minimizer of $\rho \mapsto D_\phi(\rho \| \sigma)$ over the entire compact closure $\overline{\Pi_1(P)}$, with minimum value
   $$\min_{\rho \in \overline{\Pi_1(P)}} D_\phi(\rho \| \sigma) = D_\phi\bigl(P_{1, P}(\sigma) \| \sigma\bigr) = \phi\bigl(F(P, \operatorname{Tr}_1 \sigma)\bigr).$$
2. $P_{2, Q}(\sigma) = (R \otimes I_m)\,\sigma\,(R \otimes I_m)$ (where $R = (\operatorname{Tr}_2\sigma)^{-1} \# Q$) is the **unique** global minimizer of $\rho \mapsto D_\phi(\rho \| \sigma)$ over $\overline{\Pi_2(Q)}$, with minimum value
   $$\min_{\rho \in \overline{\Pi_2(Q)}} D_\phi(\rho \| \sigma) = D_\phi\bigl(P_{2, Q}(\sigma) \| \sigma\bigr) = \phi\bigl(F(Q, \operatorname{Tr}_2 \sigma)\bigr).$$
3. Consequently, for every initial $\rho_0 \in S(\mathbb{C}^{mn})$, the operator Sinkhorn iteration $\rho_{2k+1} = P_{1,P}(\rho_{2k})$, $\rho_{2k+2} = P_{2,Q}(\rho_{2k+1})$ coincides with **both**:
   - **Sequential 1st-argument divergence projection:**
     $$\rho_{2k+1} = \arg\min_{\rho \in \overline{\Pi_1(P)}} D_\phi(\rho \| \rho_{2k}), \qquad \rho_{2k+2} = \arg\min_{\rho \in \overline{\Pi_2(Q)}} D_\phi(\rho \| \rho_{2k+1});$$
   - **Csiszár–Tusnády alternating minimization** of the single joint objective $D_\phi(\rho_1, \rho_2)$ over $(\rho_1, \rho_2) \in \overline{\Pi_1(P)} \times \overline{\Pi_2(Q)}$:
     $$\rho_{2k+1} = \arg\min_{\rho_1 \in \overline{\Pi_1(P)}} D_\phi(\rho_1, \rho_{2k}), \qquad \rho_{2k+2} = \arg\min_{\rho_2 \in \overline{\Pi_2(Q)}} D_\phi(\rho_{2k+1}, \rho_2),$$
     with strict monotone descent
     $$D_\phi(\rho_1, \rho_2) \ge D_\phi(\rho_3, \rho_2) \ge D_\phi(\rho_3, \rho_4) \ge \cdots \ge 0$$
     (and starting from $D_\phi(\rho_0, \rho_1)$ if $\rho_0 \in \Pi_2(Q)$), where every inequality is strict unless the iterate already lies in $\Pi_1(P) \cap \Pi_2(Q)$.

In particular, taking $\phi(t) = 2(1 - t)$ yields the **squared Bures distance** $d_B^2(\rho, \sigma) = 2(1 - F(\rho, \sigma))$ (which equals the measured Hellinger divergence by Fuchs–Caves 1995), and taking $\phi(t) = -2\log t$ yields the **sandwiched Rényi divergence of order $1/2$**, $\widetilde{D}_{1/2}(\rho \| \sigma) = -2\log F(\rho, \sigma)$, both of which are $C^\infty$, $U(mn)$-invariant, CPTP-monotone quantum divergences inducing (a constant multiple of) $g^{\mathrm{SLD}}$.

*Proof.*
Fix $\sigma \in S(\mathbb{C}^{mn})$ and set $\sigma_1 := \operatorname{Tr}_1(\sigma) \in S(\mathbb{C}^m)$ and $L := \sigma_1^{-1} \# P \in \mathrm{PD}(m)$, so $L \sigma_1 L = P$ and hence $L^{-1} P L^{-1} = \sigma_1$. Let $Y := I_n \otimes L^{-1} \in \mathrm{PD}(mn)$, so $Y^{-1} = I_n \otimes L$. For any $\rho \in \overline{\Pi_1(P)}$, we have $\operatorname{Tr}_1(\rho) = P$, and Lemma 1.1(1) gives
$$F(\rho, \sigma) \le \frac{1}{2}\Bigl(\operatorname{Tr}\bigl((I_n \otimes L^{-1})\rho\bigr) + \operatorname{Tr}\bigl((I_n \otimes L)\sigma\bigr)\Bigr) = \frac{1}{2}\Bigl(\operatorname{Tr}(L^{-1} P) + \operatorname{Tr}(L \sigma_1)\Bigr).$$
Applying Lemma 1.1(1) to the pair $(P, \sigma_1) \in S(\mathbb{C}^m)^2$ with $Y_m = L^{-1}$ (which satisfies $L^{-1} P L^{-1} = \sigma_1$) yields
$$\frac{1}{2}\Bigl(\operatorname{Tr}(L^{-1} P) + \operatorname{Tr}(L \sigma_1)\Bigr) = F(P, \sigma_1).$$
Thus $F(\rho, \sigma) \le F(P, \operatorname{Tr}_1 \sigma)$ for all $\rho \in \overline{\Pi_1(P)}$, with equality (by Lemma 1.1(1)) if and only if $Y \rho Y = \sigma$, i.e.,
$$\rho = Y^{-1} \sigma Y^{-1} = (I_n \otimes L)\,\sigma\,(I_n \otimes L) = P_{1, P}(\sigma) \in \Pi_1(P).$$
Since $\phi$ is strictly decreasing on $(0, 1]$ and $F(P, \sigma_1) > 0$, $P_{1, P}(\sigma)$ is the unique global minimizer of $D_\phi(\cdot \| \sigma)$ over $\overline{\Pi_1(P)}$, with minimum value $\phi(F(P, \operatorname{Tr}_1 \sigma))$. Part (2) follows identically by swapping the two tensor factors. Part (3) follows from (1), (2), and the symmetry $D_\phi(\rho \| \sigma) = D_\phi(\sigma \| \rho)$ (Lemma 1.1(2)): once $\rho_1 \in \Pi_1(P)$ and $\rho_2 \in \Pi_2(Q)$, for every $k \ge 1$ we have $\rho_{2k+1} = \arg\min_{\rho \in \overline{\Pi_1(P)}} D_\phi(\rho, \rho_{2k})$, which gives $D_\phi(\rho_{2k+1}, \rho_{2k}) \le D_\phi(\rho_{2k-1}, \rho_{2k})$ with equality iff $\rho_{2k+1} = \rho_{2k-1} \in \Pi_1(P) \cap \Pi_2(Q)$, and $\rho_{2k+2} = \arg\min_{\sigma \in \overline{\Pi_2(Q)}} D_\phi(\rho_{2k+1}, \sigma)$, which gives $D_\phi(\rho_{2k+1}, \rho_{2k+2}) \le D_\phi(\rho_{2k+1}, \rho_{2k})$ with equality iff $\rho_{2k+2} = \rho_{2k} \in \Pi_1(P) \cap \Pi_2(Q)$. $\square$

*Remark (Diagonal specialization).* When $\rho = \operatorname{diag}(p_{ij})$ and $\sigma = \operatorname{diag}(q_{ij})$ are diagonal (classical matrix scaling), $F(\rho, \sigma) = \sum_{i,j} \sqrt{p_{ij} q_{ij}}$, so $d_B^2$ reduces to the squared Hellinger distance $2(1 - \sum_{i,j}\sqrt{p_{ij}q_{ij}})$ and $\widetilde{D}_{1/2}$ reduces to the classical Rényi-$1/2$ divergence $-2\log\sum_{i,j}\sqrt{p_{ij}q_{ij}}$, whose alternating projections coincide with Sinkhorn–Knopp scaling.

---

### 4.2 Theorem 2: Metric Rigidity for All $C^2$ Unitarily Invariant Divergences

**Theorem 2 (Metric Rigidity).**
Let $m, n \ge 2$ and $d = mn$. Suppose $D : S(\mathbb{C}^d) \times S(\mathbb{C}^d) \to \mathbb{R}_{\ge 0}$ is a $C^2$ unitarily invariant divergence ($D(\rho\|\sigma) = 0 \iff \rho = \sigma$, $D(U\rho U^\dagger \| U\sigma U^\dagger) = D(\rho\|\sigma)$ for all $U \in U(d)$, with positive definite Riemannian metric $g_\rho(A, B) := -d_1 d_2 D(\rho\|\rho)[A, B]$). Suppose $D$ realizes the doubly stochastic operator Sinkhorn projections:
$$P_1(\sigma) \in \arg\min_{\rho \in \Pi_1} D(\rho \| \sigma) \quad\text{and}\quad P_2(\sigma) \in \arg\min_{\rho \in \Pi_2} D(\rho \| \sigma) \qquad \forall \sigma \in S(\mathbb{C}^d).$$
Then for every $\rho \in S(\mathbb{C}^d)$ with spectrum $\lambda = (\lambda_1, \dots, \lambda_d) \in \Delta^\circ_{d-1}$, there exist scalars $\alpha(\lambda) > 0$ and $\beta(\lambda) \in \mathbb{R}$ such that for all $A, B \in T_\rho S(\mathbb{C}^d) = \mathrm{Herm}_0(d)$,
$$g_\rho(A, B) = \alpha(\lambda)\, g^{\mathrm{SLD}}_\rho(A, B) + \beta(\lambda)\,\operatorname{Tr}(\rho^{-1} A)\operatorname{Tr}(\rho^{-1} B).$$
In particular, if $g$ is a Petz monotone metric (e.g., if $D$ satisfies the data-processing inequality under CPTP maps), then $\beta(\lambda) \equiv 0$ and $\alpha(\lambda) \equiv c > 0$ is constant, so $g = c \cdot g^{\mathrm{SLD}}$.

*Proof.*
By swapping the two tensor factors if necessary, we may assume without loss of generality that $n \ge m \ge 2$; we will use only the condition for $P_1$ on $\Pi_1$.

**Step 1 (Infinitesimal orthogonality).** Fix $\rho \in \Pi_1$ and any $K \in \mathrm{Herm}_0(m)$, and set $\tilde{K} := I_n \otimes K$. For small $t \in \mathbb{R}$, $H(t) := I_m + t K \in \mathrm{PD}(m)$, and $\sigma(t) := c(t)(I_n \otimes H(t))\rho(I_n \otimes H(t))$ (with $c(t) = 1/\operatorname{Tr}(H(t)^2 \cdot \frac{1}{m}I_m) = (1 + \frac{t^2}{m}\operatorname{Tr} K^2)^{-1}$) satisfies $P_1(\sigma(t)) = \rho$ because $\operatorname{Tr}_1(\sigma(t)) = \frac{c(t)}{m} H(t)^2 \implies \frac{1}{\sqrt{m}}(\operatorname{Tr}_1\sigma(t))^{-1/2} = c(t)^{-1/2} H(t)^{-1}$. Hence $d_1 D(\rho \| \sigma(t))[X] = 0$ for all $X \in T_\rho \Pi_1 = \{X \in \mathrm{Herm}_0(d) : \operatorname{Tr}_1 X = 0\}$. Differentiating at $t = 0$, where $\dot\sigma(0) = \tilde{K}\rho + \rho\tilde{K}$, yields
$$g_\rho\bigl(X,\; \tilde{K}\rho + \rho\tilde{K}\bigr) = 0 \qquad \forall X \in T_\rho \Pi_1,\;\forall K \in \mathrm{Herm}_0(m).$$
Define the symmetric positive definite linear operator $\mathcal{G}_\rho : \mathrm{Herm}_0(d) \to \mathrm{Herm}_0(d)$ by $g_\rho(A, B) = \operatorname{Tr}(A\,\mathcal{G}_\rho(B))$. The orthogonal complement of $T_\rho \Pi_1$ in $\mathrm{Herm}_0(d)$ under the Hilbert–Schmidt inner product is $\{I_n \otimes \Lambda : \Lambda \in \mathrm{Herm}_0(m)\}$. Hence, for every $\rho \in \Pi_1$ and every $K \in \mathrm{Herm}_0(m)$, there exists $\Lambda \in \mathrm{Herm}_0(m)$ such that
$$\mathcal{G}_\rho\bigl((I_n \otimes K)\rho + \rho(I_n \otimes K)\bigr) = I_n \otimes \Lambda. \tag{1}$$

**Step 2 (Structure of $U(d)$-invariant metrics).** By continuity of $g$, it suffices to prove the theorem on the dense open set of spectra $\lambda = (\lambda_1, \dots, \lambda_d) \in \Delta^\circ_{d-1}$ with pairwise distinct entries. For $\rho = \sum_{p=1}^d \lambda_p |u_p\rangle\langle u_p|$ with orthonormal eigenbasis $\{|u_p\rangle\}$, invariance of $g_\rho$ under the stabilizer $U(1)^d$ (acting by $|u_p\rangle \mapsto e^{i\theta_p}|u_p\rangle$) forces $\mathcal{G}_\rho$ to preserve the diagonal subspace and every off-diagonal root space $\mathrm{span}_{\mathbb{R}}\{E_{pq}+E_{qp}, i(E_{pq}-E_{qp})\}$ ($p < q$), where $E_{pq} := |u_p\rangle\langle u_q|$:
$$\mathcal{G}_\rho(E_{pq}) = c_{pq}(\lambda)\, E_{pq} \quad (p \neq q,\; c_{pq} = c_{qp} > 0), \qquad \mathcal{G}_\rho(\operatorname{diag}(a)) = \operatorname{diag}(D(\lambda) a) \pmod{\mathbb{R} I_d}$$
for all $a \in \mathbf{1}^\perp := \{a \in \mathbb{R}^d : \sum_{p=1}^d a_p = 0\}$, where $D(\lambda) \in \mathbb{R}^{d \times d}$ is a symmetric matrix defining $g_\rho(\operatorname{diag}(a), \operatorname{diag}(b)) = a^\top D(\lambda) b$ on $\mathbf{1}^\perp$.

**Step 3 (Explicit shift basis and rotated eigenbases in $\Pi_1$).** Since $n \ge m \ge 2$, let $\omega := e^{2\pi i/m}$ and define $mn = d$ vectors in $\mathbb{C}^n \otimes \mathbb{C}^m$ indexed by $(r, s) \in \{0, \dots, n-1\} \times \{0, \dots, m-1\}$:
$$|b_{r, s}\rangle := \frac{1}{\sqrt{m}} \sum_{a=0}^{m-1} \omega^{s(a + \delta_{r, 1})}\, |(a + r) \bmod n\rangle \otimes |a\rangle.$$
We verify three exact properties:
1. *Orthonormality:* For $(r, s)$ and $(r', s')$, since $a \in \{0, \dots, m-1\}$ and $m \le n$, $(a+r)\bmod n = (a+r')\bmod n \iff r = r'$, so $\langle b_{r', s'} | b_{r, s} \rangle = \delta_{r, r'}\frac{1}{m}\sum_{a=0}^{m-1} \omega^{(s - s')(a + \delta_{r, 1})} = \delta_{r, r'}\delta_{s, s'}$.
2. *Uniform marginals:* For every $(r, s)$, the first-factor indices $(a+r)\bmod n$ ($a = 0, \dots, m-1$) are pairwise distinct (as $m \le n$), so
   $$\operatorname{Tr}_1\bigl(|b_{r, s}\rangle\langle b_{r, s}|\bigr) = \frac{1}{m} \sum_{a=0}^{m-1} |a\rangle\langle a| = \frac{1}{m} I_m.$$
3. *Uniform cross-marginals:* For every $s \in \{0, \dots, m-1\}$,
   $$\operatorname{Tr}_1\bigl(|b_{0, s}\rangle\langle b_{1, s}|\bigr) = \frac{1}{m} \sum_{a, c=0}^{m-1} \omega^{sa - s(c+1)} \delta_{a,\, (c+1)\bmod n}\, |a\rangle\langle c| = \frac{1}{m} J_m,$$
   where $J_m := \sum_{c=0}^{m-2} |c+1\rangle\langle c| + \delta_{m, n} |0\rangle\langle m-1| \in \mathbb{C}^{m \times m}$ is independent of $s$.

Now choose any four distinct indices $p_1, p_2, p_3, p_4 \in \{1, \dots, d\}$ and place them at positions $(0, 0), (1, 0), (0, 1), (1, 1)$ via a bijection $\pi : \{1, \dots, d\} \to \{0,\dots,n-1\} \times \{0,\dots,m-1\}$. For angles $\theta, \phi \in (-\frac{\pi}{4}, \frac{\pi}{4}) \setminus \{0\}$, form the rotated orthonormal basis $\{|u_p\rangle\}_{p=1}^d$ by replacing $|b_{0,0}\rangle, |b_{1,0}\rangle$ and $|b_{0,1}\rangle, |b_{1,1}\rangle$ with
$$|u_{p_1}\rangle = \cos\theta\,|b_{0,0}\rangle + \sin\theta\,|b_{1,0}\rangle, \qquad |u_{p_2}\rangle = -\sin\theta\,|b_{0,0}\rangle + \cos\theta\,|b_{1,0}\rangle,$$
$$|u_{p_3}\rangle = \cos\phi\,|b_{0,1}\rangle + \sin\phi\,|b_{1,1}\rangle, \qquad |u_{p_4}\rangle = -\sin\phi\,|b_{0,1}\rangle + \cos\phi\,|b_{1,1}\rangle,$$
leaving all other basis vectors $|u_p\rangle = |b_{\pi(p)}\rangle$ unchanged. Set $\rho := \sum_{p=1}^d \lambda_p |u_p\rangle\langle u_p|$. Using properties (2) and (3),
$$\operatorname{Tr}_1(\rho) = \frac{1}{m} I_m + \frac{1}{2m}\Bigl((\lambda_{p_1} - \lambda_{p_2})\sin(2\theta) + (\lambda_{p_3} - \lambda_{p_4})\sin(2\phi)\Bigr)\bigl(J_m + J_m^\dagger\bigr).$$
Since $\lambda_{p_1} \neq \lambda_{p_2}$ and $\lambda_{p_3} \neq \lambda_{p_4}$, we can pick small nonzero $\theta, \phi \in (-\frac{\pi}{4}, \frac{\pi}{4})\setminus\{0\}$ satisfying
$$(\lambda_{p_1} - \lambda_{p_2})\sin(2\theta) + (\lambda_{p_3} - \lambda_{p_4})\sin(2\phi) = 0, \tag{2}$$
which ensures $\rho \in \Pi_1$ with exact spectrum $\lambda$.

**Step 4 (Evaluating (1) on $K = J_m + J_m^\dagger$).** Set $K := J_m + J_m^\dagger \in \mathrm{Herm}_0(m)$ and $\tilde{K} := I_n \otimes K$. By property (3), for any $A \in \mathrm{Herm}_0(m)$,
$$\langle b_{r, s} | (I_n \otimes A) | b_{r, s} \rangle = \frac{1}{m}\operatorname{Tr}(A) = 0, \qquad \langle b_{0, s} | (I_n \otimes A) | b_{1, s} \rangle = \frac{1}{m}\operatorname{Tr}(A J_m^\dagger).$$
Setting $\gamma(A) := \frac{1}{m}\operatorname{Re}\operatorname{Tr}(A J_m^\dagger)$, the diagonal entries and the $(p_1, p_2)$ real off-diagonal entry of $I_n \otimes A$ in the rotated basis $\{|u_p\rangle\}$ are:
$$\langle u_p | (I_n \otimes A) | u_p \rangle = \begin{cases} +\gamma(A)\sin(2\theta) & p = p_1, \\ -\gamma(A)\sin(2\theta) & p = p_2, \\ +\gamma(A)\sin(2\phi) & p = p_3, \\ -\gamma(A)\sin(2\phi) & p = p_4, \\ 0 & p \notin \{p_1,p_2,p_3,p_4\}, \end{cases} \qquad \operatorname{Re}\langle u_{p_1} | (I_n \otimes A) | u_{p_2} \rangle = \gamma(A)\cos(2\theta).$$
For $A = K = J_m + J_m^\dagger$, we have $c_0 := \gamma(K) = \frac{1}{m}\operatorname{Tr}(J_m J_m^\dagger + J_m^2) > 0$ (explicitly $c_0 = 2$ if $m = n = 2$, $c_0 = 1$ if $m = n \ge 3$, and $c_0 = \frac{m-1}{m}$ if $m < n$). Now apply (1) to $\tilde{K}\rho + \rho\tilde{K}$, obtaining $\mathcal{G}_\rho(\tilde{K}\rho + \rho\tilde{K}) = I_n \otimes \Lambda$ for some $\Lambda \in \mathrm{Herm}_0(m)$:
- Comparing the real part of the $(p_1, p_2)$ entry (where $\cos(2\theta) \neq 0$) gives
  $$c_{p_1 p_2}(\lambda)(\lambda_{p_1} + \lambda_{p_2})\, c_0 \cos(2\theta) = \gamma(\Lambda)\cos(2\theta) \implies \gamma(\Lambda) = c_0\, c_{p_1 p_2}(\lambda)(\lambda_{p_1} + \lambda_{p_2}).$$
- Comparing diagonal entries: the diagonal of $\tilde{K}\rho + \rho\tilde{K}$ is $2 c_0 v$, where $v \in \mathbb{R}^d$ is supported on $\{p_1, p_2, p_3, p_4\}$ with entries
  $$v_{p_1} = \lambda_{p_1}\sin(2\theta),\quad v_{p_2} = -\lambda_{p_2}\sin(2\theta),\quad v_{p_3} = \lambda_{p_3}\sin(2\phi),\quad v_{p_4} = -\lambda_{p_4}\sin(2\phi).$$
  By (2), $\mathbf{1}^\top v = 0$, and visibly $(\lambda^{-1})^\top v = \sin(2\theta) - \sin(2\theta) + \sin(2\phi) - \sin(2\phi) = 0$. The diagonal of $I_n \otimes \Lambda$ is $\gamma(\Lambda)\operatorname{diag}(\lambda^{-1}) v$. Dividing by $2 c_0 > 0$ yields
  $$D(\lambda) v = \mu_{p_1 p_2}\, \operatorname{diag}(\lambda^{-1}) v + r \mathbf{1} \qquad \text{for some } r \in \mathbb{R}, \quad \text{where } \mu_{pq} := \frac{1}{2} c_{pq}(\lambda)(\lambda_p + \lambda_q). \tag{3}$$

**Step 5 (Pinning down $c_{pq}(\lambda)$ and $D(\lambda)$).** For any fixed 4-tuple $\{p_1, p_2, p_3, p_4\}$, the subspace
$$W(p_1, p_2, p_3, p_4) := \bigl\{ u \in \mathbb{R}^d : \operatorname{supp}(u) \subseteq \{p_1,p_2,p_3,p_4\},\; \mathbf{1}^\top u = 0,\; (\lambda^{-1})^\top u = 0 \bigr\}$$
has dimension $4 - 2 = 2$. The three pairings $(p_1 p_2 | p_3 p_4)$, $(p_1 p_3 | p_2 p_4)$, $(p_1 p_4 | p_2 p_3)$ produce three nonzero vectors $v^{(1)}, v^{(2)}, v^{(3)} \in W(p_1, p_2, p_3, p_4)$ with distinct ratios of coordinates (since $\lambda_{p_1}, \dots, \lambda_{p_4}$ are distinct, any two of $v^{(1)}, v^{(2)}, v^{(3)}$ are linearly independent). Hence there exist nonzero scalars $a_1, a_2, a_3 \in \mathbb{R}\setminus\{0\}$ with $a_1 v^{(1)} + a_2 v^{(2)} + a_3 v^{(3)} = 0$. Applying $D(\lambda)$ and using (3) gives
$$0 = \operatorname{diag}(\lambda^{-1})\bigl(a_1 \mu_{p_1 p_2} v^{(1)} + a_2 \mu_{p_1 p_3} v^{(2)} + a_3 \mu_{p_1 p_4} v^{(3)}\bigr) + (a_1 r_1 + a_2 r_2 + a_3 r_3)\mathbf{1}.$$
Taking the inner product with $\lambda = (\lambda_1, \dots, \lambda_d)^\top$ kills the first term (since $\lambda^\top \operatorname{diag}(\lambda^{-1}) v^{(k)} = \mathbf{1}^\top v^{(k)} = 0$) and leaves $(a_1 r_1 + a_2 r_2 + a_3 r_3)(\lambda^\top \mathbf{1}) = a_1 r_1 + a_2 r_2 + a_3 r_3 = 0$. Hence
$$a_1 \mu_{p_1 p_2} v^{(1)} + a_2 \mu_{p_1 p_3} v^{(2)} + a_3 \mu_{p_1 p_4} v^{(3)} = 0.$$
Subtracting $\mu_{p_1 p_4}(a_1 v^{(1)} + a_2 v^{(2)} + a_3 v^{(3)}) = 0$ gives $a_1(\mu_{p_1 p_2} - \mu_{p_1 p_4}) v^{(1)} + a_2(\mu_{p_1 p_3} - \mu_{p_1 p_4}) v^{(2)} = 0$. Linear independence of $v^{(1)}, v^{(2)}$ forces $\mu_{p_1 p_2} = \mu_{p_1 p_3} = \mu_{p_1 p_4}$. Since every two pairs in $\{1, \dots, d\}$ can be linked via 4-tuples, there exists a single scalar $\alpha(\lambda) > 0$ such that $\mu_{pq} = \alpha(\lambda)$ for all $p \neq q$, i.e.,
$$c_{pq}(\lambda) = \frac{2\alpha(\lambda)}{\lambda_p + \lambda_q} \qquad \forall p \neq q.$$

Finally, let $W_\lambda := \{u \in \mathbb{R}^d : \mathbf{1}^\top u = 0,\; (\lambda^{-1})^\top u = 0\}$. We claim the vectors $v$ from all 4-tuples span $W_\lambda$: if $w \in \mathbb{R}^d$ is orthogonal to every $W(p_1, p_2, p_3, p_4)$, then on $\{1, 2, 3\}$ the restriction of $w$ lies in the 2-dimensional space $\mathrm{span}\{\mathbf{1}, \lambda^{-1}\}|_{\{1,2,3\}}$, so there are unique $a, b \in \mathbb{R}$ with $w_i = a + b \lambda_i^{-1}$ for $i = 1, 2, 3$; then for every $k \ge 4$, orthogonality to $W(1, 2, 3, k)$ forces $w|_{\{1,2,3,k\}} \in \mathrm{span}\{\mathbf{1}, \lambda^{-1}\}|_{\{1,2,3,k\}}$, hence $w_k = a + b\lambda_k^{-1}$. Thus $W_\lambda^\perp = \mathrm{span}\{\mathbf{1}, \lambda^{-1}\}$, proving the span is all of $W_\lambda$.

By (3), the symmetric bilinear form $B(u, w) := u^\top D(\lambda) w - \alpha(\lambda) u^\top \operatorname{diag}(\lambda^{-1}) w$ on $\mathbf{1}^\perp$ satisfies $B(v, w) = 0$ for all $v \in W_\lambda$ and all $w \in \mathbf{1}^\perp$. Since $W_\lambda = \ker(u \mapsto (\lambda^{-1})^\top u) \cap \mathbf{1}^\perp$ has codimension $1$ in $\mathbf{1}^\perp$, there exists $\beta(\lambda) \in \mathbb{R}$ such that $B(u, w) = \beta(\lambda)((\lambda^{-1})^\top u)((\lambda^{-1})^\top w)$ for all $u, w \in \mathbf{1}^\perp$. Combining off-diagonal and diagonal parts gives
$$g_\rho(A, B) = \alpha(\lambda)\, g^{\mathrm{SLD}}_\rho(A, B) + \beta(\lambda)\,\operatorname{Tr}(\rho^{-1} A)\operatorname{Tr}(\rho^{-1} B) \qquad \forall A, B \in \mathrm{Herm}_0(d).$$
If $g$ is a Petz monotone metric (Petz 1996), its restriction to diagonal traceless matrices is $c \sum_{p=1}^d \lambda_p^{-1} A_{pp} B_{pp}$ for a constant $c > 0$ independent of $\lambda$, which forces $\beta(\lambda) \equiv 0$ and $\alpha(\lambda) \equiv c$. $\square$

---

### 4.3 Theorem 3: Complete Classification of Standard Quantum Divergence Families

**Theorem 3 (Uniqueness and Impossibility Across Standard Quantum Divergence Families).**
Let $m, n \ge 2$ and $d = mn$.
- **(3a) $\alpha$-$z$ Rényi divergences:** For $\alpha \in (0, \infty)\setminus\{1\}$ and $z > 0$, define
  $$D_{\alpha, z}(\rho \| \sigma) := \frac{1}{\alpha - 1} \log \operatorname{Tr}\Bigl(\bigl(\sigma^{\frac{1-\alpha}{2z}} \rho^{\frac{\alpha}{z}} \sigma^{\frac{1-\alpha}{2z}}\bigr)^z\Bigr),$$
  with the Umegaki limit $D_{1, z}(\rho \| \sigma) = D_{\mathrm{U}}(\rho \| \sigma) = \operatorname{Tr}(\rho\log\rho - \rho\log\sigma)$ as $\alpha \to 1$. Then $D_{\alpha, z}$ realizes the operator Sinkhorn projections $P_1, P_2$ **if and only if** $(\alpha, z) = (\frac{1}{2}, \frac{1}{2})$, i.e., $D_{\frac{1}{2}, \frac{1}{2}}(\rho \| \sigma) = \widetilde{D}_{1/2}(\rho \| \sigma) = -2\log F(\rho, \sigma)$.
- **(3b) Petz quantum $f$-divergences:** Let $f \in C^2(0, \infty)$ satisfy $f(1) = f'(1) = 0$ and $f''(1) > 0$, and let $S_f(\rho \| \sigma) := \sum_{i,j=1}^d \lambda_j(\sigma) f(\lambda_i(\rho)/\lambda_j(\sigma)) |\langle u_i | v_j \rangle|^2$. Then **no** such $S_f$ realizes $P_1, P_2$.
- **(3c) Maximal (Matsumoto) quantum $f$-divergences:** Let $f \in C^2(0, \infty)$ satisfy $f(1) = f'(1) = 0$ and $f''(1) > 0$, and let $\widehat{S}_f(\rho \| \sigma) := \operatorname{Tr}\bigl(\sigma^{1/2} f(\sigma^{-1/2}\rho\sigma^{-1/2})\sigma^{1/2}\bigr)$ (which includes Belavkin–Staszewski relative entropy for $f(t) = t\log t - t + 1$). Then **no** such $\widehat{S}_f$ realizes $P_1, P_2$.

#### Proof of (3a): $\alpha$-$z$ Rényi Divergences

Sufficiency for $(\alpha, z) = (\frac{1}{2}, \frac{1}{2})$ is Theorem 1. For necessity, since $D_{\alpha, z}$ is $C^\infty$ and $U(d)$-invariant, Theorem 2 applies: its off-diagonal metric coefficient $c_{\alpha, z}(x, y)$ (defined as $\left.\frac{d^2}{dt^2}\right|_{t=0} D_{\alpha, z}(\rho + t A \| \rho)$ for $\rho = \operatorname{diag}(x, y, \lambda_3, \dots, \lambda_d)$ and $A = (E_{12} + E_{21})/\sqrt{2}$) must satisfy
$$c_{\alpha, z}(\lambda_p, \lambda_q)(\lambda_p + \lambda_q) = 2\alpha(\lambda) \qquad \forall p \neq q.$$
Since $d = mn \ge 4 \ge 3$ and $c_{\alpha, z}(x, y)$ is homogeneous of degree $-1$, taking $\lambda_1 = \epsilon t, \lambda_2 = \epsilon, \lambda_3 = 2\epsilon$ (for small $\epsilon > 0$) gives
$$c_{\alpha, z}(t, 1)(t + 1) = c_{\alpha, z}(t, 2)(t + 2) = c_{\alpha, z}(2, 1) \cdot 3 =: C \qquad \forall t > 0,$$
where $C > 0$ is a true constant independent of $t$.

We compute $c_{\alpha, z}(x, y)$ in closed form for $\alpha \neq 1, z > 0$. Set $r := \alpha/z > 0$ and $s := (1-\alpha)/(2z)$, so $2s = 1/z - r$. Let $M(t) := \rho^s (\rho + t A)^r \rho^s$, so $M(0) = \rho^{1/z}$. Since $A$ is purely off-diagonal on the $(1, 2)$ block with $|A_{12}|^2 = \frac{1}{2}$, $M'(0)$ is purely off-diagonal with $M'(0)_{12} = (xy)^s \frac{x^r - y^r}{x - y} A_{12}$, so $\frac{d}{dt}\operatorname{Tr}(M(t)^z)\big|_{t=0} = 0$ and
$$c_{\alpha, z}(x, y) = \frac{1}{\alpha - 1}\left.\frac{d^2}{dt^2}\right|_{t=0} \operatorname{Tr}(M(t)^z).$$
By the Daleckii–Krein formula for $X \mapsto X^r$ and $X \mapsto X^z$:
1. The diagonal entries of $\frac{d^2}{dt^2}(\rho + t A)^r\big|_{t=0}$ are $\frac{2|A_{12}|^2}{(x-y)^2}[r x^{r-1}(x-y) - (x^r - y^r)]$ at $(1,1)$ and the $(x \leftrightarrow y)$ swap at $(2,2)$. Multiplying by $z M(0)^{z-1} \rho^{2s} = z \rho^{1 - r}$ and summing over $1, 2$ (with $2|A_{12}|^2 = 1$) gives
   $$T_1 = \frac{z}{(x-y)^2}\bigl[-(x - x^{1-r} y^r) - (y - y^{1-r} x^r)\bigr] = -\frac{z (x^{1-r} - y^{1-r})(x^r - y^r)}{(x-y)^2}.$$
2. The second-order term from $M'(0)$ is
   $$T_2 = z \cdot \frac{x^{1 - 1/z} - y^{1 - 1/z}}{x^{1/z} - y^{1/z}} \cdot (xy)^{1/z - r} \frac{(x^r - y^r)^2}{(x-y)^2}.$$
Combining $T_1 + T_2$ over the common denominator $(x-y)^2 (x^{1/z} - y^{1/z})$:
$$-(x^{1-r} - y^{1-r})(x^{1/z} - y^{1/z}) + (x^{1 - 1/z} - y^{1 - 1/z})(xy)^{1/z - r}(x^r - y^r)$$
$$= -\bigl(x^{1 - r + 1/z} - x^{1-r} y^{1/z} - y^{1-r} x^{1/z} + y^{1 - r + 1/z}\bigr) + \bigl(x y^{1/z - r} - x^{1-r} y^{1/z} - y^{1-r} x^{1/z} + y x^{1/z - r}\bigr)$$
$$= -(x - y)\bigl(x^{1/z - r} - y^{1/z - r}\bigr).$$
Canceling one factor of $(x - y)$ and dividing by $\alpha - 1$ gives the exact closed-form identity:
$$c_{\alpha, z}(x, y) = \frac{z}{1 - \alpha}\cdot \frac{\bigl(x^{\alpha/z} - y^{\alpha/z}\bigr)\bigl(x^{(1-\alpha)/z} - y^{(1-\alpha)/z}\bigr)}{(x - y)\bigl(x^{1/z} - y^{1/z}\bigr)}.$$
Set $y = 1$, $x = t > 0$, $p := \alpha/z > 0$, and $q := (1-\alpha)/z \neq 0$ (so $p + q = 1/z > 0$ and $\frac{z}{1-\alpha} = \frac{1}{q}$):
$$c_{\alpha, z}(t, 1) = \frac{1}{q}\cdot \frac{(t^p - 1)(t^q - 1)}{(t - 1)(t^{p+q} - 1)}.$$
We test $c_{\alpha, z}(t, 1) = \frac{C}{t + 1}$ as $t \to +\infty$ and $t \to 1$:
- *Case 1: $q < 0$ ($\alpha > 1$).* Write $w := -q > 0$, so $p > w > 0$. As $t \to +\infty$, $(t^p - 1)(t^{-w} - 1) \sim -t^p$ and $(t - 1)(t^{p-w} - 1) \sim t^{p - w + 1}$, so $c_{\alpha, z}(t, 1) \sim \frac{1}{w} t^{w - 1}$, which cannot match $C t^{-1}$ because $w - 1 > -1$.
- *Case 2: $\alpha \to 1$ (Umegaki).* $c_{1, z}(t, 1) = \frac{\log t}{t - 1} \sim t^{-1}\log t$, which cannot match $C t^{-1}$.
- *Case 3: $q > 0$ ($0 < \alpha < 1$).* As $t \to +\infty$, $c_{\alpha, z}(t, 1) \sim \frac{1}{q} t^{-1}$, so $C = \frac{1}{q}$. Taking $t \to 1$ via L'Hôpital's rule gives $c_{\alpha, z}(1, 1) = \frac{p}{p + q} = \frac{C}{2} = \frac{1}{2q}$, hence $\frac{2 p q}{p + q} = 1$. Now compare the next asymptotic term as $t \to +\infty$ of $q\, c_{\alpha, z}(t, 1) = \frac{1}{t + 1} = t^{-1} - t^{-2} + O(t^{-3})$:
  $$\frac{(1 - t^{-p})(1 - t^{-q})}{(t - 1)(1 - t^{-(p+q)})} = t^{-1}\Bigl(1 + t^{-1} - t^{-p} - t^{-q} + o(t^{-\min(1, p, q)})\Bigr).$$
  If $\min(p, q) < 1$, the subdominant term is $-c\, t^{-1 - \min(p, q)}$ ($c \in \{1, 2\}$) with exponent $> -2$, impossible; if $\min(p, q) > 1$, the $t^{-2}$ term is $+t^{-2}$ instead of $-t^{-2}$, impossible. Hence $\min(p, q) = 1$. Substituting into $\frac{2pq}{p+q} = 1$ yields $p = q = 1$, i.e., $\alpha = \frac{1}{2}$ and $z = \frac{1}{2}$. $\square$

#### Proof of (3b): All $C^2$ Petz Quantum $f$-Divergences

Suppose $S_f$ realizes $P_1$ on $\Pi_1$ (assuming WLOG $n \ge m \ge 2$ by subsystem symmetry).
1. **Metric rigidity pins down the symmetric part of $f$.** For $\rho = \operatorname{diag}(x, y, \dots)$ and $A = (E_{12} + E_{21})/\sqrt{2}$, the perturbed eigenvalues of $\rho + t A$ are $x + \frac{t^2}{2(x-y)} + O(t^4)$ and $y - \frac{t^2}{2(x-y)} + O(t^4)$, and the eigenvector overlaps are $|\langle u_1(t)|e_2\rangle|^2 = |\langle u_2(t)|e_1\rangle|^2 = \frac{t^2}{2(x-y)^2} + O(t^4)$. Since $f(1) = f'(1) = 0$, the diagonal $(1, 1)$ and $(2, 2)$ terms in $S_f(\rho + t A \| \rho)$ are $O(t^4)$, while the $(1, 2)$ and $(2, 1)$ terms yield
   $$c_f(x, y) = \left.\frac{d^2}{dt^2}\right|_{t=0} S_f(\rho + t A \| \rho) = \frac{y f(x/y) + x f(y/x)}{(x - y)^2}.$$
   By Theorem 2 and the 3-eigenvalue homogeneity argument from (3a), $c_f(r, 1) = \frac{C}{r + 1}$ for all $r > 0$. Taking $r \to 1$ gives $c_f(1, 1) = f''(1) = \frac{C}{2}$, so $C = 2 f''(1)$, yielding
   $$f(r) + r f(1/r) = 2 f''(1)\,\frac{(r - 1)^2}{r + 1} \qquad \forall r > 0. \tag{4}$$
   Write $f(r) = f''(1)\, f_{\mathrm{tri}}(r) + h(r)$, where $f_{\mathrm{tri}}(r) := \frac{(r - 1)^2}{r + 1}$ (note $f_{\mathrm{tri}}(r) + r f_{\mathrm{tri}}(1/r) = 2 f_{\mathrm{tri}}(r)$ and $f_{\mathrm{tri}}''(1) = 1$). Then $h \in C^2(0, \infty)$ satisfies $h(1) = h'(1) = h''(1) = 0$ and
   $$h(r) + r h(1/r) = 0 \qquad \forall r > 0. \tag{5}$$

2. **Exact $2 \times 2$ Bell-corner stationarity kills the antisymmetric part $h \equiv 0$.** Let $|\Phi^\pm\rangle = \frac{|00\rangle \pm |11\rangle}{\sqrt{2}}$ and $|\Psi^\pm\rangle = \frac{|01\rangle \pm |10\rangle}{\sqrt{2}}$ in $\mathbb{C}^n \otimes \mathbb{C}^m$. For any $r > 0$ ($r \neq 1$), choose $b > 0$ small enough that $a := r b$ satisfies $a + b < \frac{2}{m}$, and choose $c, \delta > 0$ with $\frac{a+b}{2} + c + (n-2)\delta = \frac{1}{m}$. Define
   $$\rho_0 := a|\Phi^+\rangle\langle\Phi^+| + b|\Phi^-\rangle\langle\Phi^-| + c\bigl(|\Psi^+\rangle\langle\Psi^+| + |\Psi^-\rangle\langle\Psi^-|\bigr) + \delta\sum_{i=2}^{n-1}\sum_{j=0}^{1} |i, j\rangle\langle i, j| + \frac{1}{mn}\sum_{i=0}^{n-1}\sum_{j=2}^{m-1} |i, j\rangle\langle i, j|.$$
   Then $\rho_0 \in \Pi_1$ (visibly $\rho_0 \succ 0$ and $\operatorname{Tr}_1\rho_0 = \frac{1}{m} I_m$), and $X := |\Phi^+\rangle\langle\Phi^+| - |\Phi^-\rangle\langle\Phi^-| \in T_{\rho_0}\Pi_1$ (since $\operatorname{Tr}_1 X = \frac{1}{2}(|0\rangle\langle 0| + |1\rangle\langle 1|) - \frac{1}{2}(|0\rangle\langle 0| + |1\rangle\langle 1|) = 0$).

   For $t \in (-1, 1)$, let $H(t) := \operatorname{diag}(1+t, 1-t, 1, \dots, 1) \in \mathrm{PD}(m)$, and define
   $$\sigma(t) := \frac{1}{1 + \kappa t^2}\,(I_n \otimes H(t))\,\rho_0\,(I_n \otimes H(t)), \qquad \kappa := \frac{2}{m},$$
   which satisfies $\operatorname{Tr}\sigma(t) = 1$ and $P_1(\sigma(t)) = \rho_0$. Since $I_n \otimes H(t)$ leaves $\mathrm{span}\{|\Phi^+\rangle, |\Phi^-\rangle\}$ invariant (and maps all other eigenstates of $\rho_0$ into the orthogonal complement), $\sigma(t)$ acts on $\mathrm{span}\{|\Phi^+\rangle, |\Phi^-\rangle\}$ as the $2 \times 2$ block $b\, M(t)$ where
   $$M(t) := \frac{1}{1 + \kappa t^2}\begin{pmatrix} r + t^2 & t(r + 1) \\ t(r + 1) & 1 + r t^2 \end{pmatrix}.$$
   Since $\rho_0 + s X$ changes only the two eigenvalues on $|\Phi^+\rangle, |\Phi^-\rangle$ (to $a+s, b-s$) with fixed eigenvectors, differentiating $S_f(\rho_0 + s X \| \sigma(t))$ at $s = 0$ gives the exact stationarity condition
   $$0 = \left.\frac{\partial}{\partial s}\right|_{s=0} S_f(\rho_0 + s X \| \sigma(t)) = \sum_{j=1}^2 \Bigl[ f'\!\left(\frac{r}{\nu_j(t)}\right) |V_{0j}(t)|^2 - f'\!\left(\frac{1}{\nu_j(t)}\right) |V_{1j}(t)|^2 \Bigr], \tag{6}$$
   where $M(t) = V(t)\operatorname{diag}(\nu_1(t), \nu_2(t)) V(t)^\top$. As $t \to 0$:
   $$\nu_1(t) = r + \Bigl(1 - \kappa r + \frac{(r+1)^2}{r - 1}\Bigr) t^2 + O(t^4), \qquad \nu_2(t) = 1 + \Bigl(r - \kappa - \frac{(r+1)^2}{r - 1}\Bigr) t^2 + O(t^4),$$
   $$|V_{02}(t)|^2 = |V_{11}(t)|^2 = \frac{(r+1)^2}{(r-1)^2} t^2 + O(t^4), \qquad |V_{01}(t)|^2 = |V_{12}(t)|^2 = 1 - \frac{(r+1)^2}{(r-1)^2} t^2 + O(t^4).$$
   Using $f'(1) = 0$, the $O(t^2)$ coefficient of (6) is
   $$f''(1)\Bigl[\Bigl(-\frac{1}{r} + \kappa - \frac{(r+1)^2}{r(r-1)}\Bigr) - \Bigl(-r + \kappa + \frac{(r+1)^2}{r-1}\Bigr)\Bigr] + \frac{(r+1)^2}{(r-1)^2}\bigl(f'(r) - f'(1/r)\bigr) = 0.$$
   Notice $\kappa$ cancels identically, and the bracket simplifies to $-\frac{4(r+1)}{r - 1}$ (check: $r - \frac{1}{r} - \frac{(r+1)^2}{r-1}\bigl(1 + \frac{1}{r}\bigr) = \frac{r^2 - 1}{r} - \frac{(r+1)^3}{r(r-1)} = \frac{(r+1)((r-1)^2 - (r+1)^2)}{r(r-1)} = \frac{-4r(r+1)}{r(r-1)} = -\frac{4(r+1)}{r-1}$). Multiplying by $\frac{(r-1)^2}{(r+1)^2}$ yields
   $$f'(r) - f'(1/r) = 4 f''(1)\,\frac{r - 1}{r + 1} \qquad \forall r > 0.$$
   Since $f_{\mathrm{tri}}'(r) = 1 - \frac{4}{(r+1)^2}$ satisfies $f_{\mathrm{tri}}'(r) - f_{\mathrm{tri}}'(1/r) = \frac{4(r^2 - 1)}{(r+1)^2} = 4\frac{r-1}{r+1}$, subtracting leaves $h'(r) = h'(1/r)$ for all $r > 0$. Differentiating (5) gives $h'(r) + h(1/r) - r^{-1} h'(1/r) = 0$. Substituting $h'(1/r) = h'(r)$ and $h(1/r) = -r^{-1} h(r)$ gives
   $$(1 - r^{-1}) h'(r) - r^{-1} h(r) = 0 \implies (r - 1) h'(r) = h(r) \qquad \forall r > 0.$$
   Hence $\frac{d}{dr}\bigl(\frac{h(r)}{r-1}\bigr) = 0$ on $(0, 1)$ and on $(1, \infty)$, so $h(r) = C_\pm (r - 1)$. Since $h \in C^1(0, \infty)$ with $h'(1) = 0$, we obtain $C_+ = C_- = 0$, i.e., $h(r) \equiv 0$, so $f(r) = f''(1)\, f_{\mathrm{tri}}(r)$.

3. **Exact rational contradiction for $f_{\mathrm{tri}}$ at $r = 2, t = \frac{1}{2}$ for all $m \ge 2$.** Substituting $f'_{\mathrm{tri}}(u) = 1 - \frac{4}{(u+1)^2}$ into (6) and using the spectral identity $\sum_{j=1}^2 \frac{|V_{kj}|^2}{(c/\nu_j + 1)^2} = \bigl((M(M + c I)^{-1})^2\bigr)_{kk}$ gives the exact matrix formula
   $$\left.\frac{\partial}{\partial s}\right|_{s=0} S_{f_{\mathrm{tri}}}(\rho_0 + s X \| \sigma(t)) = 4\Bigl[ \bigl((M(t)(M(t) + I)^{-1})^2\bigr)_{11} - \bigl((M(t)(M(t) + r I)^{-1})^2\bigr)_{00} \Bigr].$$
   Set $r = 2$ and $t = \frac{1}{2}$, and let $u := 4 + \kappa = 4 + \frac{2}{m} \in (4, 5]$. Then $M(\frac{1}{2}) = \frac{1}{u}\begin{pmatrix} 9 & 6 \\ 6 & 6 \end{pmatrix}$. Direct $2 \times 2$ matrix inversion gives
   $$B_1 := M(M + I)^{-1} = \frac{1}{u^2 + 15u + 18}\begin{pmatrix} 9u + 18 & 6u \\ 6u & 6u + 18 \end{pmatrix}, \qquad (B_1^2)_{11} = \frac{36(2u^2 + 6u + 9)}{(u^2 + 15u + 18)^2},$$
   $$B_2 := M(M + 2I)^{-1} = \frac{3}{2u^2 + 15u + 9}\begin{pmatrix} 3u + 3 & 2u \\ 2u & 2u + 3 \end{pmatrix}, \qquad (B_2^2)_{00} = \frac{9(13u^2 + 18u + 9)}{(2u^2 + 15u + 9)^2}.$$
   Therefore
   $$4\bigl((B_1^2)_{11} - (B_2^2)_{00}\bigr) = \frac{36\, N(u)}{(u^2 + 15u + 18)^2 (2u^2 + 15u + 9)^2},$$
   where expanding the numerator gives
   $$N(u) = 4(2u^2 + 6u + 9)(2u^2 + 15u + 9)^2 - (13u^2 + 18u + 9)(u^2 + 15u + 18)^2$$
   $$= u(u - 3)(19 u^4 + 225 u^3 + 405 u^2 - 189 u - 324).$$
   For every $m \ge 2$, $u = 4 + \frac{2}{m} > 4$, so $u > 0$, $u - 3 > 1$, and $405 u^2 - 189 u - 324 = u(405 u - 189) - 324 > 4(1431) - 324 = 5400 > 0$; equivalently, substituting $u = 4 + v$ ($v = \frac{2}{m} > 0$) yields $N(4 + v) = 19v^6 + 624v^5 + 7650v^4 + 45476v^3 + 137955v^2 + 198180v + 98656 > 0$. Thus the directional derivative (6) is strictly positive for every $m \ge 2$, contradicting stationarity. $\square$

#### Proof of (3c): All $C^2$ Maximal (Matsumoto) Quantum $f$-Divergences

For $\rho = \operatorname{diag}(x, y, \dots)$ and $A = (E_{12} + E_{21})/\sqrt{2}$, we have $\rho^{-1/2}(\rho + t A)\rho^{-1/2} = I + t \rho^{-1/2} A \rho^{-1/2}$. Expanding $f(I + t B) = \frac{1}{2} f''(1) t^2 B^2 + o(t^2)$ (since $f(1) = f'(1) = 0$) gives
$$\widehat{c}_f(x, y) = \left.\frac{d^2}{dt^2}\right|_{t=0} \widehat{S}_f(\rho + t A \| \rho) = f''(1)\operatorname{Tr}(A \rho^{-1} A) = \frac{f''(1)}{2}\Bigl(\frac{1}{x} + \frac{1}{y}\Bigr).$$
Then $\widehat{c}_f(t, 1)(t + 1) = \frac{f''(1)}{2}(t + 2 + t^{-1})$ is non-constant on $t > 0$, violating Theorem 2 (via the 3-eigenvalue homogeneity argument). $\square$

---

### 4.4 Theorem 4: Unconditional Impossibility of Single-Shot Limit Minimization & Generalized Pythagorean Theorem

**Theorem 4 (Order-Dependence and Impossibility of Single-Shot Limit Projection).**
For every $m, n \ge 2$, there exists an explicit rational block-diagonal state $\rho_0^{(n, m)} \in S(\mathbb{C}^{mn})$ such that the left-first and right-first doubly stochastic operator Sinkhorn limits exist in $\Pi_1 \cap \Pi_2$ and are strictly distinct:
$$\rho_*^{(1)}\bigl(\rho_0^{(n,m)}\bigr) := \lim_{k \to \infty} (P_2 \circ P_1)^k\bigl(\rho_0^{(n,m)}\bigr) \;\neq\; \lim_{k \to \infty} (P_1 \circ P_2)^k\bigl(\rho_0^{(n,m)}\bigr) =: \rho_*^{(2)}\bigl(\rho_0^{(n,m)}\bigr).$$

**Corollary 4.1.**
For every $m, n \ge 2$:
1. *(Single-shot limit projection — zero regularity assumptions)* There does **not** exist any function $D : S(\mathbb{C}^{mn}) \times S(\mathbb{C}^{mn}) \to \mathbb{R}_{\ge 0}$ satisfying $D(\rho\|\sigma) = 0 \iff \rho = \sigma$ such that for every $\rho_0 \in S(\mathbb{C}^{mn})$, both $\rho_*^{(1)}(\rho_0)$ and $\rho_*^{(2)}(\rho_0)$ are the unique minimizer of $\rho \mapsto D(\rho \| \rho_0)$ over $\Pi_1 \cap \Pi_2$.
2. *(Generalized Pythagorean theorem)* There does **not** exist any continuous divergence $D : S(\mathbb{C}^{mn}) \times S(\mathbb{C}^{mn}) \to \mathbb{R}_{\ge 0}$ satisfying $D(\rho\|\sigma) = 0 \iff \rho = \sigma$ together with
   $$D(\tau \| \sigma) = D(\tau \| P_1(\sigma)) + D(P_1(\sigma) \| \sigma) \quad (\forall \tau \in \Pi_1) \quad\text{and}\quad D(\tau \| \sigma) = D(\tau \| P_2(\sigma)) + D(P_2(\sigma) \| \sigma) \quad (\forall \tau \in \Pi_2)$$
   for all $\sigma \in S(\mathbb{C}^{mn})$.

*Proof of Theorem 4 and Corollary 4.1.*
Fix $m, n \ge 2$ and define the two $2 \times 2$ positive definite matrices
$$\tilde{B}_0 := \frac{1}{20}\begin{pmatrix} 8 & 3 \\ 3 & 2 \end{pmatrix}, \qquad \tilde{B}_1 := \frac{1}{20}\begin{pmatrix} 2 & 3 \\ 3 & 8 \end{pmatrix},$$
which satisfy $\operatorname{Tr}(\tilde{B}_0) = \operatorname{Tr}(\tilde{B}_1) = \frac{1}{2}$ and $\det(\tilde{B}_0) = \det(\tilde{B}_1) = \frac{7}{400} > 0$. Embed them into $m \times m$ positive definite unit-trace matrices
$$M_0 := \frac{2}{m}\tilde{B}_0 \oplus \frac{1}{m} I_{m-2}, \qquad M_1 := \frac{2}{m}\tilde{B}_1 \oplus \frac{1}{m} I_{m-2}, \qquad M_{\mathrm{avg}} := \frac{1}{2}(M_0 + M_1) = \frac{1}{m}(\tilde{B}_0 + \tilde{B}_1) \oplus \frac{1}{m} I_{m-2}.$$
Set weights $w_0 := \frac{9}{5n}$, $w_1 := \frac{1}{5n}$, and $w_i := \frac{1}{n}$ for $2 \le i \le n-1$ (note $\sum_{i=0}^{n-1} w_i = 1$), and define the block-diagonal state
$$\rho_0^{(n, m)} := w_0 |0\rangle\langle 0| \otimes M_0 + w_1 |1\rangle\langle 1| \otimes M_1 + \sum_{i=2}^{n-1} w_i |i\rangle\langle i| \otimes M_{\mathrm{avg}} \in S(\mathbb{C}^{mn}).$$

**1. Right-first iteration converges in ONE step to a diagonal-block fixed point.**
Because $\rho_0^{(n, m)}$ is block-diagonal in the first subsystem and $\operatorname{Tr}(M_0) = \operatorname{Tr}(M_1) = \operatorname{Tr}(M_{\mathrm{avg}}) = 1$, we have $\operatorname{Tr}_2(\rho_0^{(n, m)}) = \operatorname{diag}(w_0, w_1, w_2, \dots, w_{n-1})$, so
$$P_2(\rho_0^{(n, m)}) = \frac{1}{n}\Bigl(|0\rangle\langle 0| \otimes M_0 + |1\rangle\langle 1| \otimes M_1 + \sum_{i=2}^{n-1} |i\rangle\langle i| \otimes M_{\mathrm{avg}}\Bigr).$$
Its first partial trace is $\operatorname{Tr}_1(P_2(\rho_0^{(n,m)})) = \frac{1}{n}(M_0 + M_1 + (n-2)M_{\mathrm{avg}}) = M_{\mathrm{avg}} = \frac{1}{m}(\tilde{B}_0 + \tilde{B}_1) \oplus \frac{1}{m} I_{m-2}$. Notice that
$$\tilde{B}_0 + \tilde{B}_1 = \frac{1}{20}\begin{pmatrix} 10 & 6 \\ 6 & 10 \end{pmatrix} = \left(\frac{1}{2\sqrt{5}}\begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}\right)^2 \implies (\tilde{B}_0 + \tilde{B}_1)^{-1/2} = \frac{\sqrt{5}}{4}\begin{pmatrix} 3 & -1 \\ -1 & 3 \end{pmatrix}.$$
Thus $L = \frac{1}{\sqrt{m}} M_{\mathrm{avg}}^{-1/2} = (\tilde{B}_0 + \tilde{B}_1)^{-1/2} \oplus I_{m-2}$. Conjugating the $2 \times 2$ blocks yields
$$(\tilde{B}_0 + \tilde{B}_1)^{-1/2} \tilde{B}_0 (\tilde{B}_0 + \tilde{B}_1)^{-1/2} = \frac{5}{16}\cdot\frac{1}{20}\begin{pmatrix} 3 & -1 \\ -1 & 3 \end{pmatrix}\begin{pmatrix} 8 & 3 \\ 3 & 2 \end{pmatrix}\begin{pmatrix} 3 & -1 \\ -1 & 3 \end{pmatrix} = \frac{1}{64}\begin{pmatrix} 56 & 0 \\ 0 & 8 \end{pmatrix} = \begin{pmatrix} 7/8 & 0 \\ 0 & 1/8 \end{pmatrix},$$
and similarly $(\tilde{B}_0 + \tilde{B}_1)^{-1/2} \tilde{B}_1 (\tilde{B}_0 + \tilde{B}_1)^{-1/2} = \operatorname{diag}(1/8, 7/8)$, while $(\tilde{B}_0 + \tilde{B}_1)^{-1/2} (\frac{1}{2}(\tilde{B}_0 + \tilde{B}_1)) (\tilde{B}_0 + \tilde{B}_1)^{-1/2} = \frac{1}{2} I_2$. Therefore
$$P_1(P_2(\rho_0^{(n,m)})) = \frac{1}{mn}\Bigl[ |0\rangle\langle 0| \otimes \operatorname{diag}\Bigl(\frac{7}{4}, \frac{1}{4}, 1, \dots, 1\Bigr) + |1\rangle\langle 1| \otimes \operatorname{diag}\Bigl(\frac{1}{4}, \frac{7}{4}, 1, \dots, 1\Bigr) + \sum_{i=2}^{n-1} |i\rangle\langle i| \otimes I_m \Bigr].$$
Every block has trace $\frac{1}{n}$, so $\operatorname{Tr}_2(P_1(P_2(\rho_0^{(n,m)}))) = \frac{1}{n} I_n$ and $\operatorname{Tr}_1(P_1(P_2(\rho_0^{(n,m)}))) = \frac{1}{m} I_m$. Thus $P_1(P_2(\rho_0^{(n,m)})) \in \Pi_1 \cap \Pi_2$ is an exact fixed point, so $\rho_*^{(2)}(\rho_0^{(n,m)}) = P_1(P_2(\rho_0^{(n,m)}))$, and in particular its first two $2 \times 2$ blocks are **purely diagonal in the standard basis**.

**2. Left-first iteration freezes a strictly non-diagonal eigenbasis at step 1.**
For $\rho_0^{(n,m)}$ itself,
$$\operatorname{Tr}_1(\rho_0^{(n,m)}) = \frac{2}{mn} S_n \oplus \frac{1}{m} I_{m-2}, \qquad S_n := \Bigl(\frac{n}{2} + \frac{4}{5}\Bigr)\tilde{B}_0 + \Bigl(\frac{n}{2} - \frac{4}{5}\Bigr)\tilde{B}_1 = \frac{1}{100}\begin{pmatrix} 25n + 24 & 15n \\ 15n & 25n - 24 \end{pmatrix}.$$
Let $Q_n := 100 S_n = \begin{pmatrix} p & q \\ q & r \end{pmatrix}$ with $p = 25n + 24$, $r = 25n - 24$, $q = 15n$, and $s := \sqrt{\det Q_n} = 4\sqrt{25n^2 - 36} > 0$. By the exact $2 \times 2$ positive square root formula $Q_n^{1/2} = \frac{Q_n + s I_2}{\sqrt{p + r + 2s}}$, we have $Q_n^{-1/2} = \frac{1}{s\sqrt{p+r+2s}}\begin{pmatrix} r + s & -q \\ -q & p + s \end{pmatrix}$. After applying $P_1$ to $\rho_0^{(n,m)}$, the $i$-th diagonal block of $P_1(\rho_0^{(n,m)})$ has the form $C_i^{(1)} \oplus \gamma_i^{(1)} I_{m-2}$ where:
$$C_0^{(1)} = \frac{9}{5n}\cdot\frac{n}{m}\, S_n^{-1/2}\tilde{B}_0 S_n^{-1/2}, \qquad C_1^{(1)} = \frac{1}{5n}\cdot\frac{n}{m}\, S_n^{-1/2}\tilde{B}_1 S_n^{-1/2}, \qquad C_i^{(1)} = \frac{1}{2m}\, S_n^{-1/2}(\tilde{B}_0 + \tilde{B}_1) S_n^{-1/2}\;\;(i \ge 2).$$
Because $\alpha_n (S_n^{-1/2}\tilde{B}_0 S_n^{-1/2}) + \beta_n (S_n^{-1/2}\tilde{B}_1 S_n^{-1/2}) = I_2$ (with $\alpha_n = \frac{n}{2}+\frac{4}{5} > \beta_n = \frac{n}{2}-\frac{4}{5} > 0$), **all $n$ matrices $C_0^{(1)}, C_1^{(1)}, \dots, C_{n-1}^{(1)}$ commute with one another** and share a common orthonormal eigenbasis $\{|u_+\rangle, |u_-\rangle\}$ of $\mathbb{C}^2$.

Moreover, the $(0, 1)$ off-diagonal entry of $C_0^{(1)}$ is a positive multiple of the $(0, 1)$ entry of $\begin{pmatrix} r+s & -q \\ -q & p+s \end{pmatrix}\begin{pmatrix} 8 & 3 \\ 3 & 2 \end{pmatrix}\begin{pmatrix} r+s & -q \\ -q & p+s \end{pmatrix}$, which simplifies identically (using $pr - q^2 = s^2$ and $3s(p+r) - 10qs = s(150n - 150n) = 0$) to
$$E_{01} = 6 s^2 + 6 q^2 - q(2p + 8r) = (2400n^2 - 3456) + 1350n^2 - 15n(250n - 144) = 432(5n - 8) > 0 \qquad \forall n \ge 2.$$
Because $(C_0^{(1)})_{01} > 0$, neither eigenvector $|u_+\rangle$ nor $|u_-\rangle$ is parallel to the standard basis vectors $|0\rangle, |1\rangle$.

By induction on $k \ge 1$, every subsequent application of $P_2$ (positive scalar rescaling of each block $i$) and $P_1$ (conjugation by $(\sum_i C_i^{(k)})^{-1/2} \oplus (\sum_i \gamma_i^{(k)})^{-1/2} I_{m-2}$, which is diagonal in $\{|u_+\rangle, |u_-\rangle\} \oplus \{|2\rangle, \dots, |m-1\rangle\}$) preserves block-diagonality, the direct-sum structure $C_i^{(k)} \oplus \gamma_i^{(k)} I_{m-2}$, and simultaneous diagonalizability of all $C_i^{(k)}$ in the exact same eigenbasis $\{|u_+\rangle, |u_-\rangle\}$. Indeed, after step 1 the iteration reduces to classical Sinkhorn scaling of a strictly positive $n \times m$ matrix, which converges (Sinkhorn 1964) to a unique positive definite limit $\rho_*^{(1)} = \sum_{i=0}^{n-1} |i\rangle\langle i| \otimes (C_i^* \oplus \gamma_i^* I_{m-2}) \in \Pi_1 \cap \Pi_2$, with $C_0^*, C_1^* \succ 0$ both diagonal in $\{|u_+\rangle, |u_-\rangle\}$.

Finally, at every step $k$ we have $C_0^{(k)} = d_0^{(k)} L_k \tilde{B}_0 L_k^\dagger$ and $C_1^{(k)} = d_1^{(k)} L_k \tilde{B}_1 L_k^\dagger$ for positive scalars $d_0^{(k)}, d_1^{(k)} > 0$ and invertible $L_k \in \mathrm{GL}(2, \mathbb{R})$ (converging to invertible $L_*$ since $C_0^*, C_1^* \succ 0$). Therefore $(C_0^*)^{-1} C_1^*$ is similar to $\frac{d_1^*}{d_0^*} \tilde{B}_0^{-1} \tilde{B}_1$. Direct calculation gives
$$\tilde{B}_0^{-1}\tilde{B}_1 = \frac{1}{7}\begin{pmatrix} 2 & -3 \\ -3 & 8 \end{pmatrix}\begin{pmatrix} 2 & 3 \\ 3 & 8 \end{pmatrix} = \frac{1}{7}\begin{pmatrix} -5 & -18 \\ 18 & 55 \end{pmatrix},$$
whose trace is $\frac{50}{7}$ and determinant is $1$, so its eigenvalues are $7$ and $\frac{1}{7}$, with invariant eigenvalue ratio $7 / (1/7) = 49$. Thus $(C_0^*)^{-1} C_1^*$ has eigenvalue ratio $49 \neq 1$, so $C_0^*$ and $C_1^*$ cannot both be scalar multiples of $I_2$. Since a $2 \times 2$ Hermitian matrix diagonal in the non-standard basis $\{|u_+\rangle, |u_-\rangle\}$ is diagonal in the standard basis $\{|0\rangle, |1\rangle\}$ if and only if it is a scalar multiple of $I_2$, at least one of $C_0^*, C_1^*$ has a nonzero $(0, 1)$ off-diagonal entry. Since both $(0, 0)$ and $(1, 1)$ blocks of $\rho_*^{(2)}(\rho_0^{(n,m)})$ are strictly diagonal, $\rho_*^{(1)}(\rho_0^{(n,m)}) \neq \rho_*^{(2)}(\rho_0^{(n,m)})$.

**Proof of Corollary 4.1.** Part (1) is immediate from $\rho_*^{(1)}(\rho_0^{(n,m)}) \neq \rho_*^{(2)}(\rho_0^{(n,m)})$. For Part (2), suppose $D$ is continuous on $S(\mathbb{C}^{mn}) \times S(\mathbb{C}^{mn})$ and satisfies the generalized Pythagorean identities for $P_1$ and $P_2$. Set $\rho_0 := \rho_0^{(n,m)}$.
- Applying the identities to the 2-step right-first trajectory $\rho_0 \to P_2(\rho_0) \to P_1(P_2(\rho_0)) = \rho_*^{(2)} \in \Pi_1 \cap \Pi_2$, every $\tau \in \Pi_1 \cap \Pi_2$ satisfies
  $$D(\tau \| \rho_0) = D(\tau \| \rho_*^{(2)}) + D(\rho_*^{(2)} \| P_2(\rho_0)) + D(P_2(\rho_0) \| \rho_0).$$
  Since $D \ge 0$ and $D(\tau \| \rho_*^{(2)}) = 0 \iff \tau = \rho_*^{(2)}$, $\rho_*^{(2)}$ is the strict unique global minimizer of $\tau \mapsto D(\tau \| \rho_0)$ over $\Pi_1 \cap \Pi_2$, so $D(\rho_*^{(1)} \| \rho_0) > D(\rho_*^{(2)} \| \rho_0)$.
- Conversely, letting $\rho_{2k+1} := P_1(\rho_{2k})$ and $\rho_{2k+2} := P_2(\rho_{2k+1})$ be the left-first trajectory (which converges to $\rho_*^{(1)} \in \Pi_1 \cap \Pi_2$), induction on $T \ge 1$ gives
  $$D(\tau \| \rho_0) = D(\tau \| \rho_T) + \sum_{j=0}^{T-1} D(\rho_{j+1} \| \rho_j) \qquad \forall \tau \in \Pi_1 \cap \Pi_2.$$
  Subtracting the $\tau = \rho_*^{(1)}$ identity from the $\tau = \rho_*^{(2)}$ identity cancels the finite sum:
  $$D(\rho_*^{(2)} \| \rho_0) - D(\rho_*^{(1)} \| \rho_0) = D(\rho_*^{(2)} \| \rho_T) - D(\rho_*^{(1)} \| \rho_T).$$
  Passing to the limit $T \to \infty$ using continuity of $D$ gives $D(\rho_*^{(2)} \| \rho_0) - D(\rho_*^{(1)} \| \rho_0) = D(\rho_*^{(2)} \| \rho_*^{(1)}) - 0 > 0$, contradicting $D(\rho_*^{(1)} \| \rho_0) > D(\rho_*^{(2)} \| \rho_0)$. $\square$

---

## 5. Lean 4 Formalization Blueprint

Every component of our resolution is cleanly structured for Mathlib-based Lean 4 formalization:

| Result | Lean 4 / Mathlib Strategy | Mathlib Readiness |
|---|---|---|
| **Lemma 1.1** (Variational formula for fidelity) | Express via `Matrix.PosDef`, `Matrix.PosSemidef`, `CFC.sqrt`, polar decomposition (`Matrix.isUnit_iff_isUnit_det` + `IsHermitian.eigenvectorUnitary`), and nonnegativity of Frobenius norm `0 ≤ ((A - B)ᴴ * (A - B)).trace`. | **High** (`Analysis.Matrix.PosDef`, `Analysis.CStarAlgebra.ContinuousFunctionalCalculus` already in Mathlib). |
| **Theorem 1** (Operator Sinkhorn = alternating $d_B^2$ / $\widetilde{D}_{1/2}$ minimization) | Define `partialTrace₁`, `partialTrace₂` on `Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ`, prove trace-adjointness `((1 ⊗ₖ A) * ρ).trace = (A * partialTrace₁ ρ).trace`, prove Riccati uniqueness for `A # B`, and apply Lemma 1.1 with `Y = 1 ⊗ₖ L⁻¹`. | **High** (follows directly from Lemma 1.1 + finite Kronecker trace algebra). |
| **Theorem 2** (Metric rigidity for $U(mn)$-invariant metrics) | Finite-dimensional linear algebra on `Fin n × Fin m`: define the explicit shift basis `b_{r,s}` and rotated basis `u_p`, verify orthonormality and `partialTrace₁`, deduce `μ_{pq} = α(λ)` via the 3-vector dependency in the 2D space `W(p₁,p₂,p₃,p₄)`, and characterize codimension-1 symmetric bilinear forms. | **High** (pure finite-dimensional linear algebra in Mathlib). |
| **Theorem 3(b) Step 3** (Exact rational obstruction for $S_{f_{\mathrm{tri}}}$) | Pure polynomial/rational identity: verify `4 * ((B₁^2) 1 1 - (B₂^2) 0 0) = 36 * N u / ((u^2+15*u+18)^2 * (2*u^2+15*u+9)^2)` and `N (4 + v) = 19*v^6 + ... + 98656 > 0` by `field_simp; ring` and `positivity`! | **Immediate** (100% algebraic, zero analytic dependencies). |
| **Theorem 4** (Explicit block-diagonal order-dependence for all $m, n \ge 2$) | Verify exact $2 \times 2$ identities `(3,1;1,3)^2 = (10,6;6,10)`, `B₀^(1) = diag(7/16, 1/16)`, `E₀₁ = 432 * (5*n - 8) > 0`, and eigenvalues `7, 1/7` of `B̃₀⁻¹ * B̃₁` by `ring`/`norm_num`/`nlinarith`, plus induction on $k$ for eigenbasis invariance. | **Immediate** for all algebraic invariants; classical Sinkhorn convergence for the positive $n \times m$ diagonal matrix is standard. |

---
