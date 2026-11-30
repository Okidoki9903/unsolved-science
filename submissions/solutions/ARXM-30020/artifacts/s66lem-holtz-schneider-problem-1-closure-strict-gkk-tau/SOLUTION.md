# [ARXM-30020] Solution: Unconditional Negative Resolution of Holtz-Schneider Problem 1 (Closure of Strict GKK tau-Matrices)

**Title:** Unconditional Negative Resolution of Holtz–Schneider Problem 1 on Strict GKK $\tau$-Approximation of Holtz Matrices, with Sharp Threshold, Closure Separation, and Non-Approximability Without $\tau$

**Target ID:** `ARXM-30020` (`unsolvedscience.org`, Formal Sciences)  
**Primary Source:** Olga Holtz and Hans Schneider, *"Open problems on GKK $\tau$-matrices"*, `arXiv:math/0109030v1` (20 August 2001), published in *Linear Algebra and its Applications* **345** (2002), 263–267.  
**Reference Construction [OH]:** Olga Holtz, *"Not all GKK $\tau$-matrices are stable"*, *Linear Algebra and its Applications* **291** (1999), 235–244 (`arXiv:math/0512586`).

---

## 1. Verbatim Primary-Source Statement & Definitions

### 1.1 Definitions (Holtz & Schneider, `arXiv:math/0109030v1`, §2)

Using 0-based indexing $\{0, 1, \dots, n-1\}$ throughout our proofs (corresponding to $\{1, 2, \dots, n\}$ in [HS, §2] and [OH, §1–2]):
- For $A \in \mathbb{C}^{n \times n}$ and ordered subsets $\alpha, \beta \subseteq \{0, \dots, n-1\}$, $A(\alpha, \beta)$ denotes the submatrix with rows $\alpha$ and columns $\beta$, $A[\alpha, \beta] := \det A(\alpha, \beta)$ when $|\alpha| = |\beta|$, $A(\alpha) := A(\alpha, \alpha)$, $A[\alpha] := A[\alpha, \alpha]$, and $A[\emptyset] := 1$.
- The **dispersal** of $A[\alpha, \beta]$ is $|\alpha| - |\alpha \cap \beta|$. Minors of dispersal $1$ are called **almost principal**.
- $A \in \mathbb{C}^{n \times n}$ is a **$P$-matrix** if $A[\alpha] > 0$ (in $\mathbb{R}_{>0}$) for all $\alpha \subseteq \{0, \dots, n-1\}$.
- $A$ is a **GKK matrix** ($\mathrm{GKK}_n$) if $A$ is a $P$-matrix and $A[\alpha, \beta] A[\beta, \alpha] \ge 0$ (in $\mathbb{R}_{\ge 0}$) for all dispersal-1 pairs $(\alpha, \beta)$. By the Gantmacher–Krein–Carlson theorem, a $P$-matrix $A$ is GKK iff it satisfies the generalized Hadamard–Fischer inequality $A[\alpha] A[\beta] \ge A[\alpha \cup \beta] A[\alpha \cap \beta]$ for all $\alpha, \beta$.
- $A$ is a **strict GKK matrix** ($\mathrm{SGKK}_n$) if $A$ is a $P$-matrix and
  $$A[\alpha, \beta] A[\beta, \alpha] > 0 \quad (\in \mathbb{R}_{>0})$$
  for all dispersal-1 pairs $(\alpha, \beta)$. Equivalently, by Jacobi's identity applied to the $2 \times 2$ adjugate minor of $A(\gamma \cup \{i, j\})$, for every $\gamma \subseteq \{0, \dots, n-1\}$ and distinct $i, j \notin \gamma$,
  $$A[\gamma \cup \{i\}, \gamma \cup \{j\}] \, A[\gamma \cup \{j\}, \gamma \cup \{i\}] = A[\gamma \cup \{i\}] A[\gamma \cup \{j\}] - A[\gamma \cup \{i, j\}] A[\gamma] > 0.$$
- Let $\sigma(A)$ denote the spectrum of $A$ and $l(A) := \min(\sigma(A) \cap \mathbb{R})$ (with $\min \emptyset := \infty$). $A$ is an **$\omega$-matrix** if $l(A(\alpha)) \le l(A(\beta)) < \infty$ whenever $\emptyset \neq \beta \subseteq \alpha \subseteq \{0, \dots, n-1\}$. $A$ is a **$\tau$-matrix** if, in addition, $l(A) \ge 0$.
- Denote by $\mathrm{GKK}\tau_n$ the set of GKK $\tau$-matrices in $\mathbb{C}^{n \times n}$ and by $\mathrm{SGKK}\tau_n$ the set of strict GKK $\tau$-matrices in $\mathbb{C}^{n \times n}$. Closures $\overline{\mathrm{SGKK}_n}$ and $\overline{\mathrm{SGKK}\tau_n}$ are taken in the standard topology on $\mathbb{C}^{n \times n}$.

### 1.2 Verbatim Statement of Problem 1 (Holtz & Schneider, `arXiv:math/0109030v1`, §3, lines 122–130)

> **1. Strict GKK matrices: closure of the set.**
> What GKK matrices can be approximated arbitrarily well by strict GKK matrices? In particular, can the matrices constructed in [OH] be approximated by $\tau$-matrices that are strict GKK? The matrices in [OH] themselves are not strict GKK. The negative answer to this question would give rise to Problem 1a.
>
> **1a. Strict GKK matrices: stability.** Are strict GKK matrices stable? Are strict GKK $\tau$-matrices stable?

### 1.3 Holtz's Matrices $A_{n, k, t}$ ([OH], §2)

For integers $n, k \ge 1$ and $t \in (0, 1)$, let $A_{n, k, t} \in \mathbb{R}^{n \times n}$ be the Toeplitz lower-Hessenberg matrix (0-based indices $0 \le r, c \le n-1$) defined by:
$$(A_{n, k, t})_{r, c} = \begin{cases}
1 & \text{if } c = r \text{ or } c = r - 1,\\
a_j^{k,t} & \text{if } c = r + k + j \text{ with } 1 \le j \le n - k - 1,\\
0 & \text{otherwise},
\end{cases}$$
where the scalars $a_j = a_j^{k,t}$ are uniquely determined by the consecutive principal minor condition
$$A_{n, k, t}[\{0, \dots, k+j\}] = \det A_{k+j+1, k, t} = t^j \qquad (1 \le j \le n - k - 1),$$
equivalently via the first-row expansion recurrence ([OH, eq. (3)]):
$$t^j = t^{j-1} + \sum_{l=1}^{j} (-1)^{k+l} a_l \det A_{j-l, k, t}, \qquad \det A_{m, k, t} = t^{(m - k - 1)_+}. \tag{1}$$
Holtz [OH] proved that $A_{n, k, t} \in \mathrm{GKK}_n$ for all $n, k \ge 1$ and $t \in (0, 1)$, that $A_{n, k, t} \in \mathrm{GKK}\tau_n$ for all $n \le 2k+2$ and sufficiently small $t > 0$, and that $A_{2k+2, k, t}$ is unstable for all $k > 20$ (later sharpened to $k \ge 13$) and sufficiently small $t > 0$.

---

## 3. Summary of Main Results

We settle the central named question of Holtz & Schneider Problem 1 **unconditionally in the negative** for every Holtz matrix $A_{n, k, t}$ with $k \ge 2$ and $n \ge 2k+2$, prove sharpness at $k = 1$, establish a strict topological separation between $\overline{\mathrm{SGKK}\tau_n}$ and $\overline{\mathrm{SGKK}_n} \cap \mathrm{GKK}\tau_n$ at $n = 6$, and prove that $\overline{\mathrm{SGKK}_n} \subsetneq \mathrm{GKK}_n$ holds unconditionally even **without** the $\tau$-matrix condition for all $n \ge 8$:

1. **Theorem 1 (Unconditional Negative Answer for All Holtz Matrices $k \ge 2, n \ge 2k+2$):** For every integer $k \ge 2$, every $n \ge 2k+2$, and every $t \in (0, 1)$, $A_{n, k, t} \notin \overline{\mathrm{SGKK}\tau_n}$ in $\mathbb{C}^{n \times n}$ (hence nor in $\mathbb{R}^{n \times n}$). Explicitly, every $B \in \mathrm{SGKK}\tau_n$ satisfies
   $$\|B - A_{n, k, t}\|_\infty \ge \varepsilon_0(k, t) := \min\!\left(\frac{(1-t)^2 t^k}{64 (k+2)^{3/2} 3^{k+1}},\; \frac{(1-t)^4}{10^6}\right) > 0.$$
   In particular, **none** of Holtz's unstable GKK $\tau$-matrices $A_{2k+2, k, t}$ ($k > 20$, and indeed all $k \ge 13$) can be approximated by strict GKK $\tau$-matrices. Thus Holtz & Schneider's **Problem 1a** is genuinely triggered.
2. **Theorem 2 (Sharpness at $k = 1$):** For $k = 1$ and **every** $t \in (0, 1)$, $A_{4, 1, t} \in \overline{\mathrm{SGKK}\tau_4}$ via an explicit 1-parameter real Toeplitz polynomial family $B_4(t, \varepsilon)$. Thus the threshold $k \ge 2$ in Theorem 1 is sharp.
3. **Theorem 3 (Strict Closure Separation at $k = 2$, $n = 6$):** For $k = 2$ and every $t \in (0, 1/2)$, $A_{6, 2, t} \in \overline{\mathrm{SGKK}_6}$ via an explicit 1-parameter real polynomial family $B_6(t, \delta)$. Combined with Theorem 1 (and Holtz's result that $A_{6, 2, t} \in \mathrm{GKK}\tau_6$ for small $t > 0$), this proves the strict topological separation
   $$\overline{\mathrm{SGKK}\tau_6} \subsetneq \overline{\mathrm{SGKK}_6} \cap \mathrm{GKK}\tau_6.$$
4. **Theorem 4 (Non-Approximability Even Without $\tau$ for All $n \ge 8$):** For every $n \ge 8$ and every $t \in \bigl(0, \frac{\sqrt{5}-1}{2}\bigr)$, Holtz's GKK matrix $A_{n, 1, t}$ lies outside $\overline{\mathrm{SGKK}_n}$ in $\mathbb{C}^{n \times n}$ even when the $\tau$-matrix condition is dropped entirely: every $B \in \mathrm{SGKK}_n$ satisfies
   $$\|B - A_{n, 1, t}\|_\infty \ge \varepsilon_0(t) := \frac{1-t}{100}\min\!\bigl(t^2,\; t(1-t),\; (1-t)^2,\; 1 - t - t^2\bigr) > 0.$$
   Hence $\overline{\mathrm{SGKK}_n} \subsetneq \mathrm{GKK}_n$ for every $n \ge 8$ (whereas $A_{4, 1, t} \in \overline{\mathrm{SGKK}\tau_4} \subseteq \overline{\mathrm{SGKK}_4}$ for all $t \in (0, 1)$ and $A_{5, 1, t} \in \overline{\mathrm{SGKK}_5}$ for all $t \in (0, \frac{\sqrt{5}-1}{2})$).

---

## 4. Foundational Lemmas

Throughout, for $t \in (0, 1)$ and $k \ge 1$, set $a := 1 - t \in (0, 1)$ and $s := (-1)^k \in \{+1, -1\}$.

### Lemma 0 (Complex Phase Lemma)
*Let $u, v \in \mathbb{C}$ satisfy $u v \in \mathbb{R}_{>0}$, and write $u = c + \delta$ with $c \in \mathbb{R} \setminus \{0\}$ and $|\delta| \le \eta \le \frac{1}{2}|c|$. Then:*
1. $\operatorname{sgn}(c) \operatorname{Re}(v) > 0$,
2. $|\operatorname{Im}(v)| \le \frac{\eta}{|c| - \eta} |\operatorname{Re}(v)| \le \frac{2\eta}{|c|} |\operatorname{Re}(v)|$,
3. $|v| \le \left(1 + \frac{2\eta}{|c|}\right) |\operatorname{Re}(v)|$.

**Proof.** Since $|u| \ge |c| - \eta \ge \frac{1}{2}|c| > 0$ and $u v > 0$, set $\rho := \frac{u v}{|u|^2} > 0$. Then $v = \rho \bar{u} = \rho(c + \operatorname{Re}\delta - i \operatorname{Im}\delta)$. Consequently,
$$\operatorname{sgn}(c) \operatorname{Re}(v) = \rho\bigl(|c| + \operatorname{sgn}(c)\operatorname{Re}\delta\bigr) \ge \rho(|c| - \eta) > 0,$$
and $|\operatorname{Im}(v)| = \rho|\operatorname{Im}\delta| \le \rho\eta \le \frac{\eta}{|c|-\eta}|\operatorname{Re}(v)| \le \frac{2\eta}{|c|}|\operatorname{Re}(v)|$. Finally, $|v| \le |\operatorname{Re}(v)| + |\operatorname{Im}(v)| \le \bigl(1 + \frac{2\eta}{|c|}\bigr)|\operatorname{Re}(v)|$. $\square$

### Lemma 1 (Closed Form of $a_j^{k,t}$ for $1 \le j \le k+2$)
*For every $k \ge 1$, $n \ge k+2$, and $t \in (0, 1)$, the entries $a_j = a_j^{k,t}$ of $A_{n, k, t}$ satisfy*
$$a_1 = s a, \qquad a_2 = s a^2, \qquad a_j = (-1)^j s t^{j-2} a^2 \qquad \bigl(3 \le j \le \min(k+2, n-k-1)\bigr).$$

**Proof.** For $1 \le j \le k+2$ and $1 \le l \le j$, we have $j - l \le k + 1$, so $\det A_{j-l, k, t} = t^{(j-l-k-1)_+} = 1$. Recurrence (1) therefore simplifies to
$$t^j - t^{j-1} = \sum_{l=1}^{j} (-1)^{k+l} a_l \qquad (1 \le j \le k+2).$$
For $j = 1$, $t - 1 = (-1)^{k+1} a_1 \implies a_1 = (-1)^k(1 - t) = s a$. For $j = 2$, subtracting the $j=1$ equation yields
$$(-1)^{k+2} a_2 = (t^2 - t) - (t - 1) = (1 - t)^2 = a^2 \implies a_2 = s a^2.$$
For $3 \le j \le k+2$, subtracting the $(j-1)$ equation from the $j$ equation yields
$$(-1)^{k+j} a_j = (t^j - t^{j-1}) - (t^{j-1} - t^{j-2}) = t^{j-2}(1 - t)^2 = t^{j-2} a^2 \implies a_j = (-1)^j s t^{j-2} a^2. \qquad \square$$

### Lemma 2 (Exact Almost-Principal Minor and Column-0 Cofactors)
*Let $k \ge 1$, $n = 2k+2$, $A = A_{2k+2, k, t}$, $\gamma := \{k+1, k+2, \dots, 2k+1\}$, $\alpha := \{0\} \cup \gamma$, and $\beta := \{k\} \cup \gamma$ (each of size $k+2$). Then:*
1. **(Identity 2A)** $A[\alpha, \beta] = -s a t^k$.
2. **(Identity 2B)** *In $A(\beta, \alpha)$, Column $0$ (index $0$) is identically zero, and its cofactors $C_r(A) := (-1)^r \det A(\beta \setminus \{\beta_r\}, \gamma)$ for rows $\beta_0 = k$ and $\beta_j = k+j$ ($1 \le j \le k+1$) are given exactly by*
   $$C_0(A) = 1, \qquad C_j(A) = (-1)^j a \qquad (1 \le j \le k+1).$$

**Proof.**
1. The $(k+2) \times (k+2)$ matrix $A(\alpha, \beta)$ has Row $0$ equal to $(0, a_1, a_2, \dots, a_{k+1})$ (since $A_{0, k} = 0$ and $A_{0, k+j} = a_j$), and for $1 \le r \le k+1$, Row $r$ (index $k+r$) has $1$ in columns $r-1$ and $r$ (indices $k+r-1, k+r$) and $0$ elsewhere (since $(k+r) + k + 1 > 2k+1$). Expanding along Row $0$, deleting Row $0$ and Column $j$ ($1 \le j \le k+1$) yields a block-diagonal matrix whose top-left $j \times j$ block is upper-triangular with diagonal $1$'s and whose bottom-right $(k+1-j) \times (k+1-j)$ block is lower-triangular with diagonal $1$'s, hence minor $+1$. Using Lemma 1:
   $$A[\alpha, \beta] = \sum_{j=1}^{k+1} (-1)^j a_j = -s a + s a^2 + \sum_{j=3}^{k+1} s t^{j-2} a^2 = -s a + s a^2 \sum_{m=0}^{k-1} t^m = -s a + s a^2 \frac{1 - t^k}{1 - t} = -s a t^k.$$
2. Consider the $(k+2) \times (k+1)$ matrix $M := A(\beta, \gamma)$. Since $A_{r, 0} = 0$ for all $r \ge 2$ (and $\beta_r \ge k \ge 1$; note for $k=1$, $A_{1,0} = 1$, while for $k \ge 2$, $\beta_0 = k \ge 2$ so Column $0$ of $A(\beta, \alpha)$ is zero; in all cases $C_r(A)$ depends only on $M = A(\beta, \gamma)$):
   - Row $0$ of $M$ (index $k$) is $(0, \dots, 0, s a)$, since $A_{k, k+j} = 0$ for $1 \le j \le k$ and $A_{k, 2k+1} = a_1 = s a$.
   - Rows $1, \dots, k+1$ of $M$ form $A(\gamma, \gamma)$, which is lower bidiagonal with $1$'s on the diagonal and $1$'s on the subdiagonal.

   Deleting Row $0$ leaves $A(\gamma, \gamma)$, which is unit lower triangular, so $C_0(A) = 1$. For $1 \le j \le k+1$, deleting Row $j$ leaves a $(k+1)\times(k+1)$ matrix whose Row $0$ has a single nonzero entry $s a$ in Column $k$ (0-indexed). Expanding along Row $0$ gives $(-1)^k (s a) \det N_j$, where $N_j$ is obtained from the $(k+1)\times(k+1)$ lower-bidiagonal matrix $A(\gamma, \gamma)$ by deleting Row $j-1$ and Column $k$. Then $N_j$ is block lower triangular with top-left $(j-1)\times(j-1)$ unit lower-triangular block and bottom-right $(k+1-j)\times(k+1-j)$ unit upper-triangular block, so $\det N_j = 1$. Thus
   $$C_j(A) = (-1)^j \cdot (-1)^k s a \cdot 1 = (-1)^j (-1)^{2k} a = (-1)^j a. \qquad \square$$

### Lemma 3 (Column-Multilinear Hadamard Perturbation Bound)
*Let $M, E \in \mathbb{C}^{m \times m}$ ($m \ge 1$) satisfy $\|c_r(M)\|_2 \le \sqrt{3}$ for every column $c_r(M)$ of $M$, and $\|E\|_\infty \le \varepsilon \le \frac{1}{\sqrt{m}}$. Then*
$$|\det(M + E) - \det M| \le m^{3/2} 3^{m-1} \varepsilon.$$

**Proof.** Write $M = [u_1, \dots, u_m]$ and $E = [e_1, \dots, e_m]$. Each column satisfies $\|e_r\|_2 \le \sqrt{m} \varepsilon$ and $\|u_r + e_r\|_2 \le \sqrt{3} + \sqrt{m}\varepsilon \le \sqrt{3} + 1 < 3$. By multilinearity of the determinant in its columns,
$$\det(M + E) - \det M = \sum_{r=1}^{m} \det[u_1 + e_1, \dots, u_{r-1} + e_{r-1}, e_r, u_{r+1}, \dots, u_m].$$
Applying Hadamard's inequality to each of the $m$ summands bounds its modulus by $(\sqrt{m}\varepsilon) \cdot 3^{m-1}$. Summing over $r = 1, \dots, m$ gives $m^{3/2} 3^{m-1} \varepsilon$. $\square$

---

## 5. Proof of Theorem 1 (Main Result: $A_{n, k, t} \notin \overline{\mathrm{SGKK}\tau_n}$ for $k \ge 2, n \ge 2k+2$)

**Theorem 1.** *Let $k \ge 2$, $n \ge 2k+2$, and $t \in (0, 1)$. Set $a := 1 - t$ and $K_k := (k+2)^{3/2} 3^{k+1}$. Then every strict GKK $\tau$-matrix $B \in \mathrm{SGKK}\tau_n \subseteq \mathbb{C}^{n \times n}$ satisfies*
$$\|B - A_{n, k, t}\|_\infty \ge \varepsilon_0(k, t) := \min\!\left(\frac{a^2 t^k}{64 K_k},\; \frac{a^4}{10^6}\right) > 0.$$
*In particular, $A_{n, k, t} \notin \overline{\mathrm{SGKK}\tau_n}$ in $\mathbb{C}^{n \times n}$ (and hence in $\mathbb{R}^{n \times n}$).*

**Proof.** Every principal submatrix of a strict GKK $\tau$-matrix is again a strict GKK $\tau$-matrix (principal minors, dispersal-1 minors, and eigenvalue monotonicity all pass to principal submatrices, and $l(B(\{0, \dots, 2k+1\})) \ge l(B) \ge 0$). Since the leading $(2k+2)\times(2k+2)$ principal submatrix of $A_{n, k, t}$ is $A_{2k+2, k, t}$, it suffices to prove the theorem for $n = 2k+2$.

Set $A := A_{2k+2, k, t}$ and $s := (-1)^k$. Suppose for contradiction that $B \in \mathrm{SGKK}\tau_{2k+2}$ satisfies $\|B - A\|_\infty < \varepsilon < \varepsilon_0(k, t)$. Note that $K_k \ge 4^{3/2} 3^3 = 216$, so
$$K_k \varepsilon < \frac{a^2 t^k}{64} < \frac{a^2}{64}, \qquad \varepsilon < \frac{a^4}{10^6} < \frac{1}{\sqrt{k+2}}.$$

**Preliminary observation on reality of characteristic polynomials.** Since $B$ is a $P$-matrix, every principal minor $B[\omega]$ is strictly positive real. Hence for every $\omega \subseteq \{0, \dots, 2k+1\}$, the characteristic polynomial $p_\omega(\lambda) := \det(B(\omega) - \lambda I)$ has **real** coefficients, so $p_\omega(\lambda) = \operatorname{Re} p_\omega(\lambda) \in \mathbb{R}$ for all $\lambda \in \mathbb{R}$. Furthermore, $p_\omega(\lambda) = (-\lambda)^{|\omega|} + O(|\lambda|^{|\omega|-1}) \to +\infty$ as $\lambda \to -\infty$, so $p_\omega(\lambda) \ge 0$ for all $\lambda \le l(B(\omega))$. Also every diagonal entry $B_{ii} = B[\{i\}]$ is real and satisfies $B_{ii} \in (1 - \varepsilon, 1 + \varepsilon)$.

**Step 0 (Phase control on $1 \times 1$ minors).**
By Lemma 1, for $1 \le j \le k+1$ we have $|a_j| \ge a^2 t^{k-1} > 64 K_k \varepsilon > 2\varepsilon$. Applying Lemma 0 to the dispersal-1 product $B_{0, k+j} B_{k+j, 0} > 0$ (where $B_{0, k+j} = a_j + \delta_{0, k+j}$, $|\delta_{0, k+j}| < \varepsilon$) yields
$$B_{k+j, 0} = \operatorname{sgn}(a_j) x_{k+j, 0} + i y_{k+j, 0}, \qquad 0 < x_{k+j, 0} < \varepsilon, \qquad |y_{k+j, 0}| \le \frac{2\varepsilon}{|a_j|} x_{k+j, 0} \le \frac{1}{32 K_k} x_{k+j, 0},$$
and $|B_{k+j, 0}| < 2 x_{k+j, 0}$. Recall $\operatorname{sgn}(a_1) = s$, $\operatorname{sgn}(a_2) = s$, and $\operatorname{sgn}(a_j) = (-1)^j s$ for $3 \le j \le k+1$.
Similarly, since $A_{k+2, k+1} = 1$, Lemma 0 applied to $B_{k+2, k+1} B_{k+1, k+2} > 0$ yields
$$B_{k+1, k+2} = x_{k+1, k+2} + i y_{k+1, k+2}, \qquad 0 < x_{k+1, k+2} < \varepsilon, \qquad |y_{k+1, k+2}| \le 2\varepsilon x_{k+1, k+2}.$$

---

**Step 1 ($3 \times 3$ $\tau$-monotonicity implies $x_{k+1, 0} < \frac{1}{2} x_{k+2, 0}$).**
Let $S_2 := \{k+1, k+2\}$ and $S_3 := \{0, k+1, k+2\}$, and set $\nu := \min(B_{00}, l(B(S_2)))$. By $\tau$-monotonicity on $S_2$, $l(B(S_2)) \le B_{k+1, k+1}$ and $l(B(S_2)) \le B_{k+2, k+2}$. Hence for every real $\lambda \le \nu$, the quantities $y_r := B_{rr} - \lambda$ ($r \in S_3$) satisfy $y_r \ge 0$ and $|y_r - y_{r'}| < 2\varepsilon$, while $p_{S_2}(\lambda) = y_{k+1} y_{k+2} - B_{k+1, k+2} B_{k+2, k+1} \ge 0$ and $p_{S_2}(\lambda) > y_{k+1} y_{k+2} - 2\varepsilon$ (since $|B_{k+1, k+2} B_{k+2, k+1}| < \varepsilon(1+\varepsilon) < 2\varepsilon$).

Expanding $p_{S_3}(\lambda) = \det(B(S_3) - \lambda I)$ along Column $0$ gives
$$p_{S_3}(\lambda) = y_0 p_{S_2}(\lambda) + B_{k+1, 0} B_{0, k+2} B_{k+2, k+1} - B_{k+1, 0} B_{0, k+1} y_{k+2} + B_{k+2, 0} B_{0, k+1} B_{k+1, k+2} - B_{k+2, 0} B_{0, k+2} y_{k+1}.$$
We bound the real part of each of the four off-diagonal terms (using $s^2 = 1$):
1. $B_{0, k+2} B_{k+2, k+1} = (s a^2 + \delta_2)(1 + \delta_3) = s a^2 + \eta_1$ with $|\eta_1| < 3\varepsilon$. Using $B_{k+1, 0} = s x_{k+1, 0} + i y_{k+1, 0}$ with $|y_{k+1, 0}| \le \frac{2\varepsilon}{a} x_{k+1, 0}$:
   $$\operatorname{Re}(B_{k+1, 0} B_{0, k+2} B_{k+2, k+1}) \ge \left(a^2 - 3\varepsilon - (a^2 + 3\varepsilon)\frac{2\varepsilon}{a}\right) x_{k+1, 0} > (a^2 - 6\varepsilon) x_{k+1, 0}.$$
2. Since $B_{k+1, 0} B_{0, k+1} \in \mathbb{R}_{>0}$ and $y_{k+2} \ge 0$,
   $$-B_{k+1, 0} B_{0, k+1} y_{k+2} \ge -|B_{k+1, 0}|\,|B_{0, k+1}| y_{k+2} \ge -\left(1 + \frac{2\varepsilon}{a}\right)(a + \varepsilon) y_{k+2} x_{k+1, 0} \ge -(a + 4\varepsilon) y_{k+2} x_{k+1, 0}.$$
3. Write $z_1 = s B_{k+2, 0}$, $z_2 = s B_{0, k+1}$, $z_3 = B_{k+1, k+2}$. Each satisfies $\operatorname{Re} z_r > 0$ and $|\operatorname{Im} z_r| \le \frac{1}{8} \operatorname{Re} z_r$ (since $\frac{1}{32 K_k} < \frac{1}{8}$, $\frac{\varepsilon}{a - \varepsilon} < \frac{1}{8}$, $2\varepsilon < \frac{1}{8}$). Hence
   $$\operatorname{Re}(B_{k+2, 0} B_{0, k+1} B_{k+1, k+2}) = \operatorname{Re}(z_1 z_2 z_3) \ge \left(1 - \frac{3}{64}\right) (\operatorname{Re} z_1)(\operatorname{Re} z_2)(\operatorname{Re} z_3) > 0.$$
4. Since $B_{k+2, 0} B_{0, k+2} \in \mathbb{R}_{>0}$ and $y_{k+1} \ge 0$,
   $$-B_{k+2, 0} B_{0, k+2} y_{k+1} \ge -\left(1 + \frac{2\varepsilon}{a^2}\right)(a^2 + \varepsilon) y_{k+1} x_{k+2, 0} \ge -(a^2 + 4\varepsilon) y_{k+1} x_{k+2, 0}.$$

Suppose for contradiction that $x_{k+1, 0} \ge \frac{1}{2} x_{k+2, 0}$ (so $x_{k+2, 0} \le 2 x_{k+1, 0}$). Set $Y_2 := \max(y_{k+1}, y_{k+2}) \ge 0$.
- **Case 1A ($Y_2 \le a/4$).** Using $y_0 p_{S_2}(\lambda) \ge 0$ and $a < 1$,
  $$p_{S_3}(\lambda) > \left[(a^2 - 6\varepsilon) - (a + 4\varepsilon)\frac{a}{4} - 2(a^2 + 4\varepsilon)\frac{a}{4}\right] x_{k+1, 0} > \left(\frac{1}{4} a^2 - 9\varepsilon\right) x_{k+1, 0} > 0,$$
  since $\varepsilon < \frac{a^4}{10^6} < \frac{a^2}{36}$.
- **Case 1B ($Y_2 > a/4$).** Since $|y_r - y_{r'}| < 2\varepsilon < \frac{a}{128} < \frac{Y_2}{32}$, we have $y_0, y_{k+1}, y_{k+2} > \frac{1}{2} Y_2$. Hence $p_{S_2}(\lambda) > \frac{1}{4} Y_2^2 - 2\varepsilon > \frac{1}{8} Y_2^2$ (as $2\varepsilon < \frac{a^2}{5 \cdot 10^5} < \frac{1}{8} Y_2^2$), so $y_0 p_{S_2}(\lambda) > \frac{1}{16} Y_2^3$. Since $x_{k+1, 0}, x_{k+2, 0} < \varepsilon$, the negative terms have combined magnitude at most $(a + a^2 + 8\varepsilon) Y_2 \varepsilon < 3 Y_2 \varepsilon < \frac{1}{16} Y_2^3$ (as $48\varepsilon < \frac{a^2}{16} < Y_2^2$). Since Term 1 and Term 3 are strictly positive, $p_{S_3}(\lambda) > 0$.

Thus $p_{S_3}(\lambda) > 0$ for all $\lambda \le \nu$, which implies $l(B(S_3)) > \nu = \min(B_{00}, l(B(S_2)))$, contradicting $\tau$-monotonicity of $B$. Hence
$$x_{k+1, 0} < \frac{1}{2} x_{k+2, 0}. \tag{2}$$

---

**Step 2 ($(k+2)\times(k+2)$ strict GKK minor forces $R := -s \operatorname{Re}(B_{k, 0}) > \frac{a}{3} x_{k+2, 0}$ and $|B_{k, 0}| < 2R$).**
Let $\gamma = \{k+1, \dots, 2k+1\}$, $\alpha = \{0\} \cup \gamma$, $\beta = \{k\} \cup \gamma$ as in Lemma 2. Every column of $A(\alpha, \beta)$ and of $A(\beta \setminus \{\beta_r\}, \gamma)$ ($0 \le r \le k+1$) has at most two entries equal to $1$ and at most one entry of modulus $\le 1$, so its $\ell_2$-norm is $\le \sqrt{3}$. By Lemma 2 (Identity 2A) and Lemma 3:
$$B[\alpha, \beta] = -s a t^k + \delta_{\alpha, \beta}, \qquad |\delta_{\alpha, \beta}| \le K_k \varepsilon < \frac{a^2 t^k}{64} < \frac{1}{2} a t^k.$$
Applying Lemma 0 to the dispersal-1 product $B[\alpha, \beta] B[\beta, \alpha] > 0$, set $Q := -s \operatorname{Re}(B[\beta, \alpha])$. Then
$$Q > 0 \qquad \text{and} \qquad |\operatorname{Im}(B[\beta, \alpha])| \le \frac{2 K_k \varepsilon}{a t^k} Q \le \frac{a}{32} Q.$$

Now expand $B[\beta, \alpha]$ along Column $0$ (rows $\beta_0 = k$ and $\beta_j = k+j$ for $1 \le j \le k+1$) and multiply by $s$:
$$s B[\beta, \alpha] = C_0(B)(s B_{k, 0}) + \sum_{j=1}^{k+1} C_j(B)(s B_{k+j, 0}).$$
By Lemma 2 (Identity 2B) and Lemma 3 (with $m = k+1$),
$$C_0(B) = 1 + \eta_0, \qquad C_j(B) = (-1)^j a + \eta_j \quad (1 \le j \le k+1), \qquad |\eta_r| \le K_k \varepsilon < \frac{a^2 t^k}{64} < \frac{a}{64}.$$
Let $T_j := ((-1)^j a + \eta_j)(s B_{k+j, 0})$ for $1 \le j \le k+1$. Recall from Step 0 that $s B_{k+j, 0} = s \operatorname{sgn}(a_j) x_{k+j, 0} + i s y_{k+j, 0}$ with $|y_{k+j, 0}| \le \frac{1}{32 K_k} x_{k+j, 0} \le \frac{1}{32} x_{k+j, 0}$:
- For $j = 1$: $s \operatorname{sgn}(a_1) = +1$, while $(-1)^1 a = -a$. Hence $\operatorname{Re}(T_1) \ge -(a + \frac{a}{64} + \frac{a}{64 \cdot 32}) x_{k+1, 0} > -\frac{33}{32} a x_{k+1, 0}$, and $|\operatorname{Im}(T_1)| \le (\frac{a}{64} + \frac{65a}{64 \cdot 32}) x_{k+1, 0} < \frac{a}{8} x_{k+1, 0}$.
- For $j = 2$: $s \operatorname{sgn}(a_2) = +1$ and $(-1)^2 a = +a$. Hence $\operatorname{Re}(T_2) \ge \frac{31}{32} a x_{k+2, 0}$ and $|\operatorname{Im}(T_2)| < \frac{a}{8} x_{k+2, 0}$.
- For $3 \le j \le k+1$: $s \operatorname{sgn}(a_j) = (-1)^j$ matches the sign of $(-1)^j a$, so $(-1)^j a \cdot (-1)^j = +a$. Hence $\operatorname{Re}(T_j) \ge \frac{31}{32} a x_{k+j, 0} > 0$ and $|\operatorname{Im}(T_j)| < \frac{a}{8} x_{k+j, 0}$.

Set $S := \sum_{j=2}^{k+1} x_{k+j, 0} \ge x_{k+2, 0} > 0$, and write $s B_{k, 0} = -R + i I_0$ with $R, I_0 \in \mathbb{R}$. By (2), $x_{k+1, 0} < \frac{1}{2} x_{k+2, 0} \le \frac{1}{2} S$, so:
- Real part of $s B[\beta, \alpha]$:
  $$-Q = -(1 + \operatorname{Re}\eta_0) R - (\operatorname{Im}\eta_0) I_0 + \sum_{j=1}^{k+1} \operatorname{Re}(T_j) \ge -\left(1 + \frac{a}{64}\right) R - \frac{a}{64} |I_0| - \frac{33}{64} a S + \frac{62}{64} a S,$$
  which rearranges to
  $$\left(1 + \frac{a}{64}\right) R + \frac{a}{64} |I_0| \ge Q + \frac{29}{64} a S. \tag{3}$$
- Imaginary part of $s B[\beta, \alpha]$: since $|\operatorname{Im}(s B[\beta, \alpha])| \le \frac{a}{32} Q$ and $\sum_{j=1}^{k+1} |\operatorname{Im}(T_j)| < \frac{3}{16} a S$,
  $$\left(1 - \frac{a}{64}\right) |I_0| \le \frac{a}{32} Q + \frac{a}{64} R + \frac{3}{16} a S.$$
  Using $a < 1$ and substituting (3) into the right-hand side:
  $$\frac{63}{64} |I_0| \le \frac{1}{2}\left(Q + \frac{29}{64} a S\right) + \frac{1}{64} R \le \frac{1}{2}\left(\frac{65}{64} R + \frac{1}{64} |I_0|\right) + \frac{1}{64} R = \frac{67}{128} R + \frac{1}{128} |I_0|.$$
  Therefore $\frac{125}{128} |I_0| \le \frac{67}{128} R$, so $|I_0| < R$.

Substituting $|I_0| < R$ back into (3) yields $(1 + \frac{a}{32}) R > Q + \frac{29}{64} a S > \frac{29}{64} a x_{k+2, 0}$, whence
$$R > \frac{29}{66} a x_{k+2, 0} > \frac{1}{3} a x_{k+2, 0} > 0, \qquad |B_{k, 0}| = \sqrt{R^2 + I_0^2} < 2 R. \tag{4}$$
Combining (2) and (4) gives
$$|B_{k, 0}| < 2 R, \qquad |B_{k+1, 0}| < 2 x_{k+1, 0} < \frac{3}{a} R, \qquad |B_{k+2, 0}| < 2 x_{k+2, 0} < \frac{6}{a} R. \tag{5}$$

---

**Step 3 ($4 \times 4$ $\tau$-monotonicity contradiction on $S_4 = \{0, k, k+1, k+2\}$).**
Let $S_3' := \{k, k+1, k+2\}$, $S_4 := \{0, k, k+1, k+2\}$, and $\mu := \min(B_{00}, l(B(S_3')))$. For every real $\lambda \le \mu$, we have $y_r := B_{rr} - \lambda \ge 0$ ($r \in S_4$), $|y_r - y_{r'}| < 2\varepsilon$, and $q_3(\lambda) := \det(B(S_3') - \lambda I) \ge 0$. Set $Y := \max(y_k, y_{k+1}, y_{k+2}) \ge 0$.

Expanding $q_4(\lambda) := \det(B(S_4) - \lambda I)$ along Column $0$:
$$q_4(\lambda) = y_0 q_3(\lambda) + B_{k, 0} M_{k, 0}(B) + B_{k+1, 0} M_{k+1, 0}(B) + B_{k+2, 0} M_{k+2, 0}(B),$$
where $M_{r, 0}$ is the signed $3 \times 3$ cofactor of entry $(r, 0)$ in $B(S_4) - \lambda I$. Since $k \ge 2$, the unperturbed matrix $A(S_4) - \lambda I$ is
$$\begin{pmatrix}
y_0 & 0 & s a & s a^2 \\
0 & y_k & 0 & 0 \\
0 & 1 & y_{k+1} & 0 \\
0 & 0 & 1 & y_{k+2}
\end{pmatrix}$$
(here $A_{0, k} = 0$, $A_{k, k+1} = A_{k, k+2} = 0$, $A_{k, 0} = A_{k+1, 0} = A_{k+2, 0} = 0$ because $k \ge 2$). Direct evaluation gives the exact unperturbed cofactors:
$$M_{k, 0}(A) = -s(a^2 - a y_{k+2}), \qquad M_{k+1, 0}(A) = s y_k (a^2 - a y_{k+2}), \qquad M_{k+2, 0}(A) = -s a^2 y_k y_{k+1}.$$
Notice that each $M_{r, 0}(B) - M_{r, 0}(A) =: \Delta_r$ is the difference of two $3 \times 3$ determinants whose first row has unperturbed entries $\le 1$, remaining rows have unperturbed entries $\le 1 + Y$, and entrywise perturbations $< \varepsilon < 1/2$. Expanding over the $6$ permutations ($7$ error monomials each),
$$|\Delta_r| \le 6 \cdot 7 \varepsilon (1 + Y)^2 = 42 \varepsilon (1 + Y)^2 \qquad (r \in \{k, k+1, k+2\}).$$
Because $a^2 - a y_{k+2}$, $y_k(a^2 - a y_{k+2})$, and $a^2 y_k y_{k+1}$ are **purely real**, the imaginary parts of $B_{k, 0}$, $B_{k+1, 0}$, $B_{k+2, 0}$ vanish from the real part of the unperturbed terms:
$$\operatorname{Re}\!\bigl(B_{k,0} M_{k,0}(A) + B_{k+1,0} M_{k+1,0}(A) + B_{k+2,0} M_{k+2,0}(A)\bigr) = R(a^2 - a y_{k+2}) + x_{k+1, 0} y_k (a^2 - a y_{k+2}) - a^2 y_k y_{k+1} x_{k+2, 0}.$$

- **Case 3A ($Y \le a/8$).** Then $a^2 - a y_{k+2} \ge \frac{7}{8} a^2 > 0$, $x_{k+1, 0} y_k (a^2 - a y_{k+2}) \ge 0$, $y_0 q_3(\lambda) \ge 0$, and $a^2 y_k y_{k+1} x_{k+2, 0} \le a^2 (\frac{a}{8})^2 (\frac{3}{a} R) = \frac{3}{64} a^3 R < \frac{3}{64} a^2 R$. By (5), $|B_{k,0}| + |B_{k+1,0}| + |B_{k+2,0}| < \frac{11}{a} R$, and $(1 + \frac{a}{8})^2 < 2$, so
  $$q_4(\lambda) \ge \left(\frac{7}{8} - \frac{3}{64}\right) a^2 R - 42 \cdot 2 \varepsilon \cdot \frac{11}{a} R = \left(\frac{53}{64} a^2 - \frac{924 \varepsilon}{a}\right) R > \frac{1}{2} a^2 R > 0,$$
  since $\frac{924\varepsilon}{a} < \frac{924 a^3}{10^6} < \frac{1}{100} a^2$.

- **Case 3B ($Y > a/8$).** Since $|y_r - y_{r'}| < 2\varepsilon < \frac{a}{5 \cdot 10^5} < \frac{Y}{6 \cdot 10^4}$, we have $y_0, y_k, y_{k+1}, y_{k+2} > \frac{3}{4} Y$. In $B(S_3') - \lambda I$, the five non-identity permutations have total modulus $< 2\varepsilon Y + 2\varepsilon Y + \varepsilon^2 Y + \varepsilon^3 + 4\varepsilon < 5\varepsilon(1 + Y)$, so
  $$q_3(\lambda) > \left(\frac{3}{4} Y\right)^3 - 5\varepsilon(1 + Y) = \frac{27}{64} Y^3 - 5\varepsilon(1 + Y).$$
  If $a/8 < Y \le 1$, then $5\varepsilon(1+Y) \le 10\varepsilon < \frac{a^4}{10^5} < \frac{1}{80} \cdot \frac{27}{64} Y^3$; if $Y > 1$, then $5\varepsilon(1+Y) < 10\varepsilon Y < \frac{1}{10^5} Y^3$. In both subcases $q_3(\lambda) > \frac{1}{4} Y^3$, hence $y_0 q_3(\lambda) > \frac{3}{16} Y^4$.
  Meanwhile, since $|B_{k,0}|, |B_{k+1,0}|, |B_{k+2,0}| < \varepsilon$ and $\sum_{r} |M_{r,0}(B)| \le (1 + Y) + Y(1 + Y) + Y^2 + 126\varepsilon(1+Y)^2 < 3(1+Y)^2$, the three off-diagonal terms have combined modulus $< 3\varepsilon(1 + Y)^2$.
  - If $a/8 < Y \le 1$: $3\varepsilon(1+Y)^2 \le 12\varepsilon < \frac{12 a^4}{10^6} < \frac{3 a^4}{65536} < \frac{3}{16} Y^4$.
  - If $Y > 1$: $3\varepsilon(1+Y)^2 < 12\varepsilon Y^2 < 12\varepsilon Y^4 < \frac{3}{16} Y^4$.
  Hence $q_4(\lambda) > \frac{3}{16} Y^4 - 3\varepsilon(1 + Y)^2 > 0$.

Therefore $q_4(\lambda) > 0$ for **all** real $\lambda \le \mu$, so $l(B(S_4)) > \mu = \min(B_{00}, l(B(S_3')))$, contradicting $\tau$-monotonicity of $B$. $\square$

---

## 6. Proof of Theorem 2 (Sharpness at $k = 1$: $A_{4, 1, t} \in \overline{\mathrm{SGKK}\tau_4}$ for All $t \in (0, 1)$)

**Theorem 2.** *For every $t \in (0, 1)$ (with $a = 1 - t$), the 1-parameter real Toeplitz family*
$$B_4(t, \varepsilon) := \begin{pmatrix}
1 & \varepsilon^3 & -a & -a^2 \\
1 & 1 & \varepsilon^3 & -a \\
-\varepsilon^6 & 1 & 1 & \varepsilon^3 \\
-\varepsilon^4 & -\varepsilon^6 & 1 & 1
\end{pmatrix}$$
*satisfies $\lim_{\varepsilon \to 0^+} B_4(t, \varepsilon) = A_{4, 1, t}$ and $B_4(t, \varepsilon) \in \mathrm{SGKK}\tau_4$ for all sufficiently small $\varepsilon > 0$. Hence $A_{4, 1, t} \in \overline{\mathrm{SGKK}\tau_4}$ for every $t \in (0, 1)$.*

**Proof.**
1. **Strict GKK property ($P$-matrix + all 24 dispersal-1 Hadamard–Fischer gaps $> 0$).**
   Since $A_{4, 1, t}$ is a $P$-matrix, all 15 principal minors of $B_4(t, \varepsilon)$ have strictly positive $\varepsilon^0$-terms (namely $1$, $t$, or $t^2$). Expanding all 24 dispersal-1 Hadamard–Fischer gaps $\Delta_{\gamma; i, j}(t, \varepsilon) := B_4[\gamma \cup \{i\}] B_4[\gamma \cup \{j\}] - B_4[\gamma \cup \{i, j\}] B_4[\gamma]$ in powers of $\varepsilon$ yields the exact leading terms (verified symbolically in `verify.py`):
   - $|\gamma| = 0$: $(0,1),(1,2),(2,3) \mapsto \varepsilon^3$; $(0,2),(1,3) \mapsto a \varepsilon^6$; $(0,3) \mapsto a^2 \varepsilon^4$.
   - $|\gamma| = 1$:
     - $\gamma = \{0\}$: $(1,2) \mapsto a$; $(1,3) \mapsto t a \varepsilon^6$; $(2,3) \mapsto \varepsilon^3$.
     - $\gamma = \{1\}$: $(0,2) \mapsto a$; $(0,3) \mapsto a^2 \varepsilon^4$; $(2,3) \mapsto a$.
     - $\gamma = \{2\}$: $(0,1) \mapsto a$; $(0,3) \mapsto a^2 \varepsilon^4$; $(1,3) \mapsto a$.
     - $\gamma = \{3\}$: $(0,1) \mapsto \varepsilon^3$; $(0,2) \mapsto t a \varepsilon^6$; $(1,2) \mapsto a$.
   - $|\gamma| = 2$:
     - $\gamma = \{0,1\}, \{0,2\}, \{1,3\}, \{2,3\}$: $\mapsto t a$.
     - $\gamma = \{0,3\}$: $(1,2) \mapsto a(1 + t)$.
     - $\gamma = \{1,2\}$: $(0,3) \mapsto a(3 - t) \varepsilon^3$.

   Every single leading coefficient is strictly positive on $t \in (0, 1)$, so $B_4(t, \varepsilon) \in \mathrm{SGKK}_4$ for all sufficiently small $\varepsilon > 0$.

2. **$\tau$-matrix property (eigenvalue monotonicity + $l(B_4) \ge 0$).**
   Substitute $y := 1 - \lambda$, so $p_\alpha(y) := \det(B_4(\alpha) - (1-y)I)$ has largest real root $r(\alpha) = 1 - l(B_4(\alpha))$. Eigenvalue monotonicity plus $l(B_4) \ge 0$ is equivalent to $r(\beta) \le r(\alpha)$ for all $\emptyset \neq \beta \subseteq \alpha$ and $r(\{0,1,2,3\}) \le 1$. Computing all 15 exact polynomials:
   - **Size 1:** $p_{\{i\}}(y) = y \implies r(\{i\}) = 0$.
   - **Size 2:** $p_{\{0,1\}} = p_{\{1,2\}} = p_{\{2,3\}} = y^2 - \varepsilon^3 \implies r = \varepsilon^{3/2}$; $p_{\{0,3\}} = y^2 - a^2\varepsilon^4 \implies r = a\varepsilon^2$; $p_{\{0,2\}} = p_{\{1,3\}} = y^2 - a\varepsilon^6 \implies r = \sqrt{a}\varepsilon^3$. All satisfy $r > 0$.
   - **Size 3 ($\{0,1,3\}$ and $\{0,2,3\}$):** Both equal
     $$p_{\{0,1,3\}}(y) = y^3 - \varepsilon^3 y - a^2 \varepsilon^4 y + a(a - y)\varepsilon^6 + a\varepsilon^7.$$
     At $y = \varepsilon^{3/2}$ (the maximum of $r(\beta)$ over proper subsets $\beta \subsetneq \{0,1,3\}$): $p_{\{0,1,3\}}(\varepsilon^{3/2}) = -a^2\varepsilon^{11/2} + a^2\varepsilon^6 + O(\varepsilon^7) < 0$. At $y = 2\varepsilon^{3/2}$: $p_{\{0,1,3\}}(2\varepsilon^{3/2}) = 6\varepsilon^{9/2} + O(\varepsilon^{11/2}) > 0$, and $p'_{\{0,1,3\}}(y) = 3y^2 - \varepsilon^3 - a^2\varepsilon^4 - a\varepsilon^6 > 0$ for all $y \ge 2\varepsilon^{3/2}$. Hence $r(\{0,1,3\}) = r(\{0,2,3\}) \in (\varepsilon^{3/2}, 2\varepsilon^{3/2})$, strictly exceeding every proper subset.
   - **Size 3 ($\{0,1,2\}$ and $\{1,2,3\}$):** Both equal $p_{\{0,1,2\}}(y) = y^3 - a - 2\varepsilon^3 y - a\varepsilon^6 y - \varepsilon^{12}$. Since $p_{\{0,1,2\}}(a^{1/3}) < 0$ and $p'_{\{0,1,2\}}(y) > 0$ on $[a^{1/3}, \infty)$, its largest real root satisfies $r(\{0,1,2\}) = r(\{1,2,3\}) = a^{1/3} + O(\varepsilon^3) > \varepsilon^{3/2}$.
   - **Size 4 ($\{0,1,2,3\}$):** $p_{\{0,1,2,3\}}(y) = f(y) + \varepsilon^3 g(t, y, \varepsilon)$ where $f(y) := y^4 - 2ay + a^2$ and $g$ has degree $2$ in $y$. Note:
     - $f(a^{1/3}) = a^{4/3}(a^{2/3} - 1) < 0$,
     - $f'(y) = 4y^3 - 2a \ge 2a > 0$ for all $y \ge a^{1/3}$,
     - $f(1 + u) = t^2 + (4 - 2a)u + 6u^2 + 4u^3 + u^4 \ge t^2 + 2u + u^4 > 0$ for all $u \ge 0$.

     Hence $f$ has a unique root $y_4^* \in (a^{1/3}, 1)$ and $f(y) > 0$ for all $y \ge 1$. For sufficiently small $\varepsilon > 0$, $p_{\{0,1,2,3\}}(y) > 0$ for all $y \ge 1$ (since $t^2 + 2u + u^4$ dominates $\varepsilon^3 |g|$ uniformly on $u \ge 0$), and $p_{\{0,1,2,3\}}(\frac{1}{2}(a^{1/3} + y_4^*)) < 0$. Thus $r(\{0,1,2,3\}) \in (\frac{1}{2}(a^{1/3} + y_4^*), 1)$, so $l(B_4) = 1 - r(\{0,1,2,3\}) > 0$ and $r(\{0,1,2,3\}) > r(\beta)$ for every proper subset $\beta$. $\square$

---

## 7. Proof of Theorem 3 (Closure Separation at $k = 2$: $\overline{\mathrm{SGKK}\tau_6} \subsetneq \overline{\mathrm{SGKK}_6} \cap \mathrm{GKK}\tau_6$)

**Theorem 3.** *For $k = 2$ and every $t \in (0, 1/2)$, set $a = 1 - t$, $c_1 = \frac{t}{4}$, $c_2 = 1 - \frac{t}{2}$, $c_3 = \frac{1 + a^2}{2} c_2$, and $\eta = \delta^2$. Define $B_6(t, \delta) \in \mathbb{R}^{6 \times 6}$ by adding the following $O(\delta)$ perturbation to $A_{6, 2, t}$ (all remaining entries unchanged):*
- *Superdiagonal $+1$:* $(B_6)_{i, i+1} = \delta$ ($0 \le i \le 4$);
- *Superdiagonal $+2$:* $(B_6)_{0,2} = (B_6)_{3,5} = -c_2 \eta$, $(B_6)_{1,3} = (B_6)_{2,4} = -c_3 \eta$;
- *Lower triangle ($r \ge c + 2$):*
  $$(B_6)_{2,0} = (B_6)_{5,3} = -c_2 \eta, \qquad (B_6)_{3,0} = (B_6)_{5,2} = c_1 \eta, \qquad (B_6)_{4,0} = (B_6)_{5,1} = \eta,$$
  $$(B_6)_{4,1} = \tfrac{5}{4} \delta \eta, \qquad (B_6)_{3,1} = (B_6)_{4,2} = -\tfrac{11}{10} c_2 \eta^2, \qquad (B_6)_{5,0} = -2 c_1 c_2 \eta^2.$$

*Then $\lim_{\delta \to 0^+} B_6(t, \delta) = A_{6, 2, t}$ and $B_6(t, \delta) \in \mathrm{SGKK}_6$ for all sufficiently small $\delta > 0$. Consequently, $A_{6, 2, t} \in \overline{\mathrm{SGKK}_6}$ for all $t \in (0, 1/2)$. Combining with Theorem 1 and Holtz's theorem ($A_{6, 2, t} \in \mathrm{GKK}\tau_6$ for small $t > 0$) yields*
$$\overline{\mathrm{SGKK}\tau_6} \subsetneq \overline{\mathrm{SGKK}_6} \cap \mathrm{GKK}\tau_6.$$

**Proof.** Each entry of $B_6(t, \delta)$ is an exact polynomial in $(t, \delta)$ with rational coefficients. Expanding all $2^6 - 1 = 63$ principal minors and all $\sum_{r=0}^4 \binom{6}{r}\binom{6-r}{2} = 240$ dispersal-1 Hadamard–Fischer gaps $\Delta_{\gamma; i, j}(t, \delta) = B_6[\gamma \cup \{i\}] B_6[\gamma \cup \{j\}] - B_6[\gamma \cup \{i, j\}] B_6[\gamma]$ as formal polynomials in $\delta$ over $\mathbb{Q}[t]$:
1. All 63 principal minors have nonzero $\delta^0$-term equal to the corresponding positive principal minor of $A_{6, 2, t}$ (a power of $t$, strictly positive on $(0, 1/2)$).
2. Every one of the 240 dispersal-1 gaps $\Delta_{\gamma; i, j}(t, \delta)$ has a nonzero leading term $p_{\gamma; i, j}(t) \delta^{d(\gamma; i, j)}$ with $d(\gamma; i, j) \in \{0, 1, 2, 3, 4, 5, 6\}$ and $p_{\gamma; i, j}(t) \in \mathbb{Q}[t]$ strictly positive on $(0, 1/2)$. This is certified symbolically with zero floating-point approximation in `verify.py` via exact rational polynomial arithmetic and Sturm's theorem on $(0, 1/2)$ for every single one of the 63 principal minors and 240 dispersal-1 gaps.

Hence for every fixed $t \in (0, 1/2)$, there exists $\delta_0(t) > 0$ such that $B_6(t, \delta) \in \mathrm{SGKK}_6$ for all $\delta \in (0, \delta_0(t))$. By Holtz [OH, §2], $A_{6, 2, t} \in \mathrm{GKK}\tau_6$ for sufficiently small $t \in (0, 1/2)$; by Theorem 1, $A_{6, 2, t} \notin \overline{\mathrm{SGKK}\tau_6}$. Thus $A_{6, 2, t} \in (\overline{\mathrm{SGKK}_6} \cap \mathrm{GKK}\tau_6) \setminus \overline{\mathrm{SGKK}\tau_6}$. $\square$

---

## 8. Proof of Theorem 4 (Non-Approximability Without $\tau$: $A_{n, 1, t} \notin \overline{\mathrm{SGKK}_n}$ for $n \ge 8$)

**Theorem 4.** *Let $n \ge 8$ and $t \in \bigl(0, \frac{\sqrt{5}-1}{2}\bigr)$, so $a := 1 - t \in (0, 1)$ and $\Delta(t) := 1 - t - t^2 > 0$. Then every strict GKK matrix $B \in \mathrm{SGKK}_n \subseteq \mathbb{C}^{n \times n}$ (with no $\tau$-condition assumed) satisfies*
$$\|B - A_{n, 1, t}\|_\infty \ge \varepsilon_0(t) := \frac{a}{100}\min\!\bigl(t^2,\; t a,\; a^2,\; \Delta(t)\bigr) > 0.$$
*In particular, $A_{n, 1, t} \notin \overline{\mathrm{SGKK}_n}$ and hence $\overline{\mathrm{SGKK}_n} \subsetneq \mathrm{GKK}_n$ for every $n \ge 8$.*

**Proof.** Since principal submatrices of strict GKK matrices are strict GKK, it suffices to prove the theorem for $n = 8$. Set $A := A_{8, 1, t}$. From recurrence (1) with $k = 1$, the superdiagonal entries of $A$ are:
$$a_1 = -a < 0, \quad a_2 = -a^2 < 0, \quad a_3 = t a^2 > 0, \quad a_4 = a^3(1+t) > 0, \quad a_5 = a^3 \Delta(t) > 0, \quad a_6 = -t a^4(2+t) < 0.$$
Suppose for contradiction that $B \in \mathrm{SGKK}_8$ satisfies $\|B - A\|_\infty < \varepsilon < \varepsilon_0(t)$. Note $\varepsilon < \frac{t a^2}{100} < \frac{1}{100}$.

**Phase control.** For every $(p, q)$ with $q - p \in \{2, 3, 4\}$, $|A_{p, q}| \ge t a^2 > 100 \varepsilon$. Applying Lemma 0 to $B_{p, q} B_{q, p} > 0$ gives $B_{q, p} = \operatorname{sgn}(A_{p, q}) x_{q, p} + i y_{q, p}$ with $0 < x_{q, p} < \varepsilon$, $|y_{q, p}| \le \frac{2\varepsilon}{t a^2} x_{q, p} \le \frac{1}{50} x_{q, p}$, and $|B_{q, p}| \le \frac{51}{50} x_{q, p}$. Explicitly:
- $B_{p+2, p} = -x_{p+2, p} + i y_{p+2, p}$ ($a_1 < 0$),
- $B_{p+3, p} = -x_{p+3, p} + i y_{p+3, p}$ ($a_2 < 0$),
- $B_{p+4, p} = +x_{p+4, p} + i y_{p+4, p}$ ($a_3 > 0$).

Also $|B_{p, p+1}| < \varepsilon$ for all $p$.

Now fix $r \in \{2, 3\}$ (so $\{r-2, r-1, r, r+1, r+2, r+3, r+4\} \subseteq \{0, \dots, 7\}$). By Toeplitz shift invariance of $A_{8, 1, t}$, the following four dispersal-1 minor identities hold identically for both $r = 2$ and $r = 3$:

1. **Step 1 ($\gamma = \{r-2, r-1\}$, $i = r$, $j = r+2$):**
   Direct $3 \times 3$ determinant gives $A[\alpha, \beta] = -a t^2 < 0$. By Lemma 3 ($m = 3$), $|B[\alpha, \beta] - A[\alpha, \beta]| \le 3^{3/2} 3^2 \varepsilon < 47\varepsilon < \frac{1}{2} a t^2$, so Lemma 0 implies $\operatorname{Re}(B[\beta, \alpha]) < 0$. Expanding $B[\beta, \alpha]$ along its last row (row $r+2$, entries $B_{r+2, r-2}, B_{r+2, r-1}, B_{r+2, r}$):
   $$B[\beta, \alpha] = (1 + \eta_2) B_{r+2, r} + (-a + \eta_1) B_{r+2, r-1} + (a + \eta_0) B_{r+2, r-2}, \qquad |\eta_0|, |\eta_1|, |\eta_2| < 5\varepsilon.$$
   Taking real parts and substituting the signs ($B_{r+2, r} \approx -x_{r+2, r}$, $B_{r+2, r-1} \approx -x_{r+2, r-1}$, $B_{r+2, r-2} \approx +x_{r+2, r-2}$):
   $$0 > \operatorname{Re}(B[\beta, \alpha]) \ge -(1 + 5\varepsilon)\frac{51}{50} x_{r+2, r} + (a - 6\varepsilon) x_{r+2, r-1} + (a - 6\varepsilon) x_{r+2, r-2} > -\frac{11}{10} x_{r+2, r} + \frac{3}{4} a (x_{r+2, r-1} + x_{r+2, r-2}).$$
   Hence $x_{r+2, r-1} < \frac{2}{a} x_{r+2, r}$.

2. **Step 2 ($\gamma = \{r+3, r+4\}$, $i = r$, $j = r+2$):**
   Again $A[\alpha, \beta] = -a t^2 < 0$, so $\operatorname{Re}(B[\beta, \alpha]) < 0$. Expanding $B[\beta, \alpha]$ along its first column (column $r$, entries $B_{r+2, r}, B_{r+3, r}, B_{r+4, r}$):
   $$B[\beta, \alpha] = (1 + \tilde\eta_2) B_{r+2, r} + (-a + \tilde\eta_1) B_{r+3, r} + (a + \tilde\eta_0) B_{r+4, r}, \qquad |\tilde\eta_0|, |\tilde\eta_1|, |\tilde\eta_2| < 5\varepsilon.$$
   By the exact same real-part estimate as Step 1, $x_{r+3, r} < \frac{2}{a} x_{r+2, r}$.

3. **Step 3 ($\gamma = \{r-1, r+3\}$, $i = r$, $j = r+2$):**
   Direct $3 \times 3$ determinant gives $A[\alpha, \beta] = a(1 - t - t^2) = a \Delta(t) > 0$. Since $47\varepsilon < \frac{1}{2} a \Delta(t)$, Lemma 0 implies $\operatorname{Re}(B[\beta, \alpha]) > 0$. Expanding the $3 \times 3$ matrix $B(\{r-1, r+2, r+3\}, \{r-1, r, r+3\})$ into its $6$ permutations:
   - $\operatorname{Re}(B_{r-1, r-1} B_{r+2, r} B_{r+3, r+3}) \le -(1 - 4\varepsilon) x_{r+2, r} \le -\frac{9}{10} x_{r+2, r}$;
   - $|B_{r-1, r} B_{r+2, r-1} B_{r+3, r+3}| \le \varepsilon \cdot \frac{51}{50} x_{r+2, r-1} \cdot \frac{101}{100} \le \frac{3\varepsilon}{a} x_{r+2, r}$ (by Step 1);
   - $|B_{r-1, r-1} B_{r+2, r+3} B_{r+3, r}| \le \frac{3\varepsilon}{a} x_{r+2, r}$ (by Step 2);
   - $|B_{r-1, r+3} B_{r+2, r-1} B_{r+3, r}| \le 2 \cdot \frac{51}{50} \frac{2}{a} x_{r+2, r} \cdot \varepsilon \le \frac{5\varepsilon}{a} x_{r+2, r}$;
   - $|B_{r-1, r+3} B_{r+2, r} B_{r+3, r-1}| \le 2 \cdot \frac{51}{50} x_{r+2, r} \cdot \varepsilon \le \frac{3\varepsilon}{a} x_{r+2, r}$;
   - $|B_{r-1, r} B_{r+2, r+3} B_{r+3, r-1}| \le \varepsilon^2 \cdot \frac{51}{50} x_{r+3, r-1} < 2 \varepsilon^2 x_{r+3, r-1}$.

   Since $\frac{14\varepsilon}{a} < \frac{4}{10}$, we obtain
   $$0 < \operatorname{Re}(B[\beta, \alpha]) < -\frac{1}{2} x_{r+2, r} + 2\varepsilon^2 x_{r+3, r-1} \implies x_{r+2, r} < 4 \varepsilon^2 x_{r+3, r-1}.$$

4. **Step 4 ($\gamma = \{r+1\}$, $i = r-1$, $j = r+3$):**
   Direct $2 \times 2$ determinant gives $A[\alpha, \beta] = a^3 > 0$. Since $9\varepsilon < \frac{1}{2} a^3$, Lemma 0 implies $\operatorname{Re}(B[\beta, \alpha]) > 0$, where $B[\beta, \alpha] = B_{r+1, r-1} B_{r+3, r+1} - B_{r+1, r+1} B_{r+3, r-1}$. Since $|B_{r+1, r-1} B_{r+3, r+1}| \le (\frac{51}{50})^2 x_{r+1, r-1} x_{r+3, r+1} < 2 x_{r+1, r-1} x_{r+3, r+1}$ and $\operatorname{Re}(B_{r+1, r+1} B_{r+3, r-1}) > \frac{1}{2} x_{r+3, r-1}$,
   $$0 < \operatorname{Re}(B[\beta, \alpha]) < 2 x_{r+1, r-1} x_{r+3, r+1} - \frac{1}{2} x_{r+3, r-1} \implies x_{r+3, r-1} < 4 x_{r+1, r-1} x_{r+3, r+1}.$$

**Step 5 (Closing the loop between $r = 2$ and $r = 3$).**
Combining Steps 3 and 4 at $r = 2$ and $r = 3$ yields
$$x_{4, 2} < 16 \varepsilon^2 x_{3, 1} x_{5, 3} \qquad \text{and} \qquad x_{5, 3} < 16 \varepsilon^2 x_{4, 2} x_{6, 4}.$$
Multiplying these two strictly positive inequalities and cancelling $x_{4, 2} x_{5, 3} > 0$:
$$1 < 256 \varepsilon^4 x_{3, 1} x_{6, 4} < 256 \varepsilon^6 < 256 \cdot 10^{-12} < 1,$$
a contradiction. $\square$

**Remark (Contrast at $n = 4, 5$).** By Theorem 2, $A_{4, 1, t} \in \overline{\mathrm{SGKK}\tau_4} \subseteq \overline{\mathrm{SGKK}_4}$ for all $t \in (0, 1)$. Moreover, $A_{5, 1, t} \in \overline{\mathrm{SGKK}_5}$ for every $t \in (0, \frac{\sqrt{5}-1}{2})$ via the explicit non-Toeplitz family $B_5(t, \delta)$ obtained from $A_{5, 1, t}$ by setting $(B_5)_{i, i+1} = \delta$ ($0 \le i \le 3$), $(B_5)_{2,0} = (B_5)_{4,2} = -2(1-t)\delta^2$, $(B_5)_{3,0} = (B_5)_{4,1} = -(2-t)\delta^2$, $(B_5)_{3,1} = -\frac{3}{2}(2-t)\delta^3$, and $(B_5)_{4,0} = \delta^5$ (certified symbolically on $(0, 0.618)$ in `verify.py`).

---

## 9. Lean 4 Formalization Blueprint

Every component of Theorems 1–4 is finite-dimensional matrix algebra and real polynomial analysis, directly formalizable in Lean 4 + Mathlib without deep external machinery:

1. **Definitions (`Conjectures/HoltzSchneiderProblem1/Defs.lean`):**
   - `IsPMatrix (A : Matrix (Fin n) (Fin n) ℂ) : Prop` using `Matrix.submatrix` and `Matrix.det`.
   - `IsStrictGKK (A : Matrix (Fin n) (Fin n) ℂ) : Prop` requiring `IsPMatrix A` and dispersal-1 minor products in `ℝ_{>0}`.
   - `IsTauMatrix (A : Matrix (Fin n) (Fin n) ℂ) : Prop` defining `l(M)` via `sInf {λ : ℝ | (M - λ • 1).det = 0}` and eigenvalue monotonicity on nonempty subsets of `Fin n`.
   - `holtzMatrix (n k : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ` defined recursively via `holtzA`.
2. **Algebraic Core (`Lemmas.lean`):**
   - `lemma0_complex_phase`: 10-line proof using `Complex.mul_conj` and `Complex.re` / `Complex.im`.
   - `lemma1_holtzA_closed_form`: induction on `j ≤ k + 2` from the first-row expansion identity.
   - `lemma2_exact_minor_and_cofactors`: block-triangular determinant lemmas (`Matrix.det_fromBlocks_zero₂₁`, `Matrix.det_of_lowerTriangular`, `Matrix.det_of_upperTriangular`) for `A[α, β] = -s a t^k` and `C_j(A) = (-1)^j a`.
   - `lemma3_det_perturbation`: telescoping column-multilinearity (`Matrix.det_updateColumn_add`) + Hadamard's inequality.
3. **Main Theorems (`Theorem1.lean`–`Theorem4.lean`):**
   - `theorem1_no_strict_gkk_tau_approx`: Steps 1–3 use only explicit $2\times 2$, $3\times 3$, and $4\times 4$ `Matrix.det_fin_three` / `Matrix.det_fin_four` expansions, `linarith`/`nlinarith`, and `IsTauMatrix` contradiction (if `p(λ) > 0` for all `λ ≤ μ`, then no real root lies in `(-∞, μ]`).
   - `theorem2_sharpness_k1`: `B4` explicit matrix, `ring` + `positivity` for all 15 principal minors and 24 dispersal-1 gaps, `intermediate_value_Icc` for all 15 characteristic polynomials.
   - `theorem3_separation_k2` & `theorem4_no_strict_gkk_approx_n8`: explicit `B6` rational certificate (for e.g. $t = 1/5$, $\delta = 1/1000$ via `norm_num` / `decide`, or polynomial Sturm certificate) and 5-step $2\times 2$/$3\times 3$ determinant contradiction for `A_{8,1,t}`.

---
