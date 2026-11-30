# [ARXC-30087] Solution: Complete Resolution of Phasebook WDD Questions 1, 3, and 4 (Zero-Coefficient Thresholds & Symmetric Windows)

## 1. Target Identification & Verbatim Problem Statements

- **UnsolvedScience ID:** `ARXC-30087`
- **Primary Source:** M. Allain, ..., M. Iwen, F. Krahmer, O. Melnyk, M. Wellershoff, et al., *Phasebook: A Survey of Selected Open Problems in Phase Retrieval*, arXiv:2505.15351v1 (May 2025); Section: *Problem: Mathematical Foundations of Wigner Distribution Deconvolution* (`problem_math_foundations_wdd.tex`), Subsection *Vanishing ambiguity function and Subspace Completion*.
- **Notation (`notation.tex`):**
  - $[n] := \{0, 1, \dots, n-1\}$ for $n \in \mathbb{N} \setminus \{0\}$.
  - Unitary DFT matrix $F \in \mathbb{C}^{n \times n}$ with $F_{k,j} := \frac{1}{\sqrt{n}} e^{-2\pi i k j / n} = \frac{1}{\sqrt{n}} \omega^{-kj}$ where $\omega := e^{2\pi i / n}$.
  - Circular shift operator $(S_r \mathbf{x})_j := x_{j - r \bmod n}$ for $j \in [n]$.
  - Hadamard product $(\mathbf{x} \circ \mathbf{y})_j := x_j y_j$.
  - Discrete STFT intensity measurements with full scan $\mathcal{X} = [n]$:
    $$\mathbf{I}_{\xi, x} = \left| F[\mathbf{f} \circ S_x \mathbf{w}]_\xi \right|^2, \qquad x \in [n], \; \xi \in [n].$$
  - Discrete Wigner Distribution Deconvolution (WDD) identity (`eq: wdd disc`):
    $$(F^{-1} \mathbf{I} F)_{\xi, x} = F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x \cdot \overline{F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]}_x, \qquad (\xi, x) \in [n] \times [n].$$
  - Localized window assumption: $\operatorname{supp}(\mathbf{w}) = [\delta]$ for some $2 \le \delta < n/2$ (our proofs hold for all $2 \le \delta \le \lfloor n/2 \rfloor$, and we also settle the unrestricted full-support regime $\mathbf{w} \in \mathbb{C}^n$).
  - Non-vanishing conditioning assumption (`eq: conditioning`): $F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x \neq 0$ for all $x \in [n]$ and $\xi \in [\delta]$ (noting that `[d]` in `eq: conditioning` of the preprint is a typo for `[n]`, as confirmed by the subsequent sentence "a few out of $n\delta$ coefficients are lost").

### Verbatim Statements from `problem_math_foundations_wdd.tex`

> **Question 1 (`\label{q: zero singular}`):**
> *"How many zero coefficients $F \left[\overline{{\bf w}} \circ S_{\xi} {\bf w} \right]_{x}$ are allowed so that ${\bf f}$ may be recovered uniquely?"*

> **Question 3 (`\label{q: sc theory}`):**
> *"Can the performance of SC [Subspace Completion] be theoretically justified?"*

> **Question 4 (`\label{q: truncation}`):**
> *"Which band limit has to be assumed to guarantee unique recovery for symmetric windows and, more generally, what is the quantitative relation between vanishing $|F \left[\overline{{\bf w}} \circ S_{\xi} {\bf w} \right]_{x}|$ and band-limited ${\bf f}$ in terms of WDD?"*

Two signals $\mathbf{f}, \mathbf{g} \in \mathbb{C}^n$ are *equivalent* ($\mathbf{f} \sim \mathbf{g}$) if $\mathbf{g} = e^{i\theta} \mathbf{f}$ for some $\theta \in \mathbb{R}$. Because localized windows $\operatorname{supp}(\mathbf{w}) = [\delta]$ ($\delta < n/2$) cannot recover relative phases across any gap of $\ge \delta - 1$ consecutive zeros even when $F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x \neq 0$ everywhere, standard discrete WDD uniqueness is formulated on the class of **non-vanishing signals** $\mathbf{f} \in (\mathbb{C}^\times)^n$.

---

## 3. Summary of Main Results

For a window $\mathbf{w} \in \mathbb{C}^n$ with $\operatorname{supp}(\mathbf{w}) = [\delta]$ ($2 \le \delta \le \lfloor n/2 \rfloor$), define:
- The **in-band non-negative lag zero set** (the $n \delta$ coefficients referenced in `ARXC-30087`):
  $$Z_+(\mathbf{w}) := \left\{ (\xi, x) \in [\delta] \times [n] \;:\; F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x = 0 \right\}.$$
- The **full active-lag zero set** (all $(2\delta - 1)n$ lags $\xi \in \{-(\delta-1), \dots, \delta-1\} \bmod n$):
  $$Z_{\mathrm{act}}(\mathbf{w}) := \left\{ (\xi, x) \in (\{-(\delta-1), \dots, \delta-1\} \bmod n) \times [n] \;:\; F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x = 0 \right\}.$$
- For an unrestricted window $\mathbf{w} \in \mathbb{C}^n$, the **total zero set** on $[n] \times [n]$:
  $$Z_{\mathrm{all}}(\mathbf{w}) := \left\{ (\xi, x) \in [n] \times [n] \;:\; F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x = 0 \right\}.$$

Write $\operatorname{lpf}(m)$ for the smallest prime divisor of an integer $m > 1$.

### Theorem 1 (Exact Zero-Coefficient Threshold for Localized Windows — Complete Resolution of Question 1)
Let $n \ge 3$ and $2 \le \delta \le \lfloor n/2 \rfloor$. Define
$$z^*_+(n, \delta) := \begin{cases}
\infty & \text{if } n \text{ is odd and } \gcd(\delta - 1, n) = 1, \\
\lfloor \delta / 2 \rfloor & \text{if } n \text{ is even}, \\
\dfrac{p - 1}{p}(\delta - 1) & \text{if } n \text{ is odd and } \gcd(\delta - 1, n) > 1, \quad p = \operatorname{lpf}(\gcd(\delta - 1, n)),
\end{cases}$$
and
$$z^*_{\mathrm{act}}(n, \delta) := \begin{cases}
\infty & \text{if } n \text{ is odd and } \gcd(\delta - 1, n) = 1, \\
\delta - 1 & \text{if } n \text{ is even}, \\
2 \dfrac{p - 1}{p}(\delta - 1) & \text{if } n \text{ is odd and } \gcd(\delta - 1, n) > 1, \quad p = \operatorname{lpf}(\gcd(\delta - 1, n)).
\end{cases}$$
1. **(Sharp Uniqueness & Constructive Recovery):** For every window $\mathbf{w} \in \mathbb{C}^n$ with $\operatorname{supp}(\mathbf{w}) = [\delta]$, if $|Z_+(\mathbf{w})| < z^*_+(n, \delta)$ (equivalently, if $|Z_{\mathrm{act}}(\mathbf{w})| < z^*_{\mathrm{act}}(n, \delta)$), then every non-vanishing signal $\mathbf{f} \in (\mathbb{C}^\times)^n$ is uniquely determined up to global phase by its STFT intensity matrix $\mathbf{I}$, and can be constructively recovered in $O(n \delta \log n)$ operations from the zero-free diagonals.
2. **(Exact Realizable Sharpness):** Whenever $z^*_+(n, \delta) < \infty$, there exists an explicit window $\mathbf{w} \in \mathbb{C}^n$ with $\operatorname{supp}(\mathbf{w}) = [\delta]$ achieving $|Z_+(\mathbf{w})| = z^*_+(n, \delta)$ and $|Z_{\mathrm{act}}(\mathbf{w})| = z^*_{\mathrm{act}}(n, \delta)$ simultaneously, together with explicit inequivalent non-vanishing signals $\mathbf{f}, \mathbf{g} \in (\mathbb{C}^\times)^n$ ($\mathbf{g} \not\sim \mathbf{f}$) having identical STFT intensity matrices $\mathbf{I}(\mathbf{f}) = \mathbf{I}(\mathbf{g})$.

In particular, when $n$ is odd and $\gcd(\delta - 1, n) = 1$, **no** window $\mathbf{w}$ with $\operatorname{supp}(\mathbf{w}) = [\delta]$ can fail uniqueness on $(\mathbb{C}^\times)^n$, regardless of how many ambiguity coefficients vanish (up to the maximum possible $\binom{\delta}{2}$ in $[\delta] \times [n]$).

### Theorem 2 (Exact Zero-Coefficient Threshold for Unrestricted Windows)
Let $n \ge 2$ and $p = \operatorname{lpf}(n)$. Then the exact minimum number of zeros in $[n] \times [n]$ that can destroy unique recovery of $(\mathbb{C}^\times)^n$ is
$$z^*_{\mathrm{all}}(n) = \frac{p - 1}{p} n.$$
1. Every window $\mathbf{w} \in \mathbb{C}^n$ with $|Z_{\mathrm{all}}(\mathbf{w})| < \frac{p-1}{p} n$ uniquely recovers every $\mathbf{f} \in (\mathbb{C}^\times)^n$ up to global phase.
2. For almost every phase vector $\boldsymbol{\theta} \in \mathbb{T}^n$, an explicit periodic-autocorrelation chirped window $\mathbf{w} \in \mathbb{C}^n$ achieves $|Z_{\mathrm{all}}(\mathbf{w})| = \frac{p-1}{p} n$ and fails uniqueness on $(\mathbb{C}^\times)^n$.

### Theorem 3 (Complete Classification of Symmetric-Window Ambiguities & Justification of Subspace Completion — Question 3)
Let $n \ge 4$ be even, $2 \le \delta \le n/2$, and let $\mathbf{w} \in \mathbb{R}^n$ be a generic real symmetric window with $\operatorname{supp}(\mathbf{w}) = [\delta]$ and $w_{\delta - 1 - j} = w_j$, so that $Z_+(\mathbf{w}) = \{(\xi, n/2) : \xi \in [\delta], \; \delta - \xi \text{ even}\}$ has exact cardinality $\lfloor \delta / 2 \rfloor$. A signal $\mathbf{f} \in (\mathbb{C}^\times)^n$ admits an inequivalent ambiguity $\mathbf{g} \in (\mathbb{C}^\times)^n$ ($\mathbf{g} \not\sim \mathbf{f}$) with $\mathbf{I}(\mathbf{g}) = \mathbf{I}(\mathbf{f})$ **if and only if**:
1. **($\delta \ge 3$ odd):** $\mathbf{f}$ is a 2-alternating exponential $f_{2k} = A e^{i(\gamma_0 + \alpha k)}$, $f_{2k+1} = B e^{i(\gamma_1 + \alpha k)}$ ($A, B > 0$, $\gamma_0, \gamma_1 \in \mathbb{R}$, $\alpha = \frac{4\pi m}{n}$ for some $m \in [n/2]$) with $e^{2i(\gamma_1 - \gamma_0)} \neq e^{i\alpha}$. The ambiguity $\mathbf{g}$ is unique up to global phase, given by $g_{2k} = f_{2k}$, $g_{2k+1} = e^{i\phi} f_{2k+1}$ with $e^{i\phi} = e^{i(2\gamma_0 - 2\gamma_1 + \alpha)} \neq 1$. Moreover, $\operatorname{supp}(F\mathbf{f}) = \{m, m + n/2\}$.
2. **($\delta \ge 4$ even):** $\mathbf{f}$ is a 2-alternating exponential $f_{2k} = A e^{i(\gamma_0 + \alpha k)}$, $f_{2k+1} = B e^{i(\gamma_1 + \alpha k)}$ with $A \neq B$ ($\alpha = \frac{4\pi m}{n}$, $m \in [n/2]$). The ambiguity $\mathbf{g}$ is unique up to global phase, given by swapping the even/odd amplitudes: $g_{2k} = (B/A) f_{2k}$, $g_{2k+1} = (A/B) f_{2k+1}$. Moreover, $\operatorname{supp}(F\mathbf{f}) = \{m, m + n/2\}$.
3. **($\delta = 2$ even):** $|f_{2k}| = A$ and $|f_{2k+1}| = B$ are constant with $A \neq B$ (with arbitrary phases). The ambiguity $\mathbf{g}$ is unique up to global phase, given by $g_{2k} = (B/A) f_{2k}$, $g_{2k+1} = (A/B) f_{2k+1}$.

In every case, the ambiguous locus has real codimension $\ge n - 2$ (measure zero in $\mathbb{C}^n$), and every $\mathbf{f} \in (\mathbb{C}^\times)^n$ outside this locus is constructively recovered in closed form via even/odd finite differences that cancel the missing $x = n/2$ Fourier mode.

### Theorem 4 (Sharp Band-Limit Criterion for Symmetric Windows — Question 4)
Let $n \ge 4$ be even, $2 \le \delta \le n/2$, and let $\mathbf{w} \in \mathbb{R}^n$ be any generic real symmetric window with $\operatorname{supp}(\mathbf{w}) = [\delta]$.
1. For any frequency support $\Omega \subseteq \mathbb{Z}_n$ containing **no antipodal pair** $\{m, m + n/2\}$, every $\mathbf{f} \in (\mathbb{C}^\times)^n$ with $\operatorname{supp}(F\mathbf{f}) \subseteq \Omega$ satisfies $F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_{n/2} = 0$ identically for all $\xi \in \mathbb{Z}_n$, and is therefore **uniquely recovered** up to global phase.
2. In particular, for $B$-band-limited non-vanishing signals ($\operatorname{supp}(F\mathbf{f}) \subseteq [B]$), unique recovery holds for all such signals **if and only if $B \le n/2$**. At $B = n/2 + 1$, the antipodal-pair signals with $\operatorname{supp}(F\mathbf{f}) = \{0, n/2\}$ exhibit exact ambiguities for every $\delta \ge 2$.
3. More generally, for an arbitrary zero set $Z_+(\mathbf{w})$ and frequency support $\Omega \subseteq \mathbb{Z}_n$, if $x \notin (\Omega - \Omega) \bmod n$ for every $(\xi, x) \in Z_+(\mathbf{w})$ (where $\Omega - \Omega = \{a - b \bmod n : a, b \in \Omega\}$), then $F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x = 0$ identically on $Z_+(\mathbf{w})$, so WDD recovers all $\delta$ diagonals $\mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ ($\xi \in [\delta]$) directly and uniquely determines every $\mathbf{f} \in (\mathbb{C}^\times)^n$ with $\operatorname{supp}(F\mathbf{f}) \subseteq \Omega$.

---

## 4. Complete Self-Contained Proofs

### 4.1 Preliminaries: Discrete WDD Identity and Conjugate Symmetry

**Lemma 1 (Discrete WDD Identity and Hermitian Symmetry).**
Under $F_{k,j} = \frac{1}{\sqrt{n}} \omega^{-kj}$ and $(S_r \mathbf{x})_j = x_{j - r \bmod n}$:
1. $(F^{-1} \mathbf{I} F)_{\xi, x} = F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x \cdot \overline{F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]}_x$ for all $(\xi, x) \in [n]^2$.
2. For all $\xi, x \in [n]$ and any $\mathbf{v} \in \mathbb{C}^n$,
   $$F[\overline{\mathbf{v}} \circ S_{-\xi} \mathbf{v}]_x = \omega^{x \xi} \overline{F[\overline{\mathbf{v}} \circ S_\xi \mathbf{v}]_{-x}}.$$
   In particular, $(\xi, x) \in Z_{\mathrm{all}}(\mathbf{w}) \iff (-\xi \bmod n, -x \bmod n) \in Z_{\mathrm{all}}(\mathbf{w})$.
3. If $\operatorname{supp}(\mathbf{w}) = [\delta]$ ($2 \le \delta \le \lfloor n/2 \rfloor$), then for $\xi = \delta - 1$:
   $$F[\overline{\mathbf{w}} \circ S_{\delta - 1} \mathbf{w}]_x = \frac{\omega^{-(\delta - 1) x}}{\sqrt{n}} \overline{w_{\delta - 1}} w_0 \neq 0 \qquad \forall x \in [n].$$
   Hence $Z_{\delta - 1} := \{x \in [n] : (\delta - 1, x) \in Z_+(\mathbf{w})\} = \emptyset$.

*Proof.*
(1) Expanding $\mathbf{I}_{k, y} = \frac{1}{n} \sum_{j, \ell \in [n]} f_j \overline{f_\ell} w_{j-y} \overline{w_{\ell-y}} \omega^{-k(j-\ell)}$ and applying $F^{-1}$ on $k$ (index $\xi$) and $F$ on $y$ (index $x$):
$$(F^{-1}\mathbf{I}F)_{\xi, x} = \frac{1}{n^2} \sum_{k, y, j, \ell} f_j \overline{f_\ell} w_{j-y} \overline{w_{\ell-y}} \omega^{k(\xi - j + \ell)} \omega^{-yx} = \frac{1}{n} \sum_{j, y} f_j \overline{f_{j-\xi}} w_{j-y} \overline{w_{j-y-\xi}} \omega^{-yx}.$$
Substituting $u = j - y \bmod n$ (so $y = j - u \bmod n$) separates the sums into
$$\left(\frac{1}{\sqrt{n}} \sum_{j \in [n]} f_j \overline{f_{j-\xi}} \omega^{-jx}\right) \left(\frac{1}{\sqrt{n}} \sum_{u \in [n]} w_u \overline{w_{u-\xi}} \omega^{ux}\right) = F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x \cdot \overline{F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]}_x.$$
(2) Replacing $j$ by $u = j + \xi \bmod n$ in $F[\overline{\mathbf{v}} \circ S_{-\xi} \mathbf{v}]_x = \frac{1}{\sqrt{n}} \sum_j \overline{v_j} v_{j+\xi} \omega^{-jx}$ yields $\frac{\omega^{x\xi}}{\sqrt{n}} \sum_u \overline{v_{u-\xi}} v_u \omega^{-ux} = \omega^{x\xi} \overline{\frac{1}{\sqrt{n}} \sum_u \overline{v_u} v_{u-\xi} \omega^{ux}} = \omega^{x\xi} \overline{F[\overline{\mathbf{v}} \circ S_\xi \mathbf{v}]_{-x}}$.
(3) Since $w_j \neq 0 \iff 0 \le j \le \delta - 1$ and $\delta \le n/2$, we have $w_j \neq 0$ and $w_{j - (\delta-1) \bmod n} \neq 0$ simultaneously iff $j = \delta - 1$, where the product is $\overline{w_{\delta-1}} w_0 \neq 0$. $\square$

---

### 4.2 Signed Cayley Graph Uniqueness Criterion

**Lemma 2 (Signed Cayley Graph Criterion for Full Diagonals).**
Let $\Gamma \subseteq \mathbb{Z}_n$ be a nonempty subset of lags. The collection of diagonals $\{\mathbf{f} \circ S_\xi \overline{\mathbf{f}} : \xi \in \Gamma\}$ uniquely determines every $\mathbf{f} \in (\mathbb{C}^\times)^n$ up to global phase **if and only if**:
1. $\gcd(\{n\} \cup \Gamma) = 1$, and
2. either $n$ is odd, or $\Gamma$ contains at least one even element.

Moreover, when (1) and (2) hold, $\mathbf{f}$ is constructively recovered up to global phase from $\{\mathbf{f} \circ S_\xi \overline{\mathbf{f}} : \xi \in \Gamma\}$ in $O(n |\Gamma|)$ arithmetic operations.

*Proof.*
For $\mathbf{f}, \mathbf{g} \in (\mathbb{C}^\times)^n$, write $g_j = t_j e^{i\phi_j} f_j$ with $t_j > 0$ and $\phi_j \in \mathbb{R} / 2\pi\mathbb{Z}$. Then $\mathbf{g} \circ S_\xi \overline{\mathbf{g}} = \mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ for all $\xi \in \Gamma$ is equivalent to
$$\phi_j \equiv \phi_{j - \xi} \pmod{2\pi} \quad \text{and} \quad s_j + s_{j - \xi} = 0 \qquad (\forall j \in \mathbb{Z}_n, \; \forall \xi \in \Gamma),$$
where $s_j := \log t_j \in \mathbb{R}$.
- **Phases:** $\phi_j$ is constant on each coset of the subgroup $H = \langle \Gamma \rangle = h \mathbb{Z}_n$, where $h = \gcd(\{n\} \cup \Gamma)$. Thus $\phi_j$ is forced to be constant on $\mathbb{Z}_n$ iff $h = 1$.
- **Magnitudes:** Assume $h = 1$. From $s_{j + \xi} = -s_j$ ($\forall \xi \in \Gamma$), induction gives $s_{j + \sum c_\xi \xi} = (-1)^{\sum c_\xi} s_j$ for any integers $c_\xi$.
  - If $n$ is odd, pick any $\xi \in \Gamma$ (nonempty): $s_j = s_{j + n \xi} = (-1)^n s_j = -s_j \implies s_j = 0$ for all $j$.
  - If $n$ is even and some $\xi_0 \in \Gamma$ is even: since $h = 1$, write $1 \equiv \sum_{\xi \in \Gamma} c_\xi \xi \pmod n$. If $s_0 \neq 0$, then $\chi(x) := s_x / s_0 \in \{\pm 1\}$ is a well-defined homomorphism $\mathbb{Z}_n \to \{\pm 1\}$ with $\chi(\xi) = -1$ for all $\xi \in \Gamma$. Since $n$ is even, the unique nontrivial homomorphism $\mathbb{Z}_n \to \{\pm 1\}$ is $x \mapsto (-1)^x$, which satisfies $\chi(\xi_0) = (-1)^{\xi_0} = +1 \neq -1$, contradiction. Hence $s_j = 0$ for all $j$.
  - Conversely, if $n$ is even and every $\xi \in \Gamma$ is odd, then $s_j = (-1)^j c$ ($c \in \mathbb{R} \setminus \{0\}$) solves $s_j + s_{j-\xi} = 0$ for all $\xi \in \Gamma$, giving an inequivalent $\mathbf{g} = (e^{(-1)^j c} f_j)$.
- **Constructive recovery:** Since $\gcd(\{n\} \cup \Gamma) = 1$, the undirected Cayley graph on $\mathbb{Z}_n$ with generators $\Gamma$ is connected (finding a spanning tree takes $O(n|\Gamma|)$ time), which determines all phase differences $\theta_j - \theta_0$ and all relations $\log|f_j| + \log|f_{j-\xi}| = \log|d^{(\xi)}_j|$. Either $\xi = 0 \in \Gamma$ gives $|f_j| = \sqrt{d^{(0)}_j}$ directly, or a single odd cycle (guaranteed since the graph is connected and non-bipartite, found by BFS in $O(n|\Gamma|)$ time) uniquely determines $\log|f_{j_0}|$ at one vertex by alternating sum, and hence every $|f_j|$ along the spanning tree. $\square$

---

### 4.3 Proof of Theorem 1(1): Sharp Uniqueness Lower Bound

Let $\mathbf{w} \in \mathbb{C}^n$ satisfy $\operatorname{supp}(\mathbf{w}) = [\delta]$ ($2 \le \delta \le \lfloor n/2 \rfloor$), and let
$$\Gamma_{\mathrm{full}} := \left\{ \xi \in [\delta] \;:\; Z_\xi = \emptyset \right\}, \qquad Z_\xi := \{x \in [n] : (\xi, x) \in Z_+(\mathbf{w})\}.$$
By Lemma 1(3), $\delta - 1 \in \Gamma_{\mathrm{full}}$, so $\Gamma_{\mathrm{full}} \neq \emptyset$. For every $\xi \in \Gamma_{\mathrm{full}}$, the entire diagonal $\mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ is recovered by inverse DFT of $(F^{-1}\mathbf{I}F)_{\xi, \cdot} / \overline{F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_\cdot}$ in $O(n \log n)$ operations.

Suppose uniqueness on $(\mathbb{C}^\times)^n$ fails. By Lemma 2, $\Gamma_{\mathrm{full}}$ must violate condition (1) or condition (2):

- **Case A ($\gcd(\{n\} \cup \Gamma_{\mathrm{full}}) > 1$):** Let $q$ be a prime divisor of $\gcd(\{n\} \cup \Gamma_{\mathrm{full}})$. Since $\delta - 1 \in \Gamma_{\mathrm{full}}$, we have $q \mid \gcd(\delta - 1, n)$. Every $\xi \in [\delta]$ with $q \nmid \xi$ must lie outside $\Gamma_{\mathrm{full}}$, so $|Z_\xi| \ge 1$. Since $q \mid \delta - 1$, the set $[\delta] = \{0, 1, \dots, \delta - 1\}$ contains $\frac{\delta - 1}{q} + 1$ multiples of $q$, and therefore
  $$|Z_+(\mathbf{w})| = \sum_{\xi \in [\delta]} |Z_\xi| \ge \#\{\xi \in [\delta] : q \nmid \xi\} = \frac{q - 1}{q}(\delta - 1).$$
  Moreover, since $q \nmid \xi \implies \xi \neq 0$, every such zero $(\xi, x)$ pairs with a distinct conjugate zero $(-\xi \bmod n, -x \bmod n)$ in $Z_{\mathrm{act}}(\mathbf{w})$ by Lemma 1(2), giving
  $$|Z_{\mathrm{act}}(\mathbf{w})| \ge 2 \frac{q - 1}{q}(\delta - 1).$$
  - If $n$ is odd and $\gcd(\delta - 1, n) = 1$, no such prime $q$ exists — contradiction!
  - If $n$ is odd and $\gcd(\delta - 1, n) > 1$, then $q \ge p := \operatorname{lpf}(\gcd(\delta - 1, n))$, so $|Z_+(\mathbf{w})| \ge \frac{p-1}{p}(\delta - 1) = z^*_+(n, \delta)$ and $|Z_{\mathrm{act}}(\mathbf{w})| \ge 2 \frac{p-1}{p}(\delta - 1) = z^*_{\mathrm{act}}(n, \delta)$.
  - If $n$ is even and $\delta$ is odd, then $q \ge 2$, so $|Z_+(\mathbf{w})| \ge \frac{\delta - 1}{2} = \lfloor \delta / 2 \rfloor = z^*_+(n, \delta)$ and $|Z_{\mathrm{act}}(\mathbf{w})| \ge \delta - 1 = z^*_{\mathrm{act}}(n, \delta)$.
  - If $n$ is even and $\delta$ is even, then $\delta - 1$ is odd, so $q \ge 3$ and $\delta - 1 \ge 3$ (i.e., $\delta \ge 4$). Hence
    $$|Z_+(\mathbf{w})| \ge \frac{2}{3}(\delta - 1) \ge \frac{\delta}{2} = z^*_+(n, \delta), \qquad |Z_{\mathrm{act}}(\mathbf{w})| \ge \frac{4}{3}(\delta - 1) > \delta - 1 = z^*_{\mathrm{act}}(n, \delta).$$

- **Case B ($n$ is even and every $\xi \in \Gamma_{\mathrm{full}}$ is odd):** Since $\delta - 1 \in \Gamma_{\mathrm{full}}$, $\delta - 1$ must be odd, so $\delta$ is even. Every even $\xi \in [\delta]$ (namely $\xi = 0, 2, \dots, \delta - 2$, total $\delta / 2$ lags) must satisfy $|Z_\xi| \ge 1$. Hence
  $$|Z_+(\mathbf{w})| \ge \frac{\delta}{2} = \lfloor \delta / 2 \rfloor = z^*_+(n, \delta).$$
  In $Z_{\mathrm{act}}(\mathbf{w})$, lag $\xi = 0$ contributes at least $1$ zero and each positive even lag $\xi \in \{2, 4, \dots, \delta - 2\}$ contributes at least $2$ zeros (from $\pm \xi$ by Lemma 1(2)), giving
  $$|Z_{\mathrm{act}}(\mathbf{w})| \ge 1 + 2\left(\frac{\delta}{2} - 1\right) = \delta - 1 = z^*_{\mathrm{act}}(n, \delta).$$

In all cases, $|Z_+(\mathbf{w})| < z^*_+(n, \delta)$ (or $|Z_{\mathrm{act}}(\mathbf{w})| < z^*_{\mathrm{act}}(n, \delta)$) forces uniqueness on $(\mathbb{C}^\times)^n$ and constructive recovery in $O(n \delta \log n)$ operations. $\square$

---

### 4.4 Proof of Theorem 1(2): Exact Sharpness Constructions

We treat the three finite-threshold regimes separately.

#### Regime 1: $n$ even, $\delta \ge 3$ odd ($z^*_+ = (\delta - 1)/2$, $z^*_{\mathrm{act}} = \delta - 1$)
Let $m = (\delta + 1)/2$ and consider real symmetric windows $\mathbf{w}(\mathbf{u}) \in \mathbb{R}^n$ parameterized by $\mathbf{u} = (u_0, \dots, u_{m-1}) \in \mathbb{R}^m$ via $w_j = u_{\min(j, \delta - 1 - j)}$ for $j \in [\delta]$ and $w_j = 0$ for $j \ge \delta$.
For every $\xi \in [\delta]$ and $x \in [n]$,
$$F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x = \frac{\omega^{-\xi x}}{\sqrt{n}} Q_{\xi, x}(\mathbf{u}), \qquad Q_{\xi, x}(\mathbf{u}) := \sum_{j=0}^{\delta - 1 - \xi} w_j w_{j + \xi} \omega^{-j x}.$$
1. **Forced zeros on $Z^{(2)} := \{(\xi, n/2) : \xi \in [\delta], \; \xi \text{ odd}\}$:**
   For $\xi$ odd, $\delta - 1 - \xi$ is odd and $w_{\delta - 1 - \xi - j} w_{\delta - 1 - j} = w_{j + \xi} w_j$, while $(-1)^{\delta - 1 - \xi - j} = -(-1)^j$. Pairing $j$ with $\delta - 1 - \xi - j$ gives $Q_{\xi, n/2}(\mathbf{u}) \equiv 0$.
2. **Non-vanishing off $Z^{(2)}$:**
   - If $\xi \in [\delta]$ is **even**, set $a = (\delta - 1 - \xi)/2 \in \{0, \dots, m - 1\}$. Then $a + \xi = \delta - 1 - a$, so $w_a w_{a+\xi} = u_a^2$. For any $j' \in \{0, \dots, \delta - 1 - \xi\}$, $w_{j'} w_{j'+\xi} = u_a^2$ requires $\{j', j' + \xi\} \subseteq \{a, \delta - 1 - a\}$, which holds uniquely at $j' = a$ (both for $\xi > 0$ and for $\xi = 0$, where $a = m - 1$ is the unique center index). Thus the coefficient of $u_a^2$ in $Q_{\xi, x}(\mathbf{u})$ is $\omega^{-ax} \neq 0$, so $Q_{\xi, x} \not\equiv 0$ for all $x \in [n]$.
   - If $\xi \in [\delta]$ is **odd** and $x \neq n/2$, set $a = (\delta - 2 - \xi)/2 \in \{0, \dots, m - 2\}$. Then $\{j' : w_{j'} \in \{u_a, u_{a+1}\}\} = \{a, a+1, a+\xi, a+1+\xi\}$ (collapsing to $\{m-2, m-1, m\}$ when $\xi = 1$). In all cases, the only pairs $(j', j' + \xi)$ with $w_{j'} w_{j'+\xi} = u_a u_{a+1}$ are $j' = a$ and $j' = a + 1$. Hence the coefficient of $u_a u_{a+1}$ in $Q_{\xi, x}(\mathbf{u})$ is $\omega^{-ax}(1 + \omega^{-x}) \neq 0$ (since $x \neq n/2$), so $Q_{\xi, x} \not\equiv 0$.
   Since a finite union of proper real algebraic hypersurfaces $\{Q_{\xi, x}(\mathbf{u}) = 0\} \cup \{u_j = 0\}$ has Lebesgue measure zero in $\mathbb{R}^m$, almost every $\mathbf{u} \in \mathbb{R}^m$ produces $\operatorname{supp}(\mathbf{w}) = [\delta]$ with $Z_+(\mathbf{w}) = Z^{(2)}$ ($|Z_+| = \frac{\delta-1}{2}$, $|Z_{\mathrm{act}}| = \delta - 1$).
3. **Explicit ambiguity:** Set $f_j = 1$ for $j$ even, $f_j = i$ for $j$ odd, and $g_j = \overline{f_j}$ (i.e., $g_{2k} = 1, g_{2k+1} = -i$). Clearly $\mathbf{f}, \mathbf{g} \in (\mathbb{C}^\times)^n$ and $\mathbf{g} \not\sim \mathbf{f}$. For $\xi$ even, $f_j \overline{f_{j-\xi}} = 1 = g_j \overline{g_{j-\xi}}$. For $\xi$ odd, $f_j \overline{f_{j-\xi}} = -i(-1)^j$ and $g_j \overline{g_{j-\xi}} = +i(-1)^j$, whose DFTs vanish for all $x \neq n/2$. By Lemma 1(1), $\mathbf{I}(\mathbf{f}) = \mathbf{I}(\mathbf{g})$.

#### Regime 2: $n$ even, $\delta \ge 2$ even ($z^*_+ = \delta / 2$, $z^*_{\mathrm{act}} = \delta - 1$)
Let $m = \delta / 2$ and parameterize real symmetric windows by $\mathbf{u} = (u_0, \dots, u_{m-1}) \in \mathbb{R}^m$ via $w_j = u_{\min(j, \delta - 1 - j)}$.
1. **Forced zeros on $Z^{(\mathrm{even})} := \{(\xi, n/2) : \xi \in [\delta], \; \xi \text{ even}\}$:** For $\xi$ even, $\delta - 1 - \xi$ is odd, so palindromic pairing gives $Q_{\xi, n/2}(\mathbf{u}) \equiv 0$.
2. **Non-vanishing off $Z^{(\mathrm{even})}$:**
   - If $\xi \in [\delta]$ is **odd**, $a = (\delta - 1 - \xi)/2 \le m - 1$ satisfies $a < m \le a + \xi = \delta - 1 - a$, so $u_a^2$ appears uniquely at $j' = a$ with coefficient $\omega^{-ax} \neq 0$.
   - If $\xi \in [\delta]$ is **even** and $x \neq n/2$: for $\xi = 0$, $u_{m-1}^2$ appears uniquely at $j' = m - 1$ and $j' = m$, with coefficient $\omega^{-(m-1)x}(1 + \omega^{-x}) \neq 0$; for $\xi \ge 2$ even, $a = (\delta - 2 - \xi)/2 \le m - 2$ and $u_a u_{a+1}$ appears uniquely at $j' = a, a+1$, with coefficient $\omega^{-ax}(1 + \omega^{-x}) \neq 0$.
   Thus almost every $\mathbf{u} \in \mathbb{R}^m$ achieves $\operatorname{supp}(\mathbf{w}) = [\delta]$, $Z_+(\mathbf{w}) = Z^{(\mathrm{even})}$, $|Z_+| = \delta / 2$, and $|Z_{\mathrm{act}}| = 1 + 2(\delta/2 - 1) = \delta - 1$.
3. **Explicit ambiguity:** Set $f_{2k} = 2, f_{2k+1} = 1$ and $g_{2k} = 1, g_{2k+1} = 2$. Clearly $\mathbf{f}, \mathbf{g} \in (\mathbb{C}^\times)^n$ and $\mathbf{g} \not\sim \mathbf{f}$. For $\xi$ odd, $f_j \overline{f_{j-\xi}} = 2 = g_j \overline{g_{j-\xi}}$. For $\xi$ even, $f_j \overline{f_{j-\xi}} - g_j \overline{g_{j-\xi}} = 3(-1)^j$, whose DFT vanishes for all $x \neq n/2$. By Lemma 1(1), $\mathbf{I}(\mathbf{f}) = \mathbf{I}(\mathbf{g})$.

#### Regime 3: $n$ odd, $\gcd(\delta - 1, n) > 1$, $p = \operatorname{lpf}(\gcd(\delta - 1, n)) \ge 3$ ($z^*_+ = \frac{p-1}{p}(\delta-1)$, $z^*_{\mathrm{act}} = 2\frac{p-1}{p}(\delta-1)$)
Write $\delta - 1 = k p$ ($k \ge 1$) and $\zeta_p := e^{2\pi i / p}$. For parameters $\beta \in (0, 1)$ and $\varepsilon \in (0, 1/3]$, define the real polynomial of degree $kp = \delta - 1$:
$$P(z; \beta, \varepsilon) := \widetilde{P}_1(z; \beta) \cdot P_2(z^p; \varepsilon) = \sum_{j=0}^{kp} r_j z^j,$$
where
$$\widetilde{P}_1(z; \beta) := \beta (z - \beta^{-1}) \frac{z^p - \beta^p}{z - \beta} = -\beta^{p-1} + (\beta^2 - 1)\sum_{t=0}^{p-2} \beta^t z^{p - 1 - t} + \beta z^p, \qquad P_2(u; \varepsilon) := \sum_{m=0}^{k-1} \varepsilon^m u^m.$$
Define the chirped window $\mathbf{w} \in \mathbb{C}^n$ by
$$w_j := r_j \, \zeta_p^{-j(j-1)/2} \quad (0 \le j \le \delta - 1), \qquad w_j := 0 \quad (\delta \le j \le n - 1).$$

**Step 1 ($\operatorname{supp}(\mathbf{w}) = [\delta]$).** Writing $j = m p + s$ ($0 \le m \le k-1$, $0 \le s \le p-1$) and $j = kp$, the explicit coefficients $r_j$ are:
- $r_0 = -\beta^{p-1} < 0$;
- $r_{mp + (p-1-t)} = \varepsilon^m (\beta^2 - 1) \beta^t < 0$ for $0 \le m \le k-1$ and $0 \le t \le p - 2$;
- $r_{mp} = \varepsilon^{m-1}\beta - \varepsilon^m \beta^{p-1} = \varepsilon^{m-1} \beta (1 - \varepsilon \beta^{p-2}) > 0$ for $1 \le m \le k-1$ (since $p \ge 3$ and $\varepsilon, \beta \in (0, 1)$);
- $r_{kp} = \varepsilon^{k-1} \beta > 0$.
Thus $r_j \neq 0$ for every $j \in [\delta]$, so $\operatorname{supp}(\mathbf{w}) = [\delta]$ for **all** $\beta \in (0, 1)$ and $\varepsilon \in (0, 1/3]$.

**Step 2 (Exact vanishing on $Z^{(p)} := \{(\xi, (\xi n/p) \bmod n) : \xi \in [\delta], \; p \nmid \xi\}$).**
Using the right-shift convention $(S_\xi \mathbf{w})_j = w_{j - \xi}$ and setting $j = m + \xi$ ($0 \le m \le \delta - 1 - \xi$):
$$w_m \overline{w_{m + \xi}} = r_m r_{m + \xi} \zeta_p^{-m(m-1)/2 + (m+\xi)(m+\xi-1)/2} = r_m r_{m + \xi} \zeta_p^{\xi(\xi - 1)/2} \zeta_p^{\xi m}.$$
Therefore, for all $\xi \in [\delta]$ and $x \in [n]$, with $\eta := \omega^{\xi n / p - x} \in S^1$,
$$F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x = \frac{\omega^{-\xi x} \zeta_p^{\xi(\xi - 1)/2}}{\sqrt{n}} \, G_\xi(\eta; \beta, \varepsilon), \qquad G_\xi(\eta; \beta, \varepsilon) := \sum_{m=0}^{kp - \xi} r_m r_{m + \xi} \eta^m.$$
Notice the algebraic Blaschke identity:
$$\widetilde{P}_1(z; \beta)\widetilde{P}_1(z^{-1}; \beta) = (\beta z - 1)(\beta z^{-1} - 1) \prod_{t=1}^{p-1} (z - \beta\zeta_p^t)(z^{-1} - \beta\zeta_p^{-t}) = (z^p - \beta^p)(z^{-p} - \beta^p).$$
Hence $P(z; \beta, \varepsilon) P(z^{-1}; \beta, \varepsilon) = (z^p - \beta^p)(z^{-p} - \beta^p) P_2(z^p; \varepsilon) P_2(z^{-p}; \varepsilon)$ is a Laurent polynomial in $z^p$ alone. Its coefficient of $z^\xi$ is precisely the aperiodic autocorrelation $G_\xi(1; \beta, \varepsilon) = \sum_{m=0}^{kp-\xi} r_m r_{m+\xi}$, which therefore vanishes identically for every $\xi \in [\delta]$ with $p \nmid \xi$. Since $\eta = 1 \iff x \equiv \xi n / p \pmod n$, we obtain $Z^{(p)} \subseteq Z_+(\mathbf{w})$.

**Step 3 (No extra zeros for sufficiently small $\beta > 0$).**
Fix $\varepsilon = 1/3$ (so $\frac{\varepsilon^2}{1 - \varepsilon^2} = \frac{1}{8} < 1$). For any $(\xi, x) \in ([\delta] \times [n]) \setminus Z^{(p)}$, we compute the exact leading term of $G_\xi(\eta; \beta, \varepsilon)$ as $\beta \to 0^+$. From Step 1, the $\beta$-valuations $v(r_j)$ are:
- $v(r_{mp + p - 1 - t}) = t$ (leading coeff $-\varepsilon^m$) for $0 \le m \le k-1$, $0 \le t \le p - 2$;
- $v(r_{mp}) = 1$ (leading coeff $+\varepsilon^{m-1}$) for $1 \le m \le k$;
- $v(r_0) = p - 1$ (leading coeff $-1$).

Write $\xi = q p + r$ with $0 \le q \le k$ and $0 \le r \le p - 1$:
- **Case (i): $r = 0$, $q = k$ ($\xi = \delta - 1$).** Only $m = 0$ occurs: $G_{kp}(\eta) = r_0 r_{kp} = -\varepsilon^{k-1} \beta^p \neq 0$.
- **Case (ii): $r = 0$, $0 \le q \le k - 1$ ($p \mid \xi$).** The unique indices with $v(r_j) + v(r_{j+\xi}) = 0$ are $j = m p + p - 1$ ($0 \le m \le k - 1 - q$), giving
  $$G_{qp}(\eta) = \eta^{p-1} \sum_{m=0}^{k-1-q} \varepsilon^{2m + q} (\eta^p)^m + O(\beta^2).$$
  The sum has magnitude $\ge \varepsilon^q \left(1 - \frac{\varepsilon^2}{1 - \varepsilon^2}\right) = \frac{7}{8} \varepsilon^q > 0$ for every $\eta \in S^1$.
- **Case (iii): $1 \le r \le p - 1$ ($p \nmid \xi$, so $(\xi, x) \notin Z^{(p)} \implies \eta \neq 1$).**
  Check all pairs $(j, j + \xi)$ with $j = mp + s$ ($0 \le s \le p - 1$, $0 \le m \le k - 1 - q$):
  - For $s = p - 1 - r$: $j + \xi = (m + q)p + (p - 1)$ has $v = 0$ (coeff $-\varepsilon^{m+q}$).
    - If $1 \le r \le p - 2$: $v(r_j) = r$ (coeff $-\varepsilon^m$), giving $+\varepsilon^{2m+q} \beta^r \eta^{mp+p-1-r}$.
    - If $r = p - 1$ ($s = 0$): for $m = 0$, $v(r_0) = p - 1$ (giving $+\varepsilon^q \beta^{p-1}$); for $m \ge 1$, $v(r_{mp}) = 1$ (giving $-\varepsilon^{2m+q-1} \beta^1 \eta^{mp}$).
  - For $s = p - r$ (so $1 \le s \le p - 1$): $j + \xi = (m + q + 1)p$ has $v = 1$ (coeff $+\varepsilon^{m+q}$), while $v(r_j) = r - 1$ (coeff $-\varepsilon^m$), giving $-\varepsilon^{2m+q} \beta^r \eta^{mp + p - r}$.
  - For $s = 0$ and $m \ge 1$ (when $1 \le r \le p - 2$): $v(r_{mp}) = 1$ (coeff $+\varepsilon^{m-1}$) and $j + \xi = (m + q)p + r$ has $v = p - 1 - r$ (coeff $-\varepsilon^{m+q}$), giving $-\varepsilon^{2m+q-1} \beta^{p - r} \eta^{mp}$.
  - For $s = p - 1$ and $m \le k - 2 - q$ (equivalently $m' = m + 1 \in \{1, \dots, k - 1 - q\}$, $j = m'p - 1$): $v(r_{m'p - 1}) = 0$ (coeff $-\varepsilon^{m'-1}$) and $j + \xi = (m' + q)p + (r - 1)$ has $v = p - r$ (coeff $-\varepsilon^{m'+q}$), giving $+\varepsilon^{2m'+q-1} \beta^{p - r} \eta^{m'p - 1}$.
  - For every other $s \in \{1, \dots, p - 2\} \setminus \{p - 1 - r, p - r\}$:
    - If $s + r < p - 1$: $v(r_j) + v(r_{j+\xi}) = (p-1-s) + (p-1-s-r) \ge r + 2 > \min(r, p-r)$.
    - If $s + r > p$: $v(r_j) + v(r_{j+\xi}) = (p-1-s) + (2p-1-s-r) \ge p - r + 2 > \min(r, p-r)$.
  Since $p$ is odd, $r \neq p - r$ strictly! Thus there is **never** a tie between $\beta^r$ and $\beta^{p-r}$:
  - If $r < p/2$ (or $q = k - 1$, where no $m \ge 1$ exists with $m + q \le k - 1$): the unique minimum $\beta$-exponent is $r$, with leading term
    $$\beta^r \eta^{p - 1 - r} (1 - \eta) \sum_{m=0}^{k-1-q} \varepsilon^{2m + q} (\eta^p)^m,$$
    which is strictly nonzero because $\eta \neq 1$ and $\left|\sum_{m=0}^{k-1-q} \varepsilon^{2m+q} (\eta^p)^m\right| \ge \frac{7}{8} \varepsilon^q > 0$.
  - If $r > p/2$ and $q \le k - 2$: the unique minimum $\beta$-exponent is $p - r$, with leading term
    $$\beta^{p-r} \eta^{-1} (1 - \eta) \sum_{m=1}^{k-1-q} \varepsilon^{2m + q - 1} (\eta^p)^m,$$
    which is strictly nonzero because $\eta \neq 1$ and $\left|\sum_{m=1}^{k-1-q} \varepsilon^{2m+q-1} (\eta^p)^m\right| \ge \frac{7}{8} \varepsilon^{q+1} > 0$.

Since $([\delta] \times [n]) \setminus Z^{(p)}$ is finite, for all sufficiently small $\beta > 0$ we have $Z_+(\mathbf{w}) = Z^{(p)}$ exactly, so $|Z_+(\mathbf{w})| = \frac{p-1}{p}(\delta - 1)$ and $|Z_{\mathrm{act}}(\mathbf{w})| = 2\frac{p-1}{p}(\delta - 1)$.

**Step 4 (Explicit inequivalent non-vanishing ambiguity).**
Define $f_j := \zeta_p^{j(j-1)/2}$ and $g_j := \zeta_p^{j(j+1)/2} = \zeta_p^j f_j$ for $j \in [n]$. Because $p$ is odd, $p \mid \frac{p(p \pm 1)}{2}$, so both are $p$-periodic and well-defined on $\mathbb{Z}_n$ (since $p \mid n$). Clearly $\mathbf{f}, \mathbf{g} \in (\mathbb{C}^\times)^n$ and $\mathbf{g} \not\sim \mathbf{f}$ (as $g_j / f_j = \zeta_p^j$ is non-constant). For every $\xi \in \mathbb{Z}_n$:
$$f_j \overline{f_{j - \xi}} = \zeta_p^{\xi j - \xi(\xi+1)/2}, \qquad g_j \overline{g_{j - \xi}} = \zeta_p^\xi \, f_j \overline{f_{j - \xi}}.$$
- If $p \mid \xi$: $\zeta_p^\xi = 1$, so $\mathbf{g} \circ S_\xi \overline{\mathbf{g}} = \mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ identically.
- If $p \nmid \xi$: both $\mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ and $\mathbf{g} \circ S_\xi \overline{\mathbf{g}}$ are scalar multiples of $j \mapsto \zeta_p^{\xi j} = \omega^{j (\xi n / p)}$, whose DFT vanishes for all $x \neq (\xi n / p) \bmod n$.
Hence $F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x = F[\mathbf{g} \circ S_\xi \overline{\mathbf{g}}]_x$ for all $(\xi, x) \notin Z^{(p)}$ (and all negative lags $-\xi$ by Lemma 1(2)). By Lemma 1(1), $\mathbf{I}(\mathbf{f}) = \mathbf{I}(\mathbf{g})$. This completes the proof of Theorem 1. $\square$

---

### 4.5 Proof of Theorem 2 (Unrestricted Windows on $[n] \times [n]$)

1. **Lower bound:** Let $p = \operatorname{lpf}(n)$ and let $\Gamma_{\mathrm{full}} = \{\xi \in \mathbb{Z}_n : F[\overline{\mathbf{w}} \circ S_\xi \mathbf{w}]_x \neq 0 \;\forall x \in [n]\}$. If uniqueness fails on $(\mathbb{C}^\times)^n$, by Lemma 2 either:
   - $\Gamma_{\mathrm{full}} \subseteq q \mathbb{Z}_n$ for some prime $q \mid n$, forcing $|Z_{\mathrm{all}}(\mathbf{w})| \ge \#\{\xi \in \mathbb{Z}_n : q \nmid \xi\} = \frac{q-1}{q} n \ge \frac{p-1}{p} n$; or
   - $n$ is even ($p = 2$) and $\Gamma_{\mathrm{full}}$ contains only odd lags, forcing $|Z_{\mathrm{all}}(\mathbf{w})| \ge n/2 = \frac{p-1}{p} n$.
   (Note that if $\Gamma_{\mathrm{full}} = \emptyset$, then $|Z_{\mathrm{all}}(\mathbf{w})| \ge n > \frac{p-1}{p} n$.)
2. **Sharpness:** Let $m = n / p$, set $c_0 = \sqrt{2}$ and $c_t = 1$ for $1 \le t \le m - 1$. For $\boldsymbol{\theta} \in \mathbb{T}^n$, define $\widehat{r}_k := c_{k \bmod m} e^{i\theta_k}$ ($k \in [n]$) and $\mathbf{r} := F^{-1} \widehat{\mathbf{r}}$.
   - Set $\mathbf{w} := \mathbf{r}$ if $p = 2$, and $w_j := r_j \zeta_p^{-j(j-1)/2}$ if $p \ge 3$ is odd.
   - Define the target zero set $Z_{\mathrm{all}}^{(p)} := \{(\xi, 0) : \xi \text{ odd}\}$ for $p = 2$, and $Z_{\mathrm{all}}^{(p)} := \{(\xi, (\xi n/p) \bmod n) : \xi \in [n], \; p \nmid \xi\}$ for $p \ge 3$ odd; in both cases $|Z_{\mathrm{all}}^{(p)}| = \frac{p-1}{p} n$.
   - Expanding $\overline{r_j} = \frac{1}{\sqrt{n}}\sum_a \overline{\widehat{r}_a} \omega^{-ja}$ and $r_{j-\xi} = \frac{1}{\sqrt{n}}\sum_b \widehat{r}_b \omega^{(j-\xi)b}$ yields the exact Fourier duality identity:
     $$F[\overline{\mathbf{r}} \circ S_\xi \mathbf{r}]_y = \frac{\omega^{-\xi y}}{\sqrt{n}} \sum_{k=0}^{n-1} \overline{\widehat{r}_k} \widehat{r}_{k+y \bmod n} \, \omega^{-k\xi}.$$
   - For $y = 0$: $\sum_{k=0}^{n-1} |\widehat{r}_k|^2 \omega^{-k\xi} = \left(\sum_{t=0}^{m-1} c_t^2 \omega^{-t\xi}\right)\left(\sum_{s=0}^{p-1} \zeta_p^{-s\xi}\right)$, which equals $0$ iff $p \nmid \xi$, and when $\xi = qp$ equals $p \sum_{t=0}^{m-1} (1 + \delta_{t,0}) \zeta_m^{-tq} = p(m \delta_{q,0} + 1) \neq 0$ for all $q \in [m]$.
   - For $y \not\equiv 0 \pmod n$: the sum $\sum_{k=0}^{n-1} c_{k \bmod m} c_{(k+y) \bmod m} \omega^{-k\xi} e^{i(\theta_{k+y} - \theta_k)}$ is a linear combination of $n$ **distinct** characters $e^{i(\theta_{k+y} - \theta_k)}$ on $\mathbb{T}^n$ with nonzero coefficients (even when $y = n/2$, $\theta_{k+n/2} - \theta_k$ and $\theta_k - \theta_{k+n/2}$ are opposite, hence distinct characters). By linear independence of characters on $\mathbb{T}^n$, this real-analytic trigonometric polynomial is not identically zero.
   - Hence for almost every $\boldsymbol{\theta} \in \mathbb{T}^n$, $Z_{\mathrm{all}}(\mathbf{w}) = Z_{\mathrm{all}}^{(p)}$ has exact size $\frac{p-1}{p} n$.
   - The explicit inequivalent pairs $(\mathbf{f}, \mathbf{g}) = (\mathbf{1}, ((-1)^j))$ for $p = 2$ and $(\zeta_p^{j(j-1)/2}, \zeta_p^{j(j+1)/2})$ for $p \ge 3$ satisfy $\mathbf{I}(\mathbf{f}) = \mathbf{I}(\mathbf{g})$. $\square$

---

### 4.6 Proof of Theorem 3 (Complete Classification for Symmetric Windows & Subspace Completion)

Let $n \ge 4$ be even, $2 \le \delta \le n/2$, and let $\mathbf{w} \in \mathbb{R}^n$ be a generic real symmetric window with $\operatorname{supp}(\mathbf{w}) = [\delta]$, so $Z_+(\mathbf{w}) = \{(\xi, n/2) : \xi \in [\delta], \; \delta - \xi \text{ even}\}$.

#### Case 1: $\delta \ge 3$ odd
Here $\Gamma_{\mathrm{full}} = \{\xi \in [\delta] : \xi \text{ even}\} \supseteq \{0, 2\}$.
- From $\xi = 0 \in \Gamma_{\mathrm{full}}$, $|g_j| = |f_j|$ for all $j \in \mathbb{Z}_n$.
- From $\xi = 2 \in \Gamma_{\mathrm{full}}$, $\gcd(2, n) = 2$ splits $\mathbb{Z}_n$ into even and odd indices, so up to global phase every candidate $\mathbf{g} \in (\mathbb{C}^\times)^n$ matching $\mathbf{f}$ on $\Gamma_{\mathrm{full}}$ has the exact form
  $$g_{2k} = f_{2k}, \qquad g_{2k+1} = e^{i\phi} f_{2k+1} \qquad (\phi \in [0, 2\pi)),$$
  with $\mathbf{g} \not\sim \mathbf{f} \iff e^{i\phi} \neq 1$.
- For any odd $\xi \in [\delta]$, the diagonal $\mathbf{d}^{(\xi)} = \mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ is observed at all frequencies $x \neq n/2$, so $\mathbf{g}$ matches $\mathbf{f}$ on lag $\xi$ iff $\mathbf{g} \circ S_\xi \overline{\mathbf{g}} - \mathbf{f} \circ S_\xi \overline{\mathbf{f}} = c_\xi ((-1)^j)$ for some $c_\xi \in \mathbb{C}$, i.e.,
  $$(e^{-i\phi} - 1) f_{2k} \overline{f_{2k - \xi}} = c_\xi, \qquad (e^{i\phi} - 1) f_{2k+1} \overline{f_{2k+1 - \xi}} = -c_\xi \qquad (\forall k \in [n/2]).$$
  (Check signs under $S_\xi$: for $j = 2k$ even, $j - \xi$ is odd, so $g_{2k}\overline{g_{2k-\xi}} = e^{-i\phi} f_{2k}\overline{f_{2k-\xi}}$; for $j = 2k+1$ odd, $j - \xi$ is even, so $g_{2k+1}\overline{g_{2k+1-\xi}} = e^{i\phi} f_{2k+1}\overline{f_{2k+1-\xi}}$.)
- **Necessity:** Suppose $e^{i\phi} \neq 1$. Applying the above at $\xi = 1$, both $u_k := f_{2k} \overline{f_{2k-1}}$ and $v_k := f_{2k+1} \overline{f_{2k}}$ must be constant across all $k \in [n/2]$: $u_k \equiv u \neq 0$, $v_k \equiv v \neq 0$.
  - Taking moduli: $|f_{2k}| |f_{2k-1}| = |u|$ and $|f_{2k+1}| |f_{2k}| = |v|$, so $|f_{2k+1}|/|f_{2k-1}| = |v|/|u|$. Multiplying over $k \in [n/2]$ gives $(|v|/|u|)^{n/2} = 1 \implies |u| = |v|$, hence $|f_{2k}| \equiv A$ and $|f_{2k+1}| \equiv B$ are constant ($A, B > 0$, $AB = |u| = |v|$).
  - Multiplying consecutive ratios: $f_{2k} \overline{f_{2k-2}} = \frac{u \cdot v}{|f_{2k-1}|^2} = \frac{uv}{B^2}$ is constant, so $f_{2k} = A e^{i(\gamma_0 + \alpha k)}$ and $f_{2k+1} = B e^{i(\gamma_1 + \alpha k)}$ for some $\gamma_0, \gamma_1 \in \mathbb{R}$ and $\alpha \in \frac{4\pi}{n}\mathbb{Z}$ (write $\alpha = \frac{4\pi m}{n}$, $m \in [n/2]$).
  - Eliminating $c_1$ from $(e^{-i\phi} - 1) u = -(e^{i\phi} - 1) v$ gives $(e^{i\phi} - 1)(v - e^{-i\phi} u) = 0$. Since $e^{i\phi} \neq 1$, we obtain the **unique** nontrivial phase $e^{i\phi} = u/v = e^{i(2\gamma_0 - 2\gamma_1 + \alpha)}$, which requires $u \neq v \iff e^{2i(\gamma_1 - \gamma_0)} \neq e^{i\alpha}$.
- **Sufficiency:** Conversely, for any such 2-alternating exponential $\mathbf{f}$ with $e^{2i(\gamma_1 - \gamma_0)} \neq e^{i\alpha}$, setting $e^{i\phi} = u/v \neq 1$ makes $f_{2k} \overline{f_{2k-\xi}} = u e^{i\alpha(\xi-1)/2}$ and $f_{2k+1} \overline{f_{2k+1-\xi}} = v e^{i\alpha(\xi-1)/2}$ constant for **every** odd $\xi \in [\delta]$, so $(e^{-i\phi}-1) f_{2k}\overline{f_{2k-\xi}} + (e^{i\phi}-1) f_{2k+1}\overline{f_{2k+1-\xi}} = 0$ holds simultaneously for all odd $\xi \in [\delta]$, giving $\mathbf{I}(\mathbf{g}) = \mathbf{I}(\mathbf{f})$.
- **Fourier support:** Writing $f_j = \left(c_+ + c_- (-1)^j\right) \omega^{mj}$ where $c_+ = \frac{1}{2}(A e^{i\gamma_0} + B e^{i(\gamma_1 - \alpha/2)})$ and $c_- = \frac{1}{2}(A e^{i\gamma_0} - B e^{i(\gamma_1 - \alpha/2)})$, we have $e^{i(\gamma_1 - \gamma_0 - \alpha/2)} \notin \{\pm 1\}$ (since its square is $e^{2i(\gamma_1-\gamma_0)-i\alpha} \neq 1$), so $A e^{i\gamma_0}$ and $B e^{i(\gamma_1 - \alpha/2)}$ are $\mathbb{R}$-linearly independent; hence $c_+ \neq 0$ and $c_- \neq 0$, i.e. $\operatorname{supp}(F\mathbf{f}) = \{m, m + n/2\}$.
- **Closed-form recovery outside the exceptional locus:** On $\xi = 1$, knowing $\mathbf{d}^{(1)}$ up to $c (-1)^j$ directly reveals all differences $d^{(1)}_{2k} - d^{(1)}_{2k'} = e^{-i\phi}(u_k - u_{k'})$ and $d^{(1)}_{2k+1} - d^{(1)}_{2k'+1} = e^{i\phi}(v_k - v_{k'})$. Whenever $u_k$ or $v_k$ is non-constant, one division recovers $e^{i\phi}$. When both are constant with $u = v$, the known $x = 0$ average $\frac{1}{2}(e^{-i\phi} u + e^{i\phi} u) = u \cos\phi$ equals $u$ uniquely at $e^{i\phi} = 1$.

#### Case 2: $\delta \ge 2$ even
Here $\Gamma_{\mathrm{full}} = \{\xi \in [\delta] : \xi \text{ odd}\} \ni 1$.
- From $\xi = 1 \in \Gamma_{\mathrm{full}}$, all phases of $\mathbf{f}$ are uniquely determined up to global phase, and magnitudes are determined up to a single positive scaling $t > 0$: $g_{2k} = t f_{2k}$, $g_{2k+1} = t^{-1} f_{2k+1}$ ($\mathbf{g} \not\sim \mathbf{f} \iff t \neq 1$).
- For every even $\xi \in [\delta]$, $\mathbf{g} \circ S_\xi \overline{\mathbf{g}} - \mathbf{f} \circ S_\xi \overline{\mathbf{f}} = c_\xi ((-1)^j)$ is equivalent to:
  $$(t^2 - 1) f_{2k} \overline{f_{2k-\xi}} = c_\xi, \qquad (t^{-2} - 1) f_{2k+1} \overline{f_{2k+1-\xi}} = -c_\xi \qquad (\forall k \in [n/2]).$$
- **At $\xi = 0$:** For $t \neq 1$, $|f_{2k}|^2 \equiv A^2$ and $|f_{2k+1}|^2 \equiv B^2$ must be constant, and $(t^2 - 1) A^2 = -(t^{-2} - 1) B^2 \iff (t^2 - 1)(A^2 - t^{-2} B^2) = 0 \iff t^2 = B^2 / A^2$, which requires $A \neq B$ and yields the unique nontrivial ambiguity $g_{2k} = (B/A) f_{2k}$, $g_{2k+1} = (A/B) f_{2k+1}$.
  - If $\delta = 2$, $\xi = 0$ is the only even lag in $[\delta]$, so this condition ($|f_{2k}| \equiv A \neq B \equiv |f_{2k+1}|$) is both necessary and sufficient!
  - If $\delta \ge 4$, lag $\xi = 2 \in [\delta]$ additionally requires $f_{2k}\overline{f_{2k-2}} \equiv u_2$ and $f_{2k+1}\overline{f_{2k-1}} \equiv v_2$ to be constant, with $(B^2/A^2 - 1) u_2 = -(A^2/B^2 - 1) v_2 \iff u_2 / A^2 = v_2 / B^2$. Writing $u_2 / A^2 = v_2 / B^2 = e^{i\alpha}$, periodicity over $k \in [n/2]$ forces $\alpha = \frac{4\pi m}{n}$ ($m \in [n/2]$) and $f_{2k} = A e^{i(\gamma_0 + \alpha k)}$, $f_{2k+1} = B e^{i(\gamma_1 + \alpha k)}$. Conversely, every such signal matches $\mathbf{g}$ on all even lags $\xi \in [\delta]$. Since $|A e^{i\gamma_0}| = A \neq B = |B e^{i(\gamma_1 - \alpha/2)}|$, both Fourier coefficients $c_\pm = \frac{1}{2}(A e^{i\gamma_0} \pm B e^{i(\gamma_1 - \alpha/2)})$ are nonzero, so $\operatorname{supp}(F\mathbf{f}) = \{m, m + n/2\}$.
- **Closed-form recovery outside the exceptional locus:** On $\xi = 0$, $|f_{2k}|^2 - |f_{2k'}|^2 = t^2(|\tilde{f}_{2k}|^2 - |\tilde{f}_{2k'}|^2)$ recovers $t^2$ by one division whenever $|f_{2k}|$ or $|f_{2k+1}|$ is non-constant; if both are constant and $\delta \ge 4$, the same finite-difference check on $\xi = 2$ (and comparison of $u_2/A^2$ vs $v_2/B^2$ via the known $x = 0$ mean on $\xi = 2$) uniquely determines $t = 1$ outside the exceptional locus. $\square$

---

### 4.7 Proof of Theorem 4 (Sharp Band-Limit Criterion — Question 4)

By Perlmutter's Fourier duality identity (which follows directly from expanding $f_j = \frac{1}{\sqrt{n}}\sum_a \widehat{f}_a \omega^{ja}$ and $\overline{f_{j-\xi}} = \frac{1}{\sqrt{n}}\sum_b \overline{\widehat{f}_b} \omega^{-(j-\xi)b}$):
$$F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x = \frac{1}{\sqrt{n}} \sum_{k \in [n]} \widehat{f}_{k + x \bmod n} \overline{\widehat{f}_k} \, \omega^{k \xi}.$$
1. If $\operatorname{supp}(\widehat{\mathbf{f}}) \subseteq \Omega$ and $x \notin (\Omega - \Omega) \bmod n$, then for every $k \in [n]$, at least one of $\widehat{f}_k$ and $\widehat{f}_{k+x}$ is zero, so $F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_x = 0$ identically for all $\xi \in [n]$.
2. In particular, for a generic symmetric window (whose zeros all lie at $x = n/2$), if $\Omega$ contains no antipodal pair $\{m, m + n/2\}$, then $n/2 \notin (\Omega - \Omega) \bmod n$, so $F[\mathbf{f} \circ S_\xi \overline{\mathbf{f}}]_{n/2} = 0$ identically for every $\xi \in [\delta]$. Thus every $\mathbf{f} \circ S_\xi \overline{\mathbf{f}}$ ($\xi \in [\delta]$) is completely determined from the observed coefficients $x \neq n/2$, and since $\delta \ge 2$ implies $\{0, 1\} \subseteq [\delta]$, Lemma 2 guarantees unique recovery of every $\mathbf{f} \in (\mathbb{C}^\times)^n$ with $\operatorname{supp}(F\mathbf{f}) \subseteq \Omega$.
3. For $\Omega = [B] = \{0, 1, \dots, B - 1\}$: $n/2 \notin ([B] - [B]) \bmod n \iff B \le n/2$. At $B = n/2 + 1$, $\{0, n/2\} \subseteq [B]$, and the explicit non-vanishing pairs $(\mathbf{f}, \mathbf{g})$ of Theorem 1(2) (Regimes 1 and 2) both satisfy $\operatorname{supp}(F\mathbf{f}) = \operatorname{supp}(F\mathbf{g}) = \{0, n/2\} \subseteq [n/2 + 1]$ and $\mathbf{I}(\mathbf{f}) = \mathbf{I}(\mathbf{g})$. Hence $B \le n/2$ is exact and sharp for every even $n \ge 4$ and every $2 \le \delta \le n/2$. $\square$

---

## 5. Lean 4 Formalization Blueprint

This entire theorem suite is **Mathlib-ready** (using `ZMod n`, `Fin n → ℂ`, `Complex.exp`, `Nat.gcd`, `Nat.minFac`, and `Polynomial ℝ`):

1. **Core Definitions:**
   - `dft (n : ℕ) (v : ZMod n → ℂ) : ZMod n → ℂ` and `shift (ξ : ZMod n) (v : ZMod n → ℂ) : ZMod n → ℂ`.
   - `stftIntensity (f w : ZMod n → ℂ) (ξ x : ZMod n) : ℝ := Complex.normSq (dft n (fun j => f j * shift x w j) ξ)`.
   - `Z_plus (w : ZMod n → ℂ) (δ : ℕ) : Finset (Fin δ × ZMod n)`.
2. **Lemma 1 (`wdd_identity`, `ambiguity_hermitian_symm`, `top_lag_nonzero`):**
   - Pure finite-sum reindexing (`Finset.sum_comm`, `ZMod` bijection `u ↦ j - u`, geometric sum orthogonality on `ZMod n`).
3. **Lemma 2 (`signed_cayley_uniqueness`):**
   - For `f g : ZMod n → ℂˣ`, define `t j = ‖g j‖ / ‖f j‖` (`s j = Real.log (t j)`) and phase ratio `u j = (g j / ‖g j‖) / (f j / ‖f j‖)`.
   - Use `AddSubgroup.zmultiples` / Bézout identity (`Nat.gcd_eq_gcd_ab`) to prove `h = 1 → ∀ j, u j = u 0`, and character parity on `ZMod n` to prove `(Odd n ∨ ∃ ξ ∈ Γ, Even ξ.val) → ∀ j, s j = 0`.
4. **Theorem 1(1) (`localized_wdd_uniqueness_threshold`):**
   - Elementary counting on `Fin δ`: for any prime `q ∣ Nat.gcd (δ - 1) n`, `#{ξ : Fin δ | ¬ (q ∣ ξ.val)} = (q - 1) * (δ - 1) / q`, plus `2*(δ-1)/3 ≥ δ/2` for `δ ≥ 4`.
5. **Theorem 1(2) (`localized_wdd_sharpness_even`, `localized_wdd_sharpness_odd`):**
   - Even $n$: polynomial non-vanishing on `ℝ^m` (via extracting the explicit nonzero monomial `u_a^2` or `u_a * u_{a+1}`) + explicit ambiguity pairs `(1, i, ...)` and `(2, 1, ...)`.
   - Odd $n$: define `P_tilde_1` and `P_2` explicitly as polynomials in `ℝ[X]`, verify the Blaschke algebraic identity `P_tilde_1(X) * P_tilde_1(X⁻¹) = (X^p - β^p)(X⁻ᵖ - β^p)` in `LaurentPolynomial ℝ`, and use `Filter.Eventually` as `β → 0⁺` for non-vanishing off `Z^(p)`.
6. **Theorems 2, 3, 4:**
   - Theorem 2: Fourier duality identity + linear independence of characters on `AddCircle (2*π)`.
   - Theorems 3 & 4: Direct algebraic classification on `ZMod (n/2)` + Perlmutter's duality sum.

---
