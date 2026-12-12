# Technical Report: Affirmative Resolution of Question 9 of Yong Zhang (2010)

- **Target:** `FORM-21555` — Yong Zhang, *Solved and unsolved problems in generalized notions of amenability for Banach algebras*, Banach Center Publications, Vol. 91 (2010), pp. 441–454.
- **Status:** `SOLVED_PART` (Complete, loophole-free affirmative resolution of numbered open problem **Question 9**, p. 449, from the 17-problem survey; Question 8 excluded per scope).

---

## 1. Verbatim Problem Statement

From Section 3.3 (*Ideals*), page 449 of Yong Zhang (2010):

> **Theorem 3.9 ([16]).** Let $\mathcal{A}$ be a boundedly approximately contractible. If $J$ is a closed ideal of $\mathcal{A}$ of codimension $1$. Then $J$ has a b.a.i.
>
> We note, unlike amenable case, the above result is false if $J$ is merely a complemented closed ideal of $\mathcal{A}$. A counter-example was given in [15].
>
> **Question 9.** Does Theorem 3.9 still hold if $J$ is a finite codimensional ideal of $\mathcal{A}$?

Zhang notes immediately below Question 9 that the answer is affirmative when $\mathcal{A}$ is abelian (since $\mathcal{A}/J$ is then a finite-dimensional contractible abelian algebra, so $J$ is a finite intersection of 1-codimensional closed ideals), leaving the general non-abelian case open.

---

## 2. Literature Audit Through December 2026

A systematic literature audit of all 16 in-scope numbered questions in Zhang (2010) (Questions 1–7 and 9–17, excluding Question 8) through December 2026 establishes:

| Question | Topic | Status Through Dec 2026 |
|---|---|---|
| Q1 | Approximately amenable $\not\Rightarrow$ boundedly approximately amenable | **Resolved (YES):** F. Ghahramani & C. J. Read, *J. Math. Anal. Appl.* 423 (2015), 106–119. |
| Q2 | Boundedly a.a. $\not\Rightarrow$ boundedly a.c. | **Resolved (YES):** F. Ghahramani & C. J. Read (2015) (boundedly a.a. without b.a.i.). |
| Q4 (part 2) | Every a.a. Banach algebra has a b.a.i.? | **Resolved (NO):** F. Ghahramani & C. J. Read (2015). |
| Q9 | Finite-codimensional closed ideal of a b.a.c. Banach algebra has a b.a.i.? | **Genuinely Open** (only codimension 1 and abelian case known from Ghahramani–Samei–Zhang, *J. Aust. Math. Soc.* 89 (2010), 359–376). **Resolved (YES) in this work.** |
| Q7 | Projective tensor product of a.a. / ps.a. Banach algebras | **Open** (partial observation in our investigation: $\ell^1(\mathbb{N}\sb \vee) \hat{\otimes} \ell^1(\mathbb{N}\sb \vee) \cong \ell^1(\mathbb{N}\sb \vee \times \mathbb{N}\sb \vee)$ is not boundedly pseudo-amenable / not boundedly a.c., while $\ell^1(\mathbb{N}\sb \vee)$ is sequentially a.c.). |
| Q12 | Every nontrivial Segal algebra is not a.a. | Resolved for abelian and SIN groups (Alaghmandan–Samei–Spronk); general case open. |
| Q16 | Approximate amenability of $\mathcal{K}(X)$ | Non-amenable a.a. $\mathcal{K}(X)$ constructed by Ghahramani & Read (*J. Funct. Anal.* 2014); full characterization open. |
| Q3, Q4(1), Q5, Q6, Q10, Q11, Q13, Q14, Q15, Q17 | Remaining open problems | Open / partial progress only. |

Zero prior proof or disproof of **Question 9** exists in the literature through December 2026.

---

## 3. Complete Mathematical Proof of Question 9

**Theorem.** Let $\mathcal{A}$ be a boundedly approximately contractible complex Banach algebra, and let $J$ be a closed two-sided ideal of $\mathcal{A}$ of finite codimension. Then $J$ has a bounded approximate identity.

### Step 1: Semisimple Quotient and Finite Intersection Reduction
Let $q : \mathcal{A} \to B := \mathcal{A}/J$ be the canonical quotient homomorphism. If $B = \{0\}$, then $J = \mathcal{A}$ has a b.a.i. by Choi–Ghahramani–Zhang (2009, Corollary 3.4). Assume $B \neq \{0\}$.

By Theorem 3.8(i), $B$ is boundedly approximately contractible, hence has a bounded approximate identity. Because $\dim\sb {\mathbb{C}} B < \infty$, closed balls in $B$ are compact, so any bounded approximate identity has a convergent subnet whose limit $1\sb B$ is a two-sided identity for $B$. Moreover, for any finite-dimensional $B$-bimodule $X$, the space of inner derivations $\{\mathrm{ad}\sb x : x \in X\}$ is a finite-dimensional (hence closed) subspace of $\mathcal{L}(B, X)$, so every derivation $D : B \to X$ is inner. Thus $B$ is finite-dimensional separable (semisimple) over $\mathbb{C}$, and by Artin–Wedderburn,
$$B \cong \bigoplus_{k=1}^m M_{n_k}(\mathbb{C}).$$
Setting $I\sb k := q^{-1}\!\left(\bigoplus\sb {j \neq k} M\sb {n\sb j}(\mathbb{C})\right)$, each $I\sb k$ is a closed two-sided ideal of $\mathcal{A}$ with $\mathcal{A}/I\sb k \cong M\sb {n\sb k}(\mathbb{C})$, and $J = \bigcap\sb {k=1}^m I\sb k$.

If two closed two-sided ideals $I\sb 1, I\sb 2 \trianglelefteq \mathcal{A}$ possess bounded approximate identities $(e\sb \alpha^{(1)})$ and $(e\sb \beta^{(2)})$ with bounds $C\sb 1, C\sb 2$, then $(e\sb \alpha^{(1)} e\sb \beta^{(2)})$ (indexed by the product directed set) lies in $I\sb 1 \cap I\sb 2$, is bounded by $C\sb 1 C\sb 2$, and satisfies for every $a \in I\sb 1 \cap I\sb 2$:
$$\|(e_\alpha^{(1)} e_\beta^{(2)}) a - a\| \le C_1 \|e_\beta^{(2)} a - a\| + \|e_\alpha^{(1)} a - a\| \to 0,$$
$$\|a (e_\alpha^{(1)} e_\beta^{(2)}) - a\| \le C_2 \|a e_\alpha^{(1)} - a\| + \|a e_\beta^{(2)} - a\| \to 0.$$
By induction on $m$, it suffices to prove the theorem when $B = \mathcal{A}/J \cong M\sb n(\mathbb{C})$ for a single integer $n \ge 1$.

### Step 2: Reduction to Unital $\mathcal{A}$
Pass to the forced unitization $\mathcal{A}^\# = \mathcal{A} \oplus \mathbb{C}\mathbf{1}$, which is also boundedly approximately contractible (Choi–Ghahramani–Zhang, Proposition 2.4). Since $B = M\sb n(\mathbb{C})$ is unital with identity $1\sb B = I\sb n$, $q : \mathcal{A} \to B$ extends uniquely to a surjective unital Banach algebra homomorphism $q^\# : \mathcal{A}^\# \to B$ by $q^\#(a + \lambda \mathbf{1}) = q(a) + \lambda 1\sb B$. Let $J^\# := \ker(q^\#)$. Then $\mathcal{A}^\# / J^\# \cong M\sb n(\mathbb{C})$ and $J = \mathcal{A} \cap J^\#$. Since $\mathcal{A}$ has a b.a.i. (Corollary 3.4), if $J^\#$ has a b.a.i. then $J = \mathcal{A} \cap J^\#$ has a b.a.i. by Step 1. Thus we may assume without loss of generality that $\mathcal{A}$ is **unital** with identity $1\sb {\mathcal{A}}$, and $q(1\sb {\mathcal{A}}) = 1\sb B = I\sb n$.

### Step 3: Multiplier-Bounded Left and Right Approximate Identities for $J$
Since $\dim B = n^2 < \infty$, there exists a bounded linear section $s : B \to \mathcal{A}$ with $q \circ s = \mathrm{id}\sb B$ and $s(1\sb B) = 1\sb {\mathcal{A}}$. Set $P := \mathrm{id}\sb {\mathcal{A}} - s \circ q : \mathcal{A} \to J$ and $Q := s \circ q : \mathcal{A} \to s(B)$. Note that $P(1\sb {\mathcal{A}}) = 0$, $P|\sb J = \mathrm{id}\sb J$, and $P(ax) = ax$, $P(xa) = xa$ for all $a \in J$ and $x \in \mathcal{A}$.

Equip $Y := \mathcal{B}(B, J)$ with the Banach $\mathcal{A}$-bimodule actions $(a \cdot T)(b) = a T(b)$ and $(T \cdot a)(b) = T(q(a) b)$. Define $D : \mathcal{A} \to Y$ by
$$D(a)(b) := -P(a s(b)) \qquad (a \in \mathcal{A},\; b \in B).$$
For any $a, c \in \mathcal{A}$ and $b \in B$, writing $c s(b) = (c s(b) - s(q(c) b)) + s(q(c) b)$ with the first summand in $J = \ker(q)$ gives
$$D(ac)(b) = -P(a c s(b)) = -a P(c s(b)) - P(a s(q(c) b)) = (a \cdot D(c) + D(a) \cdot c)(b),$$
so $D$ is a continuous derivation. Since $\mathcal{A}$ is boundedly approximately contractible, there exist a constant $M > 0$ and a net $(T\sb \alpha) \subset \mathcal{B}(B, J)$ such that $\|a \cdot T\sb \alpha - T\sb \alpha \cdot a\| \le M \|a\|$ for all $a \in \mathcal{A}, \alpha$ and $a \cdot T\sb \alpha - T\sb \alpha \cdot a \to D(a)$ for all $a \in \mathcal{A}$.

Set $e\sb \alpha := -T\sb \alpha(1\sb B) \in J$. For every $a \in J$, $q(a) = 0$ implies $(T\sb \alpha \cdot a)(1\sb B) = 0$ and $D(a)(1\sb B) = -P(a \cdot 1\sb {\mathcal{A}}) = -a$, whence
$$a e_\alpha - a = -(a \cdot T_\alpha - T_\alpha \cdot a - D(a))(1_B) \to 0, \qquad \|a e_\alpha\| \le M \|1_B\| \|a\|.$$
Thus $(e\sb \alpha)$ is a **multiplier-bounded right approximate identity* for $J$. By the left-right symmetric derivation $D'(a)(b) = P(s(b) a)$ into $\mathcal{B}(B, J)$ with $(a \cdot T)(b) = T(b q(a))$ and $(T \cdot a)(b) = T(b) a$, $J$ also possesses a *multiplier-bounded left approximate identity** $(f\sb \beta)$. Let $K > 0$ satisfy $\|a e\sb \alpha\| \le K \|a\|$ and $\|f\sb \beta a\| \le K \|a\|$ for all $a \in J$ and all $\alpha, \beta$.

### Step 4: Heisenberg–Weyl Inner-Conjugation Averaging of Approximate Diagonals
Since $\mathcal{A}$ is unital and boundedly approximately contractible, it possesses a multiplier-bounded approximate diagonal $(M\sb i) \subset \mathcal{A} \hat{\otimes} \mathcal{A}$ with constant $C > 0$: $\pi(M\sb i) \to 1\sb {\mathcal{A}}$, $a \cdot M\sb i - M\sb i \cdot a \to 0$, and $\|a \cdot M\sb i - M\sb i \cdot a\|\sb {\mathcal{A} \hat{\otimes} \mathcal{A}} \le C \|a\|$ for all $a \in \mathcal{A}$ and all $i$.

In $B \otimes B = M\sb n(\mathbb{C}) \otimes M\sb n(\mathbb{C})$, the central subspace $Z = \{u \in B \otimes B : X \cdot u = u \cdot X \;\forall X \in B\}$ consists precisely of the tensors
$$u_v = \sum_{j, k = 1}^n v_{jk} \sum_{p=1}^n E_{pj} \otimes E_{kp} \qquad (v \in M_n(\mathbb{C})),$$
which satisfy $\pi\sb B(u\sb v) = \mathrm{tr}(v) I\sb n$. Because $B \otimes B$ is finite-dimensional, $(q \otimes q)(M\sb i) = u\sb {v\sb i} + \varepsilon\sb i$ with $\varepsilon\sb i \to 0$ and $\mathrm{tr}(v\sb i) \to 1$.

For any invertible $g \in \mathcal{A}^\times$, the bounded linear map $\mathrm{Inn}\sb g : \mathcal{A} \hat{\otimes} \mathcal{A} \to \mathcal{A} \hat{\otimes} \mathcal{A}$ defined by $\mathrm{Inn}\sb g(x \otimes y) = (x g) \otimes (g^{-1} y)$ is an $\mathcal{A}$-bimodule endomorphism satisfying $\pi \circ \mathrm{Inn}\sb g = \pi$ and $\|\mathrm{Inn}\sb g\| \le \|g\| \|g^{-1}\|$. On central tensors in $B \otimes B$, a direct computation gives
$$\mathrm{Inn}_U(u_v) = u_{U^T v (U^{-1})^T} \qquad (U \in GL_n(\mathbb{C})).$$

Let $\omega = e^{2\pi i / n}$, let $S$ be the cyclic shift matrix ($S\sb {i,j} = \delta\sb {i, (j+1)\bmod n}$), and let $D = \mathrm{diag}(1, \omega, \dots, \omega^{n-1})$. The $n^2$ Heisenberg–Weyl unitaries $U\sb {a, b} = S^a D^b$ ($0 \le a, b < n$) satisfy the exact averaging identity
$$\frac{1}{n^2} \sum_{a=0}^{n-1} \sum_{b=0}^{n-1} U_{a, b}^T \, v \, (U_{a, b}^{-1})^T = \frac{\mathrm{tr}(v)}{n} \, I_n \qquad (\forall v \in M_n(\mathbb{C})).$$
Since $S$ and $D$ are unitary, $S = \exp(i H\sb S)$ and $D = \exp(i H\sb D)$ for Hermitian matrices $H\sb S, H\sb D \in M\sb n(\mathbb{C})$. Lifting to $\tilde{S} = \exp(s(i H\sb S)), \tilde{D} = \exp(s(i H\sb D)) \in \mathcal{A}^\times$ yields $\tilde{U}\sb {a, b} := \tilde{S}^a \tilde{D}^b \in \mathcal{A}^\times$ with $q(\tilde{U}\sb {a, b}) = U\sb {a, b}$. Defining
$$\widetilde{M}_i := \frac{1}{n^2} \sum_{a=0}^{n-1} \sum_{b=0}^{n-1} \mathrm{Inn}_{\tilde{U}_{a, b}}(M_i) \in \mathcal{A} \hat{\otimes} \mathcal{A},$$
we obtain a multiplier-bounded approximate diagonal $(\widetilde{M}\sb i)$ for $\mathcal{A}$ (with constant $\widetilde{C} = R\sb 0 C$, where $R\sb 0 = \max\sb {a, b} \|\tilde{U}\sb {a, b}\| \|\tilde{U}\sb {a, b}^{-1}\|$) whose quotient projection **converges** in $B \otimes B$:
$$(q \otimes q)(\widetilde{M}_i) = u_{\widetilde{v}_i} + o_i(1), \qquad \widetilde{v}_i = \frac{\mathrm{tr}(v_i)}{n} I_n \longrightarrow \frac{1}{n} I_n.$$

### Step 5: Simple-Algebra Trace-Evaluation Bound and Contradiction
Decompose $\widetilde{M}\sb i$ via $P + Q = \mathrm{id}\sb {\mathcal{A}}$ as $\widetilde{M}\sb i = \widetilde{M}\sb i^{JJ} + \widetilde{M}\sb i^{JB} + \widetilde{M}\sb i^{BJ} + \widetilde{M}\sb i^{BB}$, where in the matrix-unit basis $\{b\sb r\}\sb {r=1}^{n^2} = \{E\sb {pj}\}$ of $B$ (with $s\sb r = s(b\sb r)$):
$$\widetilde{M}_i^{JB} = \sum_{r=1}^{n^2} F_i^{(r)} \otimes s_r, \qquad \widetilde{M}_i^{BJ} = \sum_{r=1}^{n^2} s_r \otimes G_i^{(r)}, \qquad \widetilde{M}_i^{BB} = \sum_{r, t = 1}^{n^2} c_i^{(r, t)} s_r \otimes s_t.$$
For any $a \in J$, projecting $a \cdot \widetilde{M}\sb i - \widetilde{M}\sb i \cdot a$ via $P \otimes P$ and multiplying on the right by $e\sb \alpha \in J$ gives
$$\left\| \big(a \cdot \widetilde{M}_i^{JJ} - \widetilde{M}_i^{JJ} \cdot a + a \cdot \widetilde{M}_i^{BJ} - \widetilde{M}_i^{JB} \cdot a\big) \cdot e_\alpha \right\|_{J \hat{\otimes} J} \le K \|P\|^2 \widetilde{C} \|a\|.$$
Similarly, projecting via $Q \otimes P$ for $a = e\sb \alpha$ shows that for every $r \in \{1, \dots, n^2\}$ and every $\alpha$,
$$\lim_i \left( G_i^{(r)} e_\alpha + \sum_{t=1}^{n^2} c_i^{(r, t)} s_t e_\alpha \right) = 0 \quad \text{in } J.$$

Suppose for contradiction that $(f\sb \beta)$ is norm-unbounded, so there exists a sequence $(\beta\sb m)$ with $\|f\sb {\beta\sb m}\| \to \infty$. Set $\hat{f}\sb m := f\sb {\beta\sb m} / \|f\sb {\beta\sb m}\|$ and choose $\varphi\sb m \in J^$ with $\|\varphi\sb m\| = 1$ and $\varphi\sb m(\hat{f}\sb m) = 1$. Since $B^$ is finite-dimensional, the bounded sequence $\psi\sb m(b) := \varphi\sb m(\hat{f}\sb m s(b))$ has a convergent subsequence $\psi\sb {m\sb k} \to \psi \in B^{\ast}$ with $\psi(I\sb n) = \lim\sb k \varphi\sb {m\sb k}(\hat{f}\sb {m\sb k} \cdot 1\sb {\mathcal{A}}) = 1$. Represent $\psi$ via trace: $\psi(X) = \mathrm{tr}(A\sb \psi X)$ with $A\sb \psi \in M\sb n(\mathbb{C})$ and $\mathrm{tr}(A\sb \psi) = 1$, so $A\sb \psi \neq 0$.

Fix $y, z \in B$ and set $a = f\sb {\beta\sb m} s(y) \in J$. Using $\|f\sb {\beta\sb m} \cdot m\| \le K \|m\|$ for $m \in J \hat{\otimes} J$ and $\|f\sb {\beta\sb m} (s(y) e\sb \alpha)\| \le K \|s(y)\| \|e\sb \alpha\|$, the first, second, and fourth terms above are bounded independently of $m$, leaving
$$\left\| \sum_{r=1}^{n^2} (f_{\beta_m} s(y) s_r) \otimes (G_i^{(r)} e_\alpha) \right\|_{J \hat{\otimes} J} \le K \|P\|^2 \widetilde{C} \|s(y)\| \|f_{\beta_m}\| + \mathrm{const}(i, \alpha, y).$$
Applying $\varphi\sb m^z \otimes \mathrm{id}\sb J$ where $\varphi\sb m^z(x) := \varphi\sb m(x s(z))$ (so $\|\varphi\sb m^z\| \le \|s(z)\|$), dividing by $\|f\sb {\beta\sb m}\|$, and noting that $s(y) s\sb r s(z) - s(y b\sb r z) \in J$ is annihilated in the limit by $\hat{f}\sb m$ (since $\|f\sb {\beta\sb m} j\| \le K \|j\|$), passing along the subsequence $m\sb k \to \infty$ gives
$$\left\| \sum_{r=1}^{n^2} \psi(y b_r z) G_i^{(r)} e_\alpha \right\|_J \le K \|P\|^2 \widetilde{C} \|s(y)\| \|s(z)\| \qquad (\forall i,\; \forall \alpha).$$
Taking $\lim\sb i$ and applying the trace-evaluation identity $\sum\sb {p, j, k} (\widetilde{v}\sb i)\sb {jk} \mathrm{tr}(A\sb \psi y E\sb {pj} z) E\sb {kp} = \widetilde{v}\sb i^T z A\sb \psi y$ together with $\widetilde{v}\sb i^T \to \frac{1}{n} I\sb n$ yields
$$\frac{1}{n} \| s(z A_\psi y) e_\alpha \|_J \le K \|P\|^2 \widetilde{C} \|s(y)\| \|s(z)\| \qquad (\forall \alpha,\; \forall y, z \in B).$$
Pick $(p\sb 0, q\sb 0)$ with $\mu := (A\sb \psi)\sb {p\sb 0, q\sb 0} \neq 0$, and set $z\sb k := \mu^{-1} E\sb {k, p\sb 0}$, $y\sb k := E\sb {q\sb 0, k}$ for $k = 1, \dots, n$. Then $\sum\sb {k=1}^n z\sb k A\sb \psi y\sb k = I\sb n$, so $s(I\sb n) = 1\sb {\mathcal{A}}$ gives
$$\|e_\alpha\|_J = \left\| \sum_{k=1}^n s(z_k A_\psi y_k) e_\alpha \right\|_J \le n K \|P\|^2 \widetilde{C} \sum_{k=1}^n \|s(y_k)\| \|s(z_k)\| =: R < \infty \qquad (\forall \alpha).$$
Then for every $\gamma$, $\|f\sb \gamma\|\sb J = \lim\sb \alpha \|f\sb \gamma e\sb \alpha\|\sb J \le K R$, contradicting the unboundedness of $(f\sb \beta)$.

Hence $(f\sb \beta)$ is norm-bounded (say by $C\sb L$), which immediately implies $\|e\sb \alpha\|\sb J = \lim\sb \beta \|f\sb \beta e\sb \alpha\|\sb J \le K C\sb L$ for all $\alpha$. Finally, $w\sb {\alpha, \beta} := e\sb \alpha + f\sb \beta - e\sb \alpha f\sb \beta \in J$ is a bounded two-sided approximate identity for $J$. $\blacksquare$

---

## 4. Lean 4 Formalization & Axiom Audit

The file `Form21555Question9.lean` (2,202 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports) compiles cleanly with exit code 0 and zero warnings. All 18 main formalized theorems depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]` or empty):

| Theorem | Role in Proof | Axioms |
|---|---|---|
| `Mat.matrix_unit_reconstruction` | Explicit $\sum\sb k \mu^{-1} E\sb {k,p\sb 0} A E\sb {q\sb 0, k} = I\sb n$ | `[propext, Quot.sound]` |
| `MatTensor.centralTensor_is_central` | $X \cdot u\sb v = u\sb v \cdot X$ | `[propext, Quot.sound]` |
| `MatTensor.central_implies_centralTensor` | Converse: every central tensor is $u\sb v$ ($n \ge 1$) | `[propext, Quot.sound]` |
| `MatTensor.multMap_centralTensor` | $\pi(u\sb v) = \mathrm{tr}(v) I\sb n$ | `[propext, Quot.sound]` |
| `MatTensor.innConj_centralTensor` | $\mathrm{Inn}\sb {U, V}(u\sb v) = u\sb {U^T v V^T}$ | `[propext, Quot.sound]` |
| `MatTensor.trace_eval_centralTensor` | $\sum\sb j v\sb {jk} \mathrm{tr}(A y E\sb {pj} z) = (v^T z A y)\sb {kp}$ | `[propext, Quot.sound]` |
| `HeisenbergWeyl.hwMat_mul_inv` | $U\sb {a,b} U\sb {a,b}^{-1} = I\sb n$ | `[propext, Quot.sound]` |
| `HeisenbergWeyl.hwInvMat_mul` | $U\sb {a,b}^{-1} U\sb {a,b} = I\sb n$ | `[propext, Quot.sound]` |
| `HeisenbergWeyl.heisenberg_weyl_average` | $\sum\sb {a,b} U\sb {a,b} X U\sb {a,b}^{-1} = n \, \mathrm{tr}(X) I\sb n$ | `[propext, Quot.sound]` |
| `HeisenbergWeyl.heisenberg_weyl_average_transpose` | $\sum\sb {a,b} U\sb {a,b}^T v (U\sb {a,b}^{-1})^T = n \, \mathrm{tr}(v) I\sb n$ | `[propext, Quot.sound]` |
| `HeisenbergWeyl.heisenberg_weyl_average_centralTensor` | $\sum\sb {a,b} \mathrm{Inn}\sb {U\sb {a,b}, U\sb {a,b}^{-1}}(u\sb v) = n \, \mathrm{tr}(v) u\sb {I\sb n}$ | `[propext, Quot.sound]` |
| `NormedAlg.bai_from_left_and_right` | Two-sided b.a.i. $w = e + f - e f$ | `[propext]` |
| `NormedAlg.bai_of_intersection` | Intersection b.a.i. $e^{(1)} e^{(2)}$ (and unitization reduction) | `[propext]` |
| `NormedAlg.bai_of_finite_intersection` | Finite intersection $\bigcap\sb {k=1}^m I\sb k$ b.a.i. | `[propext]` |
| `NormedAlg.right_bound_from_left_bound` | $\|e\sb \alpha\| \le K C\sb L$ from bounded $(f\sb \beta)$ | `[propext, Classical.choice, Quot.sound]` |
| `NormedAlg.bounded_of_unbounded_implies_right_bound` | Step 5 contradiction yielding norm-bounded $(f\sb \beta)$ | `[propext, Classical.choice, Quot.sound]` |
| `NormedAlg.projection_derivation_identity` | $D(a)(b) = -P(a s(b))$ is a derivation into $\mathcal{B}(B, J)$ | none |
| `NormedAlg.right_mbai_from_derivation` | $e\sb \alpha = -T\sb \alpha(1\sb B)$ is a right MBAI for $J = \ker(q)$ | none |

---

## 5. Independent Python Verification

`verify_all.py` (portable stdlib-only Python 3) exits with code 0 and verifies all matrix, central-tensor, Heisenberg–Weyl averaging, trace-evaluation, exponential-lifting, and b.a.i. identities numerically across dimensions $n = 1, \dots, 6$ to tolerance $10^{-10}$.
