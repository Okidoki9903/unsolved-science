# Unconditional Disproof of Peeva–Stillman Problem 6.4 (`FORM-20069`)

## 1. Problem Identification & Scope

- **Catalog ID:** `FORM-20069` (*Mathematics — Algebra*). Because `FORM-20069` indexes the survey as a whole, this submission explicitly resolves **Problem 6.4** of the survey (Section 6, p. 9; other open problems in the survey are left unaddressed).
- **Primary Source:** Irena Peeva and Mike Stillman, *"Open Problems on Syzygies and Hilbert Functions"*, *Journal of Commutative Algebra* **1** (2009), no. 1, 159–195 (`DOI: 10.1216/JCA-2009-1-1-159`; author preprint `finiteRes.pdf`, August 2008, `https://pi.math.cornell.edu/~irena/papers/finiteRes.pdf`).
- **Companion Source `[PS]` Cited in Problem 6.4:** Irena Peeva and Mike Stillman, *"Toric Hilbert schemes"*, *Duke Mathematical Journal* **111** (2002), no. 3, 419–449 (`DOI: 10.1215/S0012-7094-02-11132-6`).

### Verbatim Statement (Section 6, p. 9)

> **Problem 6.4. (Peeva-Stillman) [PS]** Let $P$ be a projective toric ideal. Is it true that $S/P$ has the smallest Betti numbers among all ideals with the same multigraded Hilbert function as $P$?

### Prior-Art Context

On the **coherent component** of the toric Hilbert scheme $\mathcal{H}_A$, every ideal is a flat degeneration of the toric ideal $I_A$ (or lies in the closure of its torus orbit), so $I_A$ minimizes all multigraded Betti numbers across the coherent component by upper semicontinuity (Peeva–Stillman, *Duke Math. J.* 2002). Non-coherent components and disconnected toric Hilbert schemes were subsequently studied by Maclagan–Thomas (`arXiv:math/9912014`, `arXiv:math/0010130`), Santos (`arXiv:math/0204044`, 50 points in dimension 5), Maclagan–Smith (`arXiv:math/0603703`), and Birkner (`arXiv:1009.4321`), and Sturmfels (*Gröbner Bases and Convex Polytopes*, Ch. 10) established that the Stanley–Reisner ideal of a unimodular triangulation of a normal configuration $A$ is $A$-graded. To our knowledge, no prior work resolved Problem 6.4 by comparing the Betti numbers of a non-coherent $A$-graded ideal against $I_A$.

We resolve Problem 6.4 **unconditionally in the negative** over **every** field $k$ of arbitrary characteristic, simultaneously for total Betti numbers $b_i^S$, singly-graded Betti numbers $b_{i,d}^S$, and fine multigraded Betti numbers $b_{i,\mathbf{b}}^S$, with a projective, normal, arithmetically Cohen–Macaulay toric ideal $P$ and a square-free monomial $A$-graded ideal $M$ (which is also Cohen–Macaulay by Auslander–Buchsbaum since $\mathrm{pdim}_S(S/M) = 4 = 8 - \dim(S/M)$).

---

## 2. Main Theorems

### Theorem 1 (8-Variable Projective Normal Cohen–Macaulay Counterexample)
Let $S = k[x_1, x_2, x_3, y_1, y_2, y_3, q, r]$ over **any** field $k$, graded by the $4 \times 8$ integer matrix
$$A_8 = \begin{pmatrix} 3 & 0 & 0 & 3 & 0 & 0 & 1 & 1 \\ 0 & 3 & 0 & 0 & 3 & 0 & 1 & 1 \\ 0 & 0 & 3 & 0 & 0 & 3 & 1 & 1 \\ 0 & 0 & 0 & 1 & 1 & 1 & 0 & 1 \end{pmatrix}$$
(columns ordered $(x_1, x_2, x_3, y_1, y_2, y_3, q, r)$), whose columns lie on the hyperplane $b_1 + b_2 + b_3 = 3$. Let $P = I_{A_8} \subset S$ be the associated **projective toric ideal** (defining the irreducible, normal, arithmetically Cohen–Macaulay projective toric 3-fold $V(P) \cong V(x_1 x_2 x_3 - q^3) \times \mathbb{P}^1 \subset \mathbb{P}^7$ of degree $9$), and let
$$M = \langle x_1 y_2,\; x_2 y_3,\; x_3 y_1,\; y_1 q,\; y_2 q,\; y_3 q,\; x_1 x_2 x_3,\; y_1 y_2 y_3 \rangle \subset S$$
be the square-free monomial ideal of the 3-dimensional Schönhardt-twisted unimodular triangulation $\Delta$ of $(3\Delta_2) \times [0,1]$. Then over **every** field $k$:

1. **(Identical multigraded Hilbert function):** For every $\mathbf{b} \in \mathbb{Z}^4$,
   $$\dim_k (S/M)_{\mathbf{b}} = \dim_k (S/P)_{\mathbf{b}} = \begin{cases} 1 & \text{if } \mathbf{b} \in \mathbb{N} A_8, \\ 0 & \text{otherwise,} \end{cases}$$
   with common singly-graded Hilbert series $H_{S/M}(t) = H_{S/P}(t) = \dfrac{1 + 4t + 4t^2}{(1-t)^4}$.
2. **(Characteristic-independent exact Betti tables):** Both $S/M$ and $S/P$ are Cohen–Macaulay of dimension $4$, regularity $2$, and projective dimension $4$, with exact total Betti numbers
   $$b^S(S/M) = (1,\; \mathbf{8},\; \mathbf{16},\; \mathbf{13},\; 4) \qquad\text{versus}\qquad b^S(S/P) = (1,\; \mathbf{10},\; \mathbf{20},\; \mathbf{15},\; 4),$$
   so $b_i^S(S/M) < b_i^S(S/P)$ strictly for every $i \in \{1, 2, 3\}$ (total Betti sum $42 < 50$).
3. **(Fine $\mathbb{Z}^4$-multigraded domination):** For every $(i, \mathbf{b}) \in \mathbb{N} \times \mathbb{Z}^4$,
   $$b_{i, \mathbf{b}}^S(S/M) \le b_{i, \mathbf{b}}^S(S/P),$$
   with strict inequality $0 < 1$ in **exactly 8** multigraded slots:
   $$(i, \mathbf{b}) \in \big(\{1, 2\} \times \{(3,3,3,1),\; (3,3,3,2)\}\big) \;\cup\; \big(\{2, 3\} \times \{(4,4,4,1),\; (4,4,4,2)\}\big).$$

### Corollary 1 (Reducibility of $\mathcal{H}_{A_8}$)
Because upper semicontinuity implies $b_{i,\mathbf{b}}^S(S/P) \le b_{i,\mathbf{b}}^S(S/J)$ for every ideal $J$ on the coherent component of $\mathcal{H}_{A_8}$, the square-free monomial ideal $M \in \mathcal{H}_{A_8}$ lies outside the coherent component (consistent with Sturmfels Lemma 10.14 and Maclagan–Thomas Theorem 2.2 for non-regular unimodular triangulations). Hence $\mathcal{H}_{A_8}$ is reducible.

### Theorem 2 (Two Explicit Infinite Families)
1. **(Family 1 — Normal Cohen–Macaulay $r$-fold projective joins $A_8^{\oplus r}$, $r \ge 1$):**
   Let $S^{(r)} = S^{\otimes_k r}$ ($8r$ variables), $A_8^{\oplus r} = \mathrm{diag}(A_8, \dots, A_8) \in \mathbb{Z}^{4r \times 8r}$, $P^{(r)} = I_{A_8^{\oplus r}}$, and $M^{(r)} = M_8^{(1)} + \dots + M_8^{(r)} \subset S^{(r)}$. Then $P^{(r)}$ is a projective, normal, Cohen–Macaulay toric ideal, $M^{(r)}$ is a square-free Cohen–Macaulay $A_8^{\oplus r}$-graded monomial ideal, and over **every** field $k$:
   - $b_{i, \mathbf{b}}^{S^{(r)}}(S^{(r)}/M^{(r)}) \le b_{i, \mathbf{b}}^{S^{(r)}}(S^{(r)}/P^{(r)})$ for all $(i, \mathbf{b}) \in \mathbb{N} \times \mathbb{Z}^{4r}$,
   - $b_i^{S^{(r)}}(S^{(r)}/M^{(r)}) < b_i^{S^{(r)}}(S^{(r)}/P^{(r)})$ strictly for all $1 \le i \le 4r - 1$,
   - minimal generator deficit $b_1(S^{(r)}/P^{(r)}) - b_1(S^{(r)}/M^{(r)}) = 2r \to \infty$,
   - total Betti sum ratio $\dfrac{\sum_i b_i(S^{(r)}/P^{(r)})}{\sum_i b_i(S^{(r)}/M^{(r)})} = \left(\dfrac{25}{21}\right)^r \to \infty$.

2. **(Family 2 — Irreducible fixed-dimension height-$h$ prisms $A^{(h)}$, $h \ge 1$):**
   In $S^{(h)} = k[x_1,x_2,x_3,y_1,y_2,y_3,u_0,u_1,\dots,u_h]$ ($7+h$ variables), define the rank-$4$ matrix $A^{(h)}$ via $x_i \mapsto t_i^3$, $y_i \mapsto t_i^3 s^h$ ($i=1,2,3$), $u_j \mapsto t_1 t_2 t_3 s^j$ ($0 \le j \le h$). Then $P^{(h)} = I_{A^{(h)}}$ defines an irreducible projective toric 3-fold in $\mathbb{P}^{h+6}$ of codimension $h+3$ (normal for $h=1$, non-normal for $h \ge 2$). Setting
   $$M^{(h)} = M_8(x, y, u_0, u_h) + (u_1, \dots, u_{h-1})^2 \subset S^{(h)},$$
   for **every** $h \ge 1$ and **every** field $k$, $\mathrm{Hilb}_{S^{(h)}/M^{(h)}}(\mathbf{b}) = \mathrm{Hilb}_{S^{(h)}/P^{(h)}}(\mathbf{b})$ for all $\mathbf{b} \in \mathbb{Z}^4$ and $b_1^{S^{(h)}}(S^{(h)}/M^{(h)}) = 8 + \binom{h}{2} < 10 + \binom{h}{2} = b_1^{S^{(h)}}(S^{(h)}/P^{(h)})$. (For $h=2$, exact $\mathbb{Z}$-SNF gives $b(S^{(2)}/M^{(2)}) = (1, 9, 24, 29, 17, 4) < (1, 11, 30, 35, 19, 4) = b(S^{(2)}/P^{(2)})$ over every field $k$.)

---

## 3. Proof of Theorem 1(a): Exact Multigraded Hilbert Function Bijection

### 3.1 Geometry, Lattice, and Non-Coherence
The toric ideal $P = I_{A_8}$ is the kernel of $\varphi: S \to k[t_1, t_2, t_3, s]$ sending
$$\varphi(x_i) = t_i^3, \quad \varphi(y_i) = t_i^3 s \quad (i = 1, 2, 3), \qquad \varphi(q) = t_1 t_2 t_3, \quad \varphi(r) = t_1 t_2 t_3 s.$$
Since $\deg_t(\varphi(v)) = 3$ for every variable $v$, $P$ is homogeneous in the standard grading $\deg(v) = 1$ (projective). Equivalently, $V(P) \subset \mathbb{P}^7$ is the Segre embedding of $V(x_1 x_2 x_3 - q^3) \times \mathbb{P}^1$.

The four columns $B = (A_8(q), A_8(x_1), A_8(x_2), A_8(r))$ form a $\mathbb{Z}$-basis of $\mathbb{Z} A_8$ ($|\det B| = 9$); in coordinates relative to $B$,
$$q = (1,0,0,0),\; x_1 = (0,1,0,0),\; x_2 = (0,0,1,0),\; r = (0,0,0,1),$$
$$x_3 = (3,-1,-1,0),\; y_1 = (-1,1,0,1),\; y_2 = (-1,0,1,1),\; y_3 = (2,-1,-1,1).$$
The Stanley–Reisner complex $\Delta$ of $M$ is the cone with apex $r$ over the 9 boundary triangles obtained by starring the bottom triangle at $q$ and inserting the cyclic (Schönhardt-twisted) diagonals $\{y_1, x_2\}, \{y_2, x_3\}, \{y_3, x_1\}$ on the three vertical rectangular faces of the prism. Its 9 facets are (indices mod $3$):
$$\{x_i, x_{i+1}, q, r\}, \qquad \{y_i, x_i, x_{i+1}, r\}, \qquad \{y_i, y_{i+1}, x_{i+1}, r\} \qquad (i \in \mathbb{Z}/3\mathbb{Z}).$$
In the $\mathbb{Z}$-basis $B$, every facet has $4 \times 4$ determinant $\pm 1$, so $\Delta$ is a unimodular triangulation of $(3\Delta_2) \times [0,1]$ (whose Stanley–Reisner ideal is $A_8$-graded by Sturmfels, *Gröbner Bases and Convex Polytopes*, Ch. 10; we also give an elementary self-contained bijection below).

**Non-coherence of $M$:** Suppose $M = \mathrm{in}_\omega(P)$ for some weight vector $\omega \in \mathbb{R}^8$. Since $f_1 = x_1 y_2 - x_2 y_1$, $f_2 = x_2 y_3 - x_3 y_2$, and $f_3 = x_3 y_1 - x_1 y_3$ lie in $P$ while $x_1 y_2, x_2 y_3, x_3 y_1 \in M$ and $x_2 y_1, x_3 y_2, x_1 y_3 \notin M$, each initial form $\mathrm{in}_\omega(f_i)$ must be the single monomial $x_i y_{i+1}$, forcing the three strict inequalities
$$\omega(x_1)+\omega(y_2) > \omega(x_2)+\omega(y_1), \quad \omega(x_2)+\omega(y_3) > \omega(x_3)+\omega(y_2), \quad \omega(x_3)+\omega(y_1) > \omega(x_1)+\omega(y_3).$$
Summing gives $0 > 0$, a contradiction. Thus $M$ is not an initial ideal of $P$.

### 3.2 Exact Semigroup Characterization and Elementary Bijection
Define
$$\mathcal{S} := \Big\{ (b_1, b_2, b_3, b_4) \in \mathbb{Z}_{\ge 0}^4 \;\Big|\; b_1 \equiv b_2 \equiv b_3 \pmod 3,\quad b_4 \le \frac{b_1 + b_2 + b_3}{3} \Big\}.$$

**Proposition 3.1.**
1. $\mathbb{N} A_8 = \mathcal{S} = \mathbb{Z} A_8 \cap \mathbb{R}_{\ge 0} A_8$ (so $\mathbb{N} A_8$ is normal).
2. For every $\mathbf{b} \in \mathcal{S}$, there is a **unique** monomial $m(\mathbf{b}) \in S \setminus M$ with $A_8$-degree $\mathbf{b}$. Hence $\dim_k (S/M)_{\mathbf{b}} = \dim_k (S/P)_{\mathbf{b}} \in \{0, 1\}$ for all $\mathbf{b} \in \mathbb{Z}^4$.

*Proof.* Every column of $A_8$ satisfies $b_i \ge 0$, $b_1 \equiv b_2 \equiv b_3 \pmod 3$, and $3 b_4 \le b_1 + b_2 + b_3$, so $\mathbb{N} A_8 \subseteq \mathbb{Z} A_8 \cap \mathbb{R}_{\ge 0} A_8 \subseteq \mathcal{S}$. It suffices to show that for every $\mathbf{b} \in \mathcal{S}$ there exists a unique monomial $m = x_1^{a_1} x_2^{a_2} x_3^{a_3} y_1^{d_1} y_2^{d_2} y_3^{d_3} q^u r^v \notin M$ of $A_8$-degree $\mathbf{b}$.

Set $m_{\min} := \min(b_1, b_2, b_3) \ge 0$ and $c_i := (b_i - m_{\min})/3 \in \mathbb{Z}_{\ge 0}$ ($i=1,2,3$), so $\min(c_1, c_2, c_3) = 0$ and $c_1 + c_2 + c_3 + m_{\min} = (b_1 + b_2 + b_3)/3 \ge b_4$.

- **Existence:**
  - *Case 1 ($b_4 \le m_{\min}$):* Take $m(\mathbf{b}) := x_1^{c_1} x_2^{c_2} x_3^{c_3} q^{m_{\min} - b_4} r^{b_4}$, which has $A_8$-degree $\mathbf{b}$ and lies outside $M$ (no $y_i$ appears and $\min_i c_i = 0$).
  - *Case 2 ($b_4 > m_{\min}$):* Set $v := m_{\min}$, $u := 0$, and $s := b_4 - m_{\min} \in [1, c_1 + c_2 + c_3]$. Since at least one $c_i > 0$ and at least one $c_j = 0$, there is a unique cyclic index $k \in \mathbb{Z}/3\mathbb{Z}$ with $c_{k+2} = 0$ and $c_k > 0$. Set
    $$d_k := \min(c_k, s), \quad a_k := c_k - d_k, \quad d_{k+1} := s - d_k, \quad a_{k+1} := c_{k+1} - d_{k+1}, \quad a_{k+2} = d_{k+2} = 0.$$
    Then all exponents are non-negative integers, $m(\mathbf{b}) = x_k^{a_k} x_{k+1}^{a_{k+1}} y_k^{d_k} y_{k+1}^{d_{k+1}} r^{m_{\min}}$ has $A_8$-degree $\mathbf{b}$, and $m(\mathbf{b}) \notin M$ because $u = 0$, $a_{k+2} = d_{k+2} = 0$, and $a_k d_{k+1} = 0$.
- **Uniqueness:** Let $m \notin M$ have $A_8$-degree $\mathbf{b}$, so $3(a_i + d_i) + (u + v) = b_i$ ($i=1,2,3$) and $d_1 + d_2 + d_3 + v = b_4$.
  1. We must have $\min_i (a_i + d_i) = 0$: otherwise pick $z_i \in \{x, y\}$ occurring in $m$ with subscript $i$; $(x,x,x)$ gives $x_1 x_2 x_3 \mid m$, $(y,y,y)$ gives $y_1 y_2 y_3 \mid m$, and any other cyclic triple contains an adjacent $(x, y)$ transition giving $x_i y_{i+1} \mid m$.
  2. Hence $u + v = m_{\min}$ and $a_i + d_i = c_i$ ($i=1,2,3$).
  3. Since $y_i q \in M$, we cannot have both $u > 0$ and $s := d_1 + d_2 + d_3 > 0$. From $u + v = m_{\min}$, $s + v = b_4$, and $u s = 0$, we obtain $v = \min(m_{\min}, b_4)$, $u = m_{\min} - v$, and $s = b_4 - v$.
  4. If $b_4 \le m_{\min}$, then $s = 0$ forces Case 1. If $b_4 > m_{\min}$, then $s \ge 1$, $u = 0$, $a_{k+2} = d_{k+2} = 0$, $d_{k+1} = s - d_k$, and $a_k = c_k - d_k$; then $x_k y_{k+1} \in M$ forces $(c_k - d_k)(s - d_k) = 0$, which with $0 \le d_k \le \min(c_k, s)$ forces $d_k = \min(c_k, s)$, matching Case 2. $\square$

### 3.3 Common Singly-Graded Hilbert Series
$\Delta$ is pure 3-dimensional with $f$-vector $(1, 8, 22, 24, 9)$, hence $h(\Delta) = (1, 4, 4, 0, 0)$ and
$$H_{S/P}(t) = H_{S/M}(t) = \frac{1 + 4t + 4t^2}{(1-t)^4},$$
giving $\dim(S/P) = \dim(S/M) = 4$ and $\deg V(P) = 9$.

---

## 4. Proof of Theorem 1(b): Exact Gröbner Basis & Upper Semicontinuity

Fix $\omega = (14, 13, 12, 5, 6, 7, 11, 1) \in \mathbb{Z}_{>0}^8$ on $(x_1, x_2, x_3, y_1, y_2, y_3, q, r)$ and the 10 binomials in $P$:

| # | Binomial $g_j \in P$ | $\omega(\text{LT})$ | $\omega(\text{TT})$ | Leading term $\mathrm{in}_\omega(g_j)$ | $A_8$-multidegree |
|---|---|---|---|---|---|
| 1 | $x_1 y_2 - x_2 y_1$ | $20$ | $18$ | $x_1 y_2$ | $(3,3,0,1)$ |
| 2 | $x_1 y_3 - x_3 y_1$ | $21$ | $17$ | $x_1 y_3$ | $(3,0,3,1)$ |
| 3 | $x_2 y_3 - x_3 y_2$ | $20$ | $18$ | $x_2 y_3$ | $(0,3,3,1)$ |
| 4 | $y_1 q - x_1 r$ | $16$ | $15$ | $y_1 q$ | $(4,1,1,1)$ |
| 5 | $y_2 q - x_2 r$ | $17$ | $14$ | $y_2 q$ | $(1,4,1,1)$ |
| 6 | $y_3 q - x_3 r$ | $18$ | $13$ | $y_3 q$ | $(1,1,4,1)$ |
| 7 | $x_1 x_2 x_3 - q^3$ | $39$ | $33$ | $x_1 x_2 x_3$ | $(3,3,3,0)$ |
| 8 | $y_1 y_2 y_3 - r^3$ | $18$ | $3$ | $y_1 y_2 y_3$ | $(3,3,3,3)$ |
| 9 | $x_2 x_3 y_1 - q^2 r$ | $30$ | $23$ | $x_2 x_3 y_1$ | $(3,3,3,1)$ |
| 10 | $x_3 y_1 y_2 - q r^2$ | $23$ | $13$ | $x_3 y_1 y_2$ | $(3,3,3,2)$ |

Let $M_{\mathrm{reg}} := \langle x_1 y_2, x_1 y_3, x_2 y_3, y_1 q, y_2 q, y_3 q, x_1 x_2 x_3, y_1 y_2 y_3, x_2 x_3 y_1, x_3 y_1 y_2 \rangle$.

**Proposition 4.1.** Over **every** field $k$, $M_{\mathrm{reg}} = \mathrm{in}_\omega(P)$, and $\{g_1, \dots, g_{10}\}$ is a reduced Gröbner basis of $P$ with respect to $\omega$. Consequently, by upper semicontinuity of multigraded Betti numbers under Gröbner degeneration,
$$b_{i, \mathbf{b}}^S(S/P) \le b_{i, \mathbf{b}}^S(S/M_{\mathrm{reg}}) \qquad \forall (i, \mathbf{b}) \in \mathbb{N} \times \mathbb{Z}^4.$$

*Proof.* Since $g_j \in P$ has strict leading term $\mathrm{in}_\omega(g_j)$, $M_{\mathrm{reg}} \subseteq \mathrm{in}_\omega(P)$, so $\dim_k (S/M_{\mathrm{reg}})_{\mathbf{b}} \ge \dim_k (S/P)_{\mathbf{b}}$. Let $m \notin M_{\mathrm{reg}}$ have $A_8$-degree $\mathbf{b}$.
1. $\min_i (a_i + d_i) = 0$: otherwise pick $z_i \in \{x, y\}$ occurring in $m$ for $i=1,2,3$. All $2^3 = 8$ triples in $\{x,y\}^3$ are forbidden: $(x,x,x)$ by $x_1x_2x_3$; $(y,y,y)$ by $y_1y_2y_3$; $(x,y,*)$ by $x_1y_2$; $(x,*,y)$ by $x_1y_3$; $(*,x,y)$ by $x_2y_3$; $(y,x,x)$ by $x_2x_3y_1$; and $(y,y,x)$ by $x_3y_1y_2$.
2. Thus $u+v = m_{\min}$, $a_i + d_i = c_i$, and $y_i q \in M_{\mathrm{reg}}$ forces $v = \min(m_{\min}, b_4)$, $u = m_{\min}-v$, $s = d_1+d_2+d_3 = b_4 - v$.
3. Because $x_i y_j \in M_{\mathrm{reg}}$ for all $1 \le i < j \le 3$, we cannot have $a_i > 0$ and $d_j > 0$ for any $i < j$, which uniquely fixes $d_1 = \min(c_1, s)$, $d_2 = \min(c_2, s - d_1)$, $d_3 = s - d_1 - d_2$, and $a_i = c_i - d_i$.

Hence $\dim_k (S/M_{\mathrm{reg}})_{\mathbf{b}} = \dim_k (S/P)_{\mathbf{b}}$ for all $\mathbf{b} \in \mathbb{Z}^4$, proving $M_{\mathrm{reg}} = \mathrm{in}_\omega(P)$ (independently confirmed by Buchberger's criterion on all $45$ S-pairs in `verify.py`). Upper semicontinuity under Gröbner degeneration yields $b_{i,\mathbf{b}}^S(S/P) \le b_{i,\mathbf{b}}^S(S/M_{\mathrm{reg}})$. $\square$

---

## 5. Proof of Theorem 1(c): Exact Betti Tables over Every Field $k$

### 5.1 Purely Algebraic & Topological Proof of the Strict Deficits (Zero Computer Needed)
1. **Generator deficit $b_1^S(S/M) = 8 < 10 = b_1^S(S/P)$:**
   - $M$ has 8 minimal generators (6 quadrics, 2 cubics), so $b_1^S(S/M) = 8$.
   - For $P$, Proposition 4.1 gives $b_{1,2}^S(S/P) \le 6$, $b_{1,3}^S(S/P) \le 4$, and $b_{1,d}^S(S/P) = 0$ for $d \ge 4$. Since $g_1, \dots, g_6 \in P_2$ have distinct $A_8$-multidegrees, $b_{1,2}^S(S/P) = 6$ and $P_2 = \langle g_1, \dots, g_6 \rangle_k$.
   - Give $S$ the auxiliary grading $\deg_{xy}(x_i) = \deg_{xy}(y_i) = 1$, $\deg_{xy}(q) = \deg_{xy}(r) = 0$. Every quadric $g_1, \dots, g_6$ is $\deg_{xy}$-homogeneous, so the quadratic subideal $\langle P_2 \rangle \subset P$ is $\deg_{xy}$-homogeneous.
   - In each cubic multidegree $\mathbf{b}_c := (3,3,3,c)$ ($c \in \{0,1,2,3\}$), $g_{7+c}$ is a difference of a monomial of $\deg_{xy} = 3$ and the monomial $q^{3-c} r^c$ of $\deg_{xy} = 0$. Because $P$ is prime it contains no monomials, so no $\deg_{xy}$-homogeneous ideal inside $P$ can contain $g_{7+c}$. Hence $g_{7+c} \notin \langle P_2 \rangle$, forcing $b_{1,\mathbf{b}_c}^S(S/P) = 1$ for all $c \in \{0,1,2,3\}$ and $b_1^S(S/P) = 10 > 8 = b_1^S(S/M)$ over every field $k$.
   - Meanwhile, in $S/M$ at $\mathbf{b}_1 = (3,3,3,1)$ and $\mathbf{b}_2 = (3,3,3,2)$, all three $\deg_{xy}=3$ monomials are already killed by the cyclic quadrics $x_1 y_2, x_2 y_3, x_3 y_1 \in M$, so $b_{1,\mathbf{b}_1}^S(S/M) = b_{1,\mathbf{b}_2}^S(S/M) = 0$.

2. **Exact homotopy type at $\mathbf{b}_1 = (3,3,3,1)$ and $\mathbf{b}_2 = (3,3,3,2)$:**
   By Hochster's formula for affine semigroup rings (Miller–Sturmfels, *Combinatorial Commutative Algebra*, Theorem 9.2), $b_{i,\mathbf{b}}^S(S/P) = \dim_k \widetilde{H}_{i-1}(\Delta_{\mathbf{b}}(P); k)$, where $\Delta_{\mathbf{b}}(P) = \{F \subseteq \{1,\dots,8\} \mid \mathbf{b} - \sum_{j \in F} A_8(j) \in \mathbb{N} A_8\}$. At $\mathbf{b}_1 = (3,3,3,1)$, Proposition 3.1 gives the exact 4 facets $\{q, r\}$, $\{x_1, x_2, y_3\}$, $\{x_1, x_3, y_2\}$, $\{x_2, x_3, y_1\}$, whose union is homotopy equivalent to $S^1 \sqcup \{*\}$ (and symmetrically at $\mathbf{b}_2 = (3,3,3,2)$). Hence $b_{1,\mathbf{b}_c}^S(S/P) = b_{2,\mathbf{b}_c}^S(S/P) = 1$ ($c=1,2$) over every field $k$.

### 5.2 Exhaustive Exact $\mathbb{Z}$-SNF Computation of All Multigraded Betti Numbers
1. **For $S/M$ and $S/M_{\mathrm{reg}}$:** By the finite lcm-lattice theorem (Gasharov–Peeva–Welker, 1999), every nonzero fine $\mathbb{Z}^8$-multigraded Betti number occurs at a least common multiple of a subset of the minimal generators. Computing the exact Smith Normal Form (SNF) over $\mathbb{Z}$ of all Koszul boundary matrices across the entire lcm-lattice (`verify.py`) yields maximum SNF invariant factor $= 1$ everywhere (zero $\mathbb{Z}$-torsion, so identical over every field $k$ by the Universal Coefficient Theorem) and shows $b_{i,d}^S(S/M_{\mathrm{reg}}) = 0$ for all $i \ge 5$ or $d > 6$.
2. **For $S/P$:** By Proposition 4.1, $b_{i,\mathbf{b}}^S(S/P) \le b_{i,\mathbf{b}}^S(S/M_{\mathrm{reg}})$ for all $(i, \mathbf{b})$, so $b_{i,\mathbf{b}}^S(S/P) = 0$ whenever $i \ge 5$ or $d > 6$. Evaluating $\widetilde{H}_{i-1}(\Delta_{\mathbf{b}}(P); \mathbb{Z})$ via exact $\mathbb{Z}$-SNF across all $\mathbf{b} \in \mathbb{N} A_8$ of total degree $1 \le d \le 6$ is therefore 100% exhaustive over all $(i, \mathbf{b}) \in \mathbb{N} \times \mathbb{Z}^4$, gives maximum SNF invariant factor $= 1$ everywhere, and proves $b_{i,\mathbf{b}}^S(S/P) = b_{i,\mathbf{b}}^S(S/M_{\mathrm{reg}})$ for all $(i, \mathbf{b})$ over every field $k$.

### 5.3 Exact Graded Betti Tables (Macaulay2 Convention: Row $j$ = Strand $b_{i, i+j}^S$)

**Table 1: $S/M$ (over every field $k$)**

| $j \setminus i$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| **0** | 1 | . | . | . | . |
| **1** | . | 6 | 6 | 1 | . |
| **2** | . | 2 | 10 | 12 | 4 |
| **Total $b_i^S(S/M)$** | **1** | **8** | **16** | **13** | **4** |

**Table 2: $S/P$ and $S/M_{\mathrm{reg}}$ (over every field $k$)**

| $j \setminus i$ | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| **0** | 1 | . | . | . | . |
| **1** | . | 6 | **8** | **3** | . |
| **2** | . | **4** | **12** | 12 | 4 |
| **Total $b_i^S(S/P)$** | **1** | **10** | **20** | **15** | **4** |

Across all $(i, \mathbf{b}) \in \mathbb{N} \times \mathbb{Z}^4$, $b_{i,\mathbf{b}}^S(S/M) \le b_{i,\mathbf{b}}^S(S/P)$, with strict inequality $0 < 1$ in **exactly 8 slots**: $(i, \mathbf{b}) \in (\{1,2\} \times \{(3,3,3,1),(3,3,3,2)\}) \cup (\{2,3\} \times \{(4,4,4,1),(4,4,4,2)\})$. Both tables give the $K$-polynomial $1 - 6t^2 + 4t^3 + 9t^4 - 12t^5 + 4t^6 = (1-t)^4(1+4t+4t^2)$.

Since $\dim(S/P) = \dim(S/M) = 4$ and $\mathrm{pdim}_S(S/P) = \mathrm{pdim}_S(S/M) = 4$, Auslander–Buchsbaum yields $\mathrm{depth}(S/P) = \mathrm{depth}(S/M) = 8 - 4 = 4$, so both $S/P$ and $S/M$ are Cohen–Macaulay. Since $b_1^S(S/M) = 8 < 10 = b_1^S(S/P)$, $M$ cannot lie on the coherent component of $\mathcal{H}_{A_8}$, proving Corollary 1. $\square$

---

## 6. Proof of Theorem 2: Two Explicit Infinite Families

### 6.1 Family 1: Normal Cohen–Macaulay $r$-Fold Projective Joins $A_8^{\oplus r}$ ($r \ge 1$)
For $r \ge 1$, let $S^{(r)} = S_1 \otimes_k \dots \otimes_k S_r$ ($8r$ variables) and $A_8^{\oplus r} = \mathrm{diag}(A_8, \dots, A_8) \in \mathbb{Z}^{4r \times 8r}$. The linear functional $\sum_{c=1}^r (b_{4c-3}+b_{4c-2}+b_{4c-1})$ equals $3$ on every column of $A_8^{\oplus r}$, so $P^{(r)} = I_{A_8^{\oplus r}}$ is projective; $\mathbb{N}(A_8^{\oplus r}) = (\mathbb{N} A_8)^r$ is normal; and $S^{(r)}/P^{(r)} \cong (S/P)^{\otimes_k r}$, $S^{(r)}/M^{(r)} \cong (S/M)^{\otimes_k r}$ are Cohen–Macaulay of dimension $4r$ with identical $\mathbb{Z}^{4r}$-multigraded Hilbert function. By the Künneth formula for minimal free resolutions of tensor products over $k$,
$$b_{i, (\mathbf{b}_1,\dots,\mathbf{b}_r)}^{S^{(r)}}(S^{(r)}/M^{(r)}) = \sum_{i_1+\dots+i_r=i} \prod_{c=1}^r b_{i_c,\mathbf{b}_c}^S(S/M) \le \sum_{i_1+\dots+i_r=i} \prod_{c=1}^r b_{i_c,\mathbf{b}_c}^S(S/P) = b_{i, (\mathbf{b}_1,\dots,\mathbf{b}_r)}^{S^{(r)}}(S^{(r)}/P^{(r)}).$$
Since the Poincaré polynomials $(1+8z+16z^2+13z^3+4z^4)^r$ and $(1+10z+20z^2+15z^3+4z^4)^r$ have strictly positive coefficients with strict inequality at $z^1, z^2, z^3$, every coefficient $z^i$ for $1 \le i \le 4r-1$ is strictly smaller for $S^{(r)}/M^{(r)}$ (writing $i = 4q + s$ with $0 \le s \le 3$, use $q$ factors of $z^4$ and one $z^s$ if $s \ge 1$, or $q-1$ factors of $z^4$, one $z^3$, and one $z^1$ if $s = 0$ and $1 \le q \le r-1$). Moreover $b_1(S^{(r)}/P^{(r)}) - b_1(S^{(r)}/M^{(r)}) = 2r$ and the total Betti sum ratio is $(50/42)^r = (25/21)^r$. $\square$

### 6.2 Family 2: Irreducible Fixed-Dimension Height-$h$ Prisms $A^{(h)}$ ($h \ge 1$)
For $h \ge 1$, let $S^{(h)} = k[x_1, x_2, x_3, y_1, y_2, y_3, u_0, \dots, u_h]$ and let $A^{(h)} \in \mathbb{Z}^{4 \times (7+h)}$ send $x_i \mapsto (3\mathbf{e}_i, 0)$, $y_i \mapsto (3\mathbf{e}_i, h)$, $u_j \mapsto (1,1,1,j)$ ($0 \le j \le h$). All columns lie on $b_1+b_2+b_3=3$, so $P^{(h)} = I_{A^{(h)}}$ defines an irreducible projective toric 3-fold in $\mathbb{P}^{h+6}$ (normal for $h=1$, non-normal for $h \ge 2$ since $(3,0,0,1) = A^{(h)}(x_1) + A^{(h)}(u_1) - A^{(h)}(u_0) \in (\mathbb{Z} A^{(h)} \cap \mathbb{R}_{\ge 0} A^{(h)}) \setminus \mathbb{N} A^{(h)}$). Set
$$M^{(h)} := M_8(x,y,u_0,u_h) S^{(h)} + (u_1,\dots,u_{h-1})^2 S^{(h)}, \qquad M_{\mathrm{reg}}^{(h)} := M_{\mathrm{reg}}(x,y,u_0,u_h) S^{(h)} + (u_1,\dots,u_{h-1})^2 S^{(h)}.$$
Writing $b_4 = q_4 h + r_4$ ($0 \le r_4 < h$), any monomial outside $M^{(h)}$ (resp. $M_{\mathrm{reg}}^{(h)}$) contains no $u_1,\dots,u_{h-1}$ if $r_4 = 0$, and equals $u_{r_4} m'$ with $m'$ in $\{x_i,y_i,u_0,u_h\}$ of $A_8$-degree $(b_1-1,b_2-1,b_3-1,q_4) \in \mathbb{N} A_8$ if $1 \le r_4 \le h-1$. By Propositions 3.1 and 4.1, $\mathrm{Hilb}_{S^{(h)}/M^{(h)}}(\mathbf{b}) = \mathrm{Hilb}_{S^{(h)}/M_{\mathrm{reg}}^{(h)}}(\mathbf{b}) = \mathrm{Hilb}_{S^{(h)}/P^{(h)}}(\mathbf{b})$ for all $\mathbf{b} \in \mathbb{Z}^4$. Under the positive weight $\omega^{(h)}(x,y) = h^2(14,13,12,5,6,7)$, $\omega^{(h)}(u_j) = 11h^2 - 10hj + j(h-j)$, the quadrics $u_a u_b - u_0 u_{a+b}$ ($a+b \le h$, weight gap $2ab > 0$) and $u_a u_b - u_{a+b-h} u_h$ ($a+b > h$, weight gap $2(h-a)(h-b) > 0$) together with the 10 scaled $P_8$-binomials force $M_{\mathrm{reg}}^{(h)} = \mathrm{in}_{\omega^{(h)}}(P^{(h)})$. Hence $b_{1,2}(S^{(h)}/P^{(h)}) = \dim_k P^{(h)}_2 = 6 + \binom{h}{2}$, all quadrics in $P^{(h)}_2$ preserve $\deg_{xy}$, and the four cubic multidegrees $(3,3,3,ch)$ ($c=0,1,2,3$) force $b_1(S^{(h)}/P^{(h)}) = 10 + \binom{h}{2} > 8 + \binom{h}{2} = b_1(S^{(h)}/M^{(h)})$. $\square$

---

## 7. Exact Verification (`verify.py`)

The standalone stdlib-only script `verify.py` passes `python -O -W error verify.py` (`ALL CHECKS PASSED`), verifying:
1. Projectivity of $A_8$, $|\det B| = 9$, unimodularity of all $9+9$ facets of $\Delta$ and $\Delta_{\mathrm{reg}}$, $h(\Delta) = (1,4,4,0,0)$, and the 3-binomial cyclic non-coherence obstruction.
2. Exact semigroup membership $\mathbb{N} A_8 = \mathcal{S}$ and closed-form bijections for $S/M$ and $S/M_{\mathrm{reg}}$ across all $2{,}655$ multidegrees of degree $0 \le d \le 8$.
3. Membership of all 10 binomials in $P_8$, strict $\omega$-selection of $M_{\mathrm{reg}}$, and Buchberger's criterion on all $45$ S-pairs.
4. Exhaustive exact $\mathbb{Z}$-SNF Betti tables (cross-checked mod $2$ and mod $1{,}000{,}003$) for $S/M$, $S/M_{\mathrm{reg}}$, and $S/P$ ($1 \le d \le 6$), max SNF invariant factor $= 1$, exact 8 strict multigraded slots, and $K$-polynomial identity.
5. Family 1 ($r=1,\dots,6$) and Family 2 ($h=1,2,3,4$, including full $\mathbb{Z}$-SNF Betti table for $h=2$).


## Method, Formal Verification, Limitations, and Reproduction

- **Method and formal proof (`Solution.lean`):** Machine-checked Lean 4 / Mathlib formalization (`artifacts/s66lem-peeva-stillman-problem-6-4/Solution.lean`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Scope and limitations:** Every formalized theorem in `Solution.lean` is checked without `sorry`, `admit`, or custom axioms; any surrounding context or numerical checks are documented above and in `verify.py`.
- **Reproduction:** Run `python tools/lean_check.py submissions/solutions/FORM-20069/artifacts/s66lem-peeva-stillman-problem-6-4/Solution.lean` (and `python -O -W error submissions/solutions/FORM-20069/artifacts/s66lem-peeva-stillman-problem-6-4/verify.py`).
