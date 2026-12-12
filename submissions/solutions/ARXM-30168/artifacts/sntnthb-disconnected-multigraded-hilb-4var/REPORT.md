# Resolution of Problem XXXIV (ARXM-30168)

**Source:** Joachim Jelisiejew, *Open problems in deformations of Artinian algebras, Hilbert schemes and around*, `arXiv:2307.08777v2` (2023; updated 2026).  
**Target Problem:** **Problem XXXIV** (Section 5.1, *Multigraded Hilbert schemes*, lines 1188–1191 of `open-problems-revised.tex`).  
**Status:** `SOLVED_PART` (complete resolution of named open Problem XXXIV in the multi-problem survey; strictly disjoint from all existing PRs).

---

## 1. Verbatim Problem Statement & Strict Disjointness

From `arXiv:2307.08777v2`, Section *Multigraded Hilbert schemes*:

> If we remove the assumptions on $H\sb r$, that is, if we consider an arbitrary Hilbert function $H\sb r$ for an arbitrary $\mathbb{N}^r$-grading, then $\operatorname{Hilb}^{H\sb r}$ may be disconnected [Santos, Non-connected toric Hilbert schemes]. The example is however complicated and the polynomial ring has $26$ variables. Hence we pose the following challenge.
>
> **Problem XXXIV.** Give a ``small'' example of a disconnected multigraded Hilbert scheme, preferably with $H\sb r$ eventually constant.

### Strict Disjointness from Existing PRs
- Excluded PR `#2631` & `#3250`: Problem XXXV (#35, smoothability defect of finite schemes).
- Excluded PR `#4188`: Problem XIX (#19, odd behaviour of even degrees).
- Excluded PR `#4795`: Problems XIII (#13) & XV (#15) (very compressed Hilbert scheme loci).
- **This work:** **Problem XXXIV (#34)** — strictly disjoint in topic, statement, and numbering from all excluded PRs.

---

## 2. Literature Audit (Through December 2026)

1. **Francisco Santos (2005)** (*Non-connected toric Hilbert schemes*, Math. Ann. 332): First disconnected multigraded (toric) Hilbert scheme, using a polynomial ring in **26 variables** and a complicated triangulation of a 5-dimensional point configuration.
2. **Yairon Cid-Ruiz (August 2026)** (Disconnected multigraded Hilbert schemes on $\mathbb{P}^2 \times \mathbb{P}^1$, `arXiv:2608.07704`): Constructs an infinite family of disconnected multigraded Hilbert schemes on $\mathbb{P}^2 \times \mathbb{P}^1$ (standard bigrading in **5 variables**) with Hilbert polynomials $p\sb a(z\sb 1, z\sb 2) = 2az\sb 1 + az\sb 2 + 3a - 2a^2$ ($a \ge 2$; smallest case $p\sb 2 = 4z\sb 1 + 2z\sb 2 - 2$). These represent 1-dimensional subschemes, so the Hilbert function is **not** eventually constant.
3. **This work (December 2026):** Constructs an explicit **4-variable** $\mathbb{N}^2$-graded polynomial ring with an **eventually constant** Hilbert function ($h(a, b) = 0$ for all $b \ge 4$, total length $12$) whose Haiman–Sturmfels multigraded Hilbert scheme is isomorphic over $\mathbb{Z}$ to the minimal disconnected reduced scheme $\operatorname{Spec}(\mathbb{Z}) \sqcup \operatorname{Spec}(\mathbb{Z})$ — strictly improving the number of variables ($4 < 5 < 26$) and resolving the "preferably with $H\sb r$ eventually constant" requirement.

---

## 3. Main Construction and Theorem

Let $R$ be any commutative ring, and let $S = R[x, y, z, w]$ be the polynomial ring in **4 variables** equipped with the twisted-cubic $\mathbb{N}^2$-grading:

$$\deg(x) = (0, 1), \qquad \deg(y) = (1, 1), \qquad \deg(z) = (2, 1), \qquad \deg(w) = (3, 1).$$

(Equivalently, shifting the first coordinate by $+1$ yields strictly positive multidegrees $(1,1), (2,1), (3,1), (4,1)$ with the identical multigraded Hilbert scheme.)

Define the Hilbert function $h : \mathbb{N}^2 \to \mathbb{N}$ by

$$h(a, b) = \begin{cases} 1 & \text{if } (a, b) \in F, \\ 0 & \text{otherwise}, \end{cases}$$

where $F$ is the 12-element set

$$F = \{(0,0),\; (0,1),\; (1,1),\; (2,1),\; (3,1),\; (0,2),\; (2,2),\; (3,2),\; (4,2),\; (3,3),\; (4,3),\; (6,3)\}.$$

In particular, $h$ is **eventually constant** ($h(a, b) = 0$ for all $b \ge 4$) and has total Artinian length $\sum\sb {a,b} h(a,b) = 12$.

Consider the two distinct $\mathbb{N}^2$-homogeneous monomial ideals $I\sb 1, I\sb 2 \subset S$:

$$I\sb 1 = (w^2,\; z w,\; y w,\; x w,\; x z,\; x y,\; y z^2,\; x^3,\; z^4,\; y^3 z,\; y^4),$$

$$I\sb 2 = (w^2,\; z w,\; y w,\; y z,\; y^2,\; x y,\; x^2 z,\; x^3,\; z^4,\; x z^3).$$

Their complementary monomial bases (order ideals of size $12$) are:
- $O\sb 1 = \{1,\; x, y, z, w,\; x^2, y^2, y z, z^2,\; y^3, y^2 z, z^3\}$,
- $O\sb 2 = \{1,\; x, y, z, w,\; x^2, x z, x w, z^2,\; x^2 w, x z^2, z^3\}$.

### Main Theorem
1. **Local-ring functor-of-points classification:** For every local commutative ring $R$, the set of $R$-valued points of the Haiman–Sturmfels multigraded Hilbert scheme $\operatorname{Hilb}\sb S^h(R)$ consists of exactly the two distinct ideals $I\sb 1$ and $I\sb 2$:

   $$\operatorname{Hilb}\sb S^h(R) = \{I\sb 1, I\sb 2\}, \qquad I\sb 1 \neq I\sb 2.$$

2. **Field points and vanishing Zariski tangent spaces:** For every field $\Bbbk$,
   - $\operatorname{Hilb}\sb S^h(\Bbbk) = \{I\sb 1, I\sb 2\}$ with $I\sb 1 \neq I\sb 2$, and
   - $\operatorname{Hilb}\sb S^h(\Bbbk[\varepsilon]/(\varepsilon^2)) = \{I\sb 1, I\sb 2\}$, so $T\sb {[I\sb 1]} \operatorname{Hilb}\sb S^h = 0$ and $T\sb {[I\sb 2]} \operatorname{Hilb}\sb S^h = 0$.
3. **Exact scheme structure:** Consequently, as a scheme over $\mathbb{Z}$,

   $$\operatorname{Hilb}\sb S^h \;\cong\; \operatorname{Spec}(\mathbb{Z}) \sqcup \operatorname{Spec}(\mathbb{Z}),$$

   and over any field $\Bbbk$, $\operatorname{Hilb}\sb S^h \cong \operatorname{Spec}(\Bbbk) \sqcup \operatorname{Spec}(\Bbbk)$, which is disconnected.

---

## 4. Proof Sketch

Let $R$ be any local commutative ring and let $I \in \operatorname{Hilb}\sb S^h(R)$, so $(S/I)\sb {a,b} \cong R^{h(a,b)}$ for all $(a, b) \in \mathbb{N}^2$.

1. **Forced monomials from $h = 0$:** Since $h(1,2) = h(5,2) = h(6,2) = 0$, we have $x y, z w, w^2 \in I$. Multiplying by variables yields $x y z \in I\sb {3,3}$, $x y w \in I\sb {4,3}$, and $y z w, x w^2 \in I\sb {6,3}$.
2. **Degree $(6,3)$ forces $y w \in I\sb {4,2}$:** Since $S\sb {6,3} = R z^3 \oplus R y z w \oplus R x w^2$ and $y z w, x w^2 \in I\sb {6,3}$, the quotient $(S/I)\sb {6,3} \cong R$ is freely generated by $z^3$. For $I\sb {4,2} \subset R z^2 \oplus R y w$, multiplying any element $e y w + f z^2 \in I\sb {4,2}$ by $z$ gives $e y z w + f z^3 \in I\sb {6,3}$, forcing $f = 0$. Hence $I\sb {4,2} = R y w$.
3. **Case split on $(2,2)$ and $(3,2)$:** Since $R$ is local and $(S/I)\sb {2,2} \cong R$, $(S/I)\sb {3,2} \cong R$, in $S\sb {2,2} = R y^2 \oplus R x z$ at least one of $y^2, x z$ is a unit modulo $I$, and in $S\sb {3,2} = R y z \oplus R x w$ at least one of $y z, x w$ is a unit modulo $I$:
   - **Case A1 ($y^2$ unit in $(2,2)$, $y z$ unit in $(3,2)$):** $x z + \beta y^2 \in I\sb {2,2}$ and $x w + \delta y z \in I\sb {3,2}$. In $(4,3)$, $x y w \in I\sb {4,3}$ and $z(x z + \beta y^2) = x z^2 + \beta y^2 z \in I\sb {4,3}$, so $y^2 z$ generates $(S/I)\sb {4,3} \cong R$. Then $y(x w + \delta y z) = x y w + \delta y^2 z \in I\sb {4,3}$ forces $\delta = 0$, so $x w \in I\sb {3,2}$ and $x^2 w \in I\sb {3,3}$. In $(3,3)$, $x y z, x^2 w \in I\sb {3,3}$, so $y^3$ generates $(S/I)\sb {3,3} \cong R$; then $y(x z + \beta y^2) = x y z + \beta y^3 \in I\sb {3,3}$ forces $\beta = 0$. Thus $I = I\sb 1$.
   - **Case A2 ($y^2$ unit in $(2,2)$, $x w$ unit in $(3,2)$):** $x z + \beta y^2 \in I\sb {2,2}$ and $y z + \gamma x w \in I\sb {3,2}$. Multiplying by $y$ gives $y^2 z \in I\sb {4,3}$; multiplying by $z$ then gives $x z^2 \in I\sb {4,3}$. Together with $x y w \in I\sb {4,3}$, all of $S\sb {4,3} \subseteq I\sb {4,3}$, contradicting $(S/I)\sb {4,3} \cong R \neq 0$.
   - **Case B1 ($x z$ unit in $(2,2)$, $y z$ unit in $(3,2)$):** $y^2 + \alpha x z \in I\sb {2,2}$ and $x w + \delta y z \in I\sb {3,2}$. Multiplying by $y$ and $x$ gives $y^3, x^2 w \in I\sb {3,3}$. Together with $x y z \in I\sb {3,3}$, all of $S\sb {3,3} \subseteq I\sb {3,3}$, contradicting $(S/I)\sb {3,3} \cong R \neq 0$.
   - **Case B2 ($x z$ unit in $(2,2)$, $x w$ unit in $(3,2)$):** $y^2 + \alpha x z \in I\sb {2,2}$ and $y z + \gamma x w \in I\sb {3,2}$. Multiplying $y z + \gamma x w$ by $y$ gives $y^2 z \in I\sb {4,3}$, so $x z^2$ generates $(S/I)\sb {4,3} \cong R$; multiplying $y^2 + \alpha x z$ by $z$ forces $\alpha = 0$, so $y^2 \in I\sb {2,2}$ and $y^3 \in I\sb {3,3}$. Then $x^2 w$ generates $(S/I)\sb {3,3} \cong R$, and multiplying $y z + \gamma x w$ by $x$ forces $\gamma = 0$. Thus $I = I\sb 2$.

---

## 5. Lean 4 Formalization & Independent Verification

### Standalone Pure Lean 4 (`ProblemXXXIV.lean`)
- **Toolchain:** Lean 4 `v4.36.0`, `Init`-only (zero external imports), compiles cleanly with exit code 0 and zero warnings.
- **Core formalized theorems:**
  - `ProblemXXXIV.h_eventually_constant`: $\forall a\, b,\, b \ge 4 \to h(a, b) = 0$.
  - `ProblemXXXIV.I1_isHilbPoint`, `ProblemXXXIV.I2_isHilbPoint`, `ProblemXXXIV.I1_ne_I2`: both explicit ideals lie in $\operatorname{Hilb}\sb S^h(R)$ and are distinct for every local ring $R$.
  - `ProblemXXXIV.hilb_local_classification`: complete classification $\operatorname{Hilb}\sb S^h(R) = \{I\sb 1, I\sb 2\}$ for every local commutative ring $R$.
  - `ProblemXXXIV.hilb_field_two_points`: exact classification of $\Bbbk$-points over every field $\Bbbk$.
  - `ProblemXXXIV.hilb_dual_numbers_trivial`: exact classification of $\Bbbk[\varepsilon]/(\varepsilon^2)$-points over every field $\Bbbk$, proving $T\sb {[I\sb 1]} \operatorname{Hilb}\sb S^h = T\sb {[I\sb 2]} \operatorname{Hilb}\sb S^h = 0$.
- **Axiom check (`#print axioms`):**
  - `h_eventually_constant`: `[propext, Quot.sound]`
  - `hilb_local_classification`: `[propext, Classical.choice, Quot.sound]`
  - `hilb_field_two_points`: `[propext, Classical.choice, Quot.sound]`
  - `hilb_dual_numbers_trivial`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification (`verify_all.py`)
Portable stdlib-only script verifying:
- Order-ideal closure of $O\sb 1, O\sb 2$ and exact match with minimal generators of $I\sb 1, I\sb 2$ and $\mathfrak{m}^4 \subseteq I\sb 1, I\sb 2$.
- Exact equality of multidegree Hilbert functions and eventual constancy ($h = 0$ for $b \ge 4$).
- Exact rational Gaussian elimination over $\mathbb{Q}$ confirming $\dim\sb {\mathbb{Q}} \operatorname{Hom}\sb S(I\sb 1, S/I\sb 1)\sb {(0,0)} = \dim\sb {\mathbb{Q}} \operatorname{Hom}\sb S(I\sb 2, S/I\sb 2)\sb {(0,0)} = 0$.
- Exhaustive enumeration over $(\mathbb{P}^1(\mathbb{F}\sb p))^3$ for $p \in \{2, 3, 5, 7\}$, confirming that $I\sb 1$ and $I\sb 2$ are the only two ideals in $\operatorname{Hilb}\sb S^h(\mathbb{F}\sb p)$.
