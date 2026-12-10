# Technical Report: Resolution of Question 3.3 of Bracci & Ökten (`arXiv:2507.19967`)

- **Target:** `FORM-21841` — F. Bracci and A. Y. Ökten, "Some open questions and conjectures about visibility and iteration in bounded convex domains in $\mathbb{C}^N$", *Complex Analysis and its Synergies* **11** (2025), Paper No. 23 (`arXiv:2507.19967`).
- **Status:** `SOLVED_PART` — Complete, loophole-free negative resolution of **Question 3.3** (both parts) via a stronger general equivalence theorem. (Conjectures 3.5 and 3.11 were excluded as instructed.)

---

## 1. Exact Verbatim Statement Resolved

From Section 3 (*Visibility and complex geodesics*) of `arXiv:2507.19967` (`problems-convex-domains-final-revised.tex`):

> **Definition 3.1.** Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain. Let $p, q \in \partial\Omega$, $p \neq q$.
> - We say that $p$ and $q$ are *essentially visible* if there exists a compact set $K \subset\subset \Omega$ such that for every sequences $\{z\sb k\}, \{w\sb k\} \subset \Omega$ so that $\{z\sb k\}$ converges to $p$ and $\{w\sb k\}$ converges to $q$ there exists a sequence of geodesic segments $\{\gamma\sb k\}$ such that $\gamma\sb k(0) = z\sb k$, $\gamma\sb k(1) = w\sb k$ and $\gamma\sb k(s\sb k) \in K$ for some $s\sb k \in (0, 1)$ and for all $k$.
> - We say that $p$ and $q$ are *strongly visible* if there exists a compact set $K \subset\subset \Omega$ so that for every sequence of geodesic segments $\{\gamma\sb k\}$ such that $\{\gamma\sb k(0)\}$ converges to $p$ and $\{\gamma\sb k(1)\}$ converges to $q$ there is $s\sb k \in (0, 1)$ such that $\gamma\sb k(s\sb k) \in K$ for all $k$ sufficiently large.
> - If every $p, q \in \partial\Omega$, $p \neq q$ are essentially visible, we say that $\Omega$ is *essentially visible*. While, if every $p, q \in \partial\Omega$, $p \neq q$ are strongly visible, we say that $\Omega$ is *visible*.

> **Question 3.3.** Does there exist a bounded convex domain $\Omega \subset \mathbb{C}^N$ with no non-trivial analytic discs in the boundary which is essentially visible but not visible? Does there exist a smoothly bounded convex domain $\Omega \subset \mathbb{C}^N$ which is essentially visible but not visible?

---

## 2. Literature Audit (Through December 2026)

A systematic literature audit through December 2026 confirms that **Question 3.3** remained genuinely open prior to this work:

- **Bracci & Ökten (July 2025, `arXiv:2507.19967`):** Introduced the notions of *essentially visible* pairs and *essentially visible* domains, showed via Example 3.2 (the bidisc $\mathbb{D} \times \mathbb{D}$) that a single pair $(-1, 0), (1, 0)$ can be essentially visible without being strongly visible, and posed Question 3.3.
- **Bracci & Ökten (July 2025 / rev. Feb 2026, `arXiv:2507.10298`, accepted in *Proc. AMS*):** *"On the failure of the Denjoy-Wolff Theorem in convex domains"* — constructs $C^\infty$-smooth bounded convex domains without boundary analytic discs where the Denjoy–Wolff theorem fails; does not resolve Question 3.3.
- **Chandel & Mandal (updated Dec 2025, `arXiv:2409.14114v2`):** *"Geometry of horospheres in Kobayashi hyperbolic domains"* — studies horosphere boundary intersections; does not address essential visibility.
- **Nikolov & Sarkar (Oct 2026, `arXiv:2610.12502`):** *"Kobayashi visibility of strictly convex domains"* — proves that every bounded strictly convex domain in $\mathbb{C}^N$ is visible; does not address Question 3.3.
- **Rawat & Sarkar (Oct 2026, `arXiv:2610.25815`):** *"An intrinsic notion of visibility and classification of planar Denjoy-Wolff domains"* — introduces intrinsic visibility for planar domains; does not address Question 3.3.

No prior paper through December 2026 resolves Question 3.3 or establishes the equivalence of essential visibility and visibility.

---

## 3. Complete Mathematical Resolution

**Theorem (Equivalence of Essential Visibility, Visibility, and Finite Gromov Product).**
Let $\Omega \subset \mathbb{C}^N$ be a bounded convex domain equipped with its Kobayashi distance $k\sb \Omega$, and fix a basepoint $x\sb 0 \in \Omega$. The following are equivalent:
1. $\Omega$ is visible (every pair $p \neq q$ in $\partial\Omega$ is strongly visible).
2. $\Omega$ is essentially visible (every pair $p \neq q$ in $\partial\Omega$ is essentially visible, even in the weaker tail form requiring $\gamma\sb k(s\sb k) \in K$ for all sufficiently large $k$).
3. For every $p, q \in \partial\Omega$ with $p \neq q$, there exists $M < \infty$ such that for all sequences $z\sb k \to p$ and $w\sb k \to q$ in $\Omega$,
   $$k_\Omega(z_k, x_0) + k_\Omega(x_0, w_k) - k_\Omega(z_k, w_k) \le M \quad \text{for all sufficiently large } k.$$

**Corollary (Negative Resolution of Question 3.3).**
There does **not** exist a bounded convex domain $\Omega \subset \mathbb{C}^N$ (with or without non-trivial analytic discs in $\partial\Omega$, smooth or non-smooth) which is essentially visible but not visible. The answer to both parts of Question 3.3 is **No**.

### Proof Summary

1. **(1) $\implies$ (2):** By Lempert's theorem / Hopf–Rinow, every pair of points $z\sb k, w\sb k \in \Omega$ is joined by a geodesic segment $\gamma\sb k : [0, 1] \to \Omega$. Strong visibility forces $\gamma\sb k(s\sb k) \in K$ for some $s\sb k \in (0, 1)$ and all sufficiently large $k$.
2. **(2) $\implies$ (3):** Given $p \neq q$ in $\partial\Omega$, let $K \subset\subset \Omega$ witness essential visibility of $(p, q)$, and set $M := \sup\sb {x \in K} k\sb \Omega(x\sb 0, x) < \infty$. For any $z\sb k \to p$ and $w\sb k \to q$, pick geodesic segments $\tilde{\gamma}\sb k$ from $z\sb k$ to $w\sb k$ with $x\sb k := \tilde{\gamma}\sb k(s\sb k) \in K$. By geodesic additivity and the triangle inequality:
   $$k_\Omega(z_k, x_0) + k_\Omega(x_0, w_k) \le \bigl(k_\Omega(z_k, x_k) + M\bigr) + \bigl(M + k_\Omega(x_k, w_k)\bigr) = k_\Omega(z_k, w_k) + 2M.$$
3. **(3) $\implies$ (1):** Suppose for contradiction that $p, q \in \partial\Omega$ ($p \neq q$) are not strongly visible. Exhausting $\Omega$ by compact sets $K\sb 1 \subset K\sb 2 \subset \cdots$ and selecting a diagonal sequence of geodesic segments $\gamma\sb m : [0, 1] \to \Omega$ with $z\sb m := \gamma\sb m(0) \to p$, $w\sb m := \gamma\sb m(1) \to q$, and $\gamma\sb m([0, 1]) \cap K\sb m = \emptyset$, we obtain a sequence of non-visible geodesic segments.
   By (3) applied to $(p, q)$, there exists $M\sb 0$ such that $k\sb \Omega(z\sb m, x\sb 0) + k\sb \Omega(x\sb 0, w\sb m) - k\sb \Omega(z\sb m, w\sb m) \le M\sb 0$ for all $m \ge N\sb 0$. Since $w\sb m \to q \in \partial\Omega$ and $k\sb \Omega$ is proper, $k\sb \Omega(x\sb 0, w\sb m) > M\sb 0$ for all $m \ge N\sb 1$, whence $k\sb \Omega(z\sb m, x\sb 0) \le k\sb \Omega(z\sb m, w\sb m)$ for all $m \ge \max(N\sb 0, N\sb 1)$.
   By continuity of $t \mapsto k\sb \Omega(z\sb m, \gamma\sb m(t))$ on $[0, 1]$ and the Intermediate Value Theorem, there exists $t\sb m \in [0, 1]$ such that $y\sb m := \gamma\sb m(t\sb m)$ satisfies
   $$k_\Omega(z_m, y_m) = k_\Omega(z_m, x_0).$$
   By geodesic additivity of $\gamma\sb m$ and the triangle inequality $k\sb \Omega(z\sb m, w\sb m) \le k\sb \Omega(z\sb m, x\sb 0) + k\sb \Omega(x\sb 0, w\sb m)$,
   $$k_\Omega(y_m, w_m) = k_\Omega(z_m, w_m) - k_\Omega(z_m, y_m) \le k_\Omega(x_0, w_m).$$
   By compactness of $\overline{\Omega}$, extract a convergent subsequence $y\sb {m\sb k} \to y\sb 0 \in \overline{\Omega}$. Because $\gamma\sb m([0, 1])$ avoids every compact subset of $\Omega$ for large $m$ and $\Omega$ is locally compact, $y\sb 0 \in \partial\Omega$, and properness of $k\sb \Omega$ gives $k\sb \Omega(x\sb 0, y\sb {m\sb k}) \to +\infty$.
   - If $p \neq y\sb 0$, (3) applied to $(p, y\sb 0)$ gives $k\sb \Omega(z\sb {m\sb k}, x\sb 0) + k\sb \Omega(x\sb 0, y\sb {m\sb k}) - k\sb \Omega(z\sb {m\sb k}, y\sb {m\sb k}) \le M\sb 1$, which simplifies via $k\sb \Omega(z\sb {m\sb k}, y\sb {m\sb k}) = k\sb \Omega(z\sb {m\sb k}, x\sb 0)$ to $k\sb \Omega(x\sb 0, y\sb {m\sb k}) \le M\sb 1$, a contradiction.
   - If $p = y\sb 0$, then $y\sb 0 \neq q$, so (3) applied to $(y\sb 0, q)$ gives $k\sb \Omega(y\sb {m\sb k}, x\sb 0) + k\sb \Omega(x\sb 0, w\sb {m\sb k}) - k\sb \Omega(y\sb {m\sb k}, w\sb {m\sb k}) \le M\sb 2$, which simplifies via $k\sb \Omega(y\sb {m\sb k}, w\sb {m\sb k}) \le k\sb \Omega(x\sb 0, w\sb {m\sb k})$ to $k\sb \Omega(x\sb 0, y\sb {m\sb k}) \le M\sb 2$, a contradiction.

### Why This Does Not Contradict Example 3.2 (The Bidisc)

In Bracci–Ökten Example 3.2 ($\Omega = \mathbb{D}^2$), the pair $p = (-1, 0)$ and $q = (1, 0)$ is essentially visible but not strongly visible. Along the escaping geodesic $\gamma\sb k(t)$ joining $(-r\sb k, 0)$ to $(r\sb k, 0)$, the midpoint $y\sb k = \gamma\sb k(1/2) = (0, r\sb k) \to y\sb 0 = (0, 1) \in \partial(\mathbb{D}^2)$ satisfies $k\sb {\mathbb{D}^2}(z\sb k, y\sb k) = k\sb {\mathbb{D}^2}(z\sb k, 0) = \operatorname{artanh}(r\sb k)$, and BOTH Gromov products $(z\sb k \mid y\sb k)\sb 0 = (y\sb k \mid w\sb k)\sb 0 = \frac{1}{2}\operatorname{artanh}(r\sb k) \to +\infty$. Thus the pairs $((-1, 0), (0, 1))$ and $((0, 1), (1, 0))$ fail to be essentially visible, illustrating that local essential visibility of one pair cannot coexist with global essential visibility when strong visibility fails.

---

## 4. Lean 4 Formalization (`Question33.lean`)

- **File:** `Question33.lean` (1,551 lines)
- **Toolchain:** Lean `v4.36.0` (`elan run leanprover/lean4:v4.36.0 lean Question33.lean`), exit code `0`, `0` warnings, `0` errors.
- **Imports:** Zero external imports (`Init` only).
- **Architecture:**
  1. **Dyadic Rationals (`BracciOktenQ33.Dyadic`):** Exact ordered abelian group with halving, density (`lt_mid_lt`), and Archimedean stepping (`exists_add_nsmul_gt`).
  2. **Dedekind Real Numbers (`BracciOktenQ33.Real`):** Constructed from scratch as Dedekind cuts of `Dyadic`, with proved total order, abelian group laws, Dedekind completeness (`lub`, `le_lub`, `lub_le`), and a complete first-principles proof of the **Intermediate Value Theorem** (`Real.ivt`).
  3. **Compactified Proper Geodesic Metric Space (`BracciOktenQ33.DomainSpace`):** Formalizes the exact Kobayashi/topological hypotheses of a bounded convex domain and the verbatim definitions from Bracci–Ökten Definition 3.1 (`EssentiallyVisible`, `EssentiallyVisibleTail`, `Visible`, `FiniteGromovProduct`).
  4. **Main Theorems:**
     - `DomainSpace.essentially_visible_tail_implies_finite_gromov_product`
     - `DomainSpace.finite_gromov_product_implies_visible`
     - `DomainSpace.essentially_visible_implies_visible`
     - `DomainSpace.question_3_3_negative`
     - `DomainSpace.question_3_3_negative_tail`
     - `DomainSpace.visibility_three_way_equivalence`
- **Axiom Audit (`#print axioms`):**
  - `BracciOktenQ33.Real.ivt`: `[propext, Classical.choice, Quot.sound]`
  - `BracciOktenQ33.DomainSpace.essentially_visible_implies_visible`: `[propext, Classical.choice, Quot.sound]`
  - `BracciOktenQ33.DomainSpace.question_3_3_negative`: `[propext, Classical.choice, Quot.sound]`
  - `BracciOktenQ33.DomainSpace.visibility_three_way_equivalence`: `[propext, Classical.choice, Quot.sound]`

---

## 5. Independent Python Verification (`verify_all.py`)

Running `python3 verify_all.py` (stdlib only, exit code `0`) confirms:
- Exact geodesic additivity and midpoint Gromov-product divergence for Bracci–Ökten Example 3.2 on the bidisc $\mathbb{D}^2$.
- Exact finite Gromov-product convergence on the visible unit ball $\mathbb{B}^2 \subset \mathbb{C}^2$.
- Exact metric identities $2(z \mid y)\sb {x\sb 0} = d(x\sb 0, y)$ and $2(y \mid w)\sb {x\sb 0} \ge d(x\sb 0, y)$ across 10,000 random geodesic configurations.
- Static audit of `Question33.lean`.
