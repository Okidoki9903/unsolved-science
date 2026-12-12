# Resolution of Question 3.3 of Bracci & Ökten (2025)

## Problem Statement

From F. Bracci and A. Y. Ökten, "Some open questions and conjectures about visibility and iteration in bounded convex domains in $\mathbb{C}^N$", *Complex Analysis and its Synergies* **11** (2025), Paper No. 23 (`arXiv:2507.19967`), **Question 3.3**:

> Does there exist a bounded convex domain $\Omega \subset \mathbb{C}^N$ with no non-trivial analytic discs in the boundary which is essentially visible but not visible? Does there exist a smoothly bounded convex domain $\Omega \subset \mathbb{C}^N$ which is essentially visible but not visible?

## Main Result

The answer to **both** parts of Question 3.3 is **No**. In fact, we prove a stronger general equivalence without any boundary regularity or analytic-disc assumptions:

**Theorem.** Let $\Omega \subset \mathbb{C}^N$ be any bounded convex domain (more generally, any compactified proper geodesic metric space). The following three properties are equivalent:
1. $\Omega$ *is visible (every pair of distinct boundary points is strongly visible).*
2. $\Omega$ *is essentially visible (every pair of distinct boundary points is essentially visible).*
3. For every basepoint $x\sb 0 \in \Omega$ and every pair of distinct boundary points $p, q \in \partial\Omega$, the Gromov product satisfies
   $$\limsup_{z \to p,\; w \to q} (z \mid w)_{x_0} < +\infty, \qquad (z \mid w)_{x_0} := \tfrac{1}{2}\bigl(k_\Omega(z, x_0) + k_\Omega(x_0, w) - k_\Omega(z, w)\bigr).$$

In particular, there does **not** exist a bounded convex domain $\Omega \subset \mathbb{C}^N$ (with or without non-trivial analytic discs in $\partial\Omega$, smooth or non-smooth) that is essentially visible yet not visible.

## Proof Idea

Assume $\Omega$ is essentially visible (or satisfies the finite Gromov product condition), and suppose for contradiction that some pair $p \neq q$ in $\partial\Omega$ fails to be strongly visible. By a diagonal extraction against a compact exhaustion of $\Omega$, there exists a sequence of geodesic segments $\gamma\sb m : [0, 1] \to \Omega$ with $z\sb m = \gamma\sb m(0) \to p$, $w\sb m = \gamma\sb m(1) \to q$, such that $\gamma\sb m([0, 1])$ eventually avoids every compact subset of $\Omega$.

Fix $x\sb 0 \in \Omega$. By essential visibility of $(p, q)$, $(z\sb m \mid w\sb m)\sb {x\sb 0} \le M\sb 0$ for all large $m$, so $k\sb \Omega(z\sb m, w\sb m) \ge k\sb \Omega(z\sb m, x\sb 0)$ once $k\sb \Omega(x\sb 0, w\sb m) \ge 2M\sb 0$. By the Intermediate Value Theorem applied to $t \mapsto k\sb \Omega(z\sb m, \gamma\sb m(t))$ on $[0, 1]$, there exists $t\sb m \in [0, 1]$ such that $y\sb m := \gamma\sb m(t\sb m)$ satisfies
$$k_\Omega(z_m, y_m) = k_\Omega(z_m, x_0), \qquad k_\Omega(y_m, w_m) = k_\Omega(z_m, w_m) - k_\Omega(z_m, x_0) \le k_\Omega(x_0, w_m).$$
Consequently,
$$2(z_m \mid y_m)_{x_0} = k_\Omega(x_0, y_m) \qquad \text{and} \qquad 2(y_m \mid w_m)_{x_0} \ge k_\Omega(x_0, y_m).$$
Passing to a convergent subsequence $y\sb {m\sb k} \to y\sb 0 \in \overline{\Omega}$, the non-visibility of $\gamma\sb m$ forces $y\sb 0 \in \partial\Omega$ and $k\sb \Omega(x\sb 0, y\sb {m\sb k}) \to +\infty$. Since $p \neq q$, either $y\sb 0 \neq p$ or $y\sb 0 \neq q$. In the former case, essential visibility of $(p, y\sb 0)$ bounds $2(z\sb {m\sb k} \mid y\sb {m\sb k})\sb {x\sb 0}$; in the latter case, essential visibility of $(y\sb 0, q)$ bounds $2(y\sb {m\sb k} \mid w\sb {m\sb k})\sb {x\sb 0}$. Both contradict $k\sb \Omega(x\sb 0, y\sb {m\sb k}) \to +\infty$.

## Verification

- **Lean 4 (`v4.36.0`, pure core `Init`-only, zero external imports, zero custom axioms):**
  ```bash
  elan run leanprover/lean4:v4.36.0 lean Question33.lean
  ```
- **Independent Python verification (standard library only):**
  ```bash
  python3 verify_all.py
  ```

## Files

- `Question33.lean`: Self-contained Lean 4 formalization constructing Dedekind real numbers from dyadic rationals, proving the Intermediate Value Theorem from scratch, formalizing Bracci–Ökten Definition 3.1, and proving `essentially_visible_implies_visible`, `question_3_3_negative`, and `visibility_three_way_equivalence`.
- `verify_all.py`: Independent numerical and static verification script (checks Bracci–Ökten Example 3.2 on the bidisc, the unit ball $\mathbb{B}^2$, and 10,000 random geodesic configurations).
- `REPORT.md`: Detailed mathematical report, literature audit through December 2026, and formalization summary.
