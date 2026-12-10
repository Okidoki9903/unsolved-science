# Resolution of Problem 5.1 from "Open problems from NCS 2018" (FORM-20728)

## Source Reference

- **Paper:** Jonathan Leech & João Pita Costa (eds.), *Open problems from NCS 2018*, The Art of Discrete and Applied Mathematics (ADAM), Vol. 2, No. 2 (2019), #P2.09, Section 5.1, p. 5.
- **DOI:** `10.26493/2590-9770.1332.594`
- **Problem Author:** Michael Kinyon
- **Status:** **SOLVED (Negative / Impossibility Theorem + Exact Sharp Boundary)**

## Problem 5.1 (Verbatim)

In Section 5.1, Kinyon considers structures $(X, \preceq, \le)$ consisting of a preorder $\preceq$ (with associated equivalence relation $\mathcal{L}$) and a partial order $\le$ refining $\preceq$ ($\le \subseteq \preceq$), satisfying property $(*)$:

$$\text{If } x \mathrel{\mathcal{L}} y \text{ and } x, y \le z, \text{ then } x = y. \tag{$*$}$$

An element $c \in X$ is a *lower bound* of $(a, b)$ if $c \le a$ and $c \preceq b$, and an *infimum* of $(a, b)$ if $c$ is a lower bound of $(a, b)$ and every $x$ with $x \preceq a, b$ satisfies $x \preceq c$. Kinyon notes that requiring every ordered pair $(a, b)$ to have an infimum yields an exact order-theoretic characterization of **left normal bands** ($xyz = xzy$), and asks:

> **Problem 5.1.** Generalize the above characterization to *left regular bands*. What property should replace $(*)$?

## Main Result

**No property on $(X, \preceq, \le)$ can replace $(*)$** to characterize left regular bands ($xyx = xy$) in terms of their natural preorder $\preceq$ and natural partial order $\le$:

1. **Exact Boundary of Infimum Uniqueness (`lrb_unique_infima_iff_leftNormal`):** In every left regular band $(X, \wedge)$, $a \wedge b$ is an infimum of $(a, b)$ in Kinyon's sense, and infima are unique for all ordered pairs $(a, b)$ **if and only if** $(*)$ holds **if and only if** $(X, \wedge)$ is a **left normal band**. (Minimal non-left-normal witness: $|X| = 3$, `lrb3`.)
2. **Strong Impossibility — Distinct Operations with Identical $(\preceq, \le)$ (`lrb4_distinct_same_orders`, `no_order_reconstruction_lrb`):** On $|X| = 4$ (strictly minimal), there exist two distinct left regular band operations $\wedge_1 \neq \wedge_2$ inducing the **exact same** natural preorder $\preceq$ and natural partial order $\le$. Thus no reconstruction rule whatsoever can recover the band operation from $(X, \preceq, \le)$.
3. **Strong Impossibility — Non-Isomorphic LRBs with Identical $(\preceq, \le)$ (`lrb5_noniso_same_orders`, `no_order_isomorphism_class_characterization`):** On $|X| = 5$ (strictly minimal), there exist two **non-isomorphic** left regular bands $(X, \wedge_1) \not\cong (X, \wedge_2)$ inducing the **exact same** natural preorder $\preceq$ and natural partial order $\le$. Thus $(X, \preceq, \le)$ does not even determine a left regular band up to isomorphism.

## Verification

### Lean 4 Formalization (Pure `Init`-only, Lean `v4.36.0`)

```bash
elan run leanprover/lean4:v4.36.0 lean Problem5_1_LRB_Impossibility.lean
```

- Zero external imports, zero incomplete proofs, zero custom axioms, standard Lean 4 axioms only.
- All theorems depend only on standard Lean axioms (`[propext]`, `[Classical.choice]`, `[propext, Classical.choice]`, `[propext, Quot.sound]`).

### Independent Python Verification (Stdlib-only)

```bash
python verify_all.py
```

Independently verifies all counterexamples (`lrb3`, `lrb4A`/`lrb4B`, `lrb5A`/`lrb5B`), non-isomorphism over all $5! = 120$ permutations, and exhaustive enumeration of all 345 left regular bands of sizes $n \le 4$ confirming the sharp minimality of $n = 3, 4, 5$.

## Files

- `Problem5_1_LRB_Impossibility.lean` — Complete standalone Lean 4 formalization (611 lines).
- `verify_all.py` — Independent stdlib-only Python verification and exhaustive minimality check.
- `REPORT.md` — Full technical report, literature audit, proofs, and axiom table.
- `README.md` — This overview.
