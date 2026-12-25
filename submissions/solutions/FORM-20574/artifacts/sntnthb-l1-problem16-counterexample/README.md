# FORM-20574: Disproof of Problem 16 (Bourgain–Rosenthal / Martínez-Abejón–Odell–Popov)

**Status:** `SOLVED_PART` (Complete disproof of Problem 16 in the 21-problem survey Some open problems on the classical function space $L\sb 1$ by A. Martínez-Abejón, E. Odell, and M. M. Popov, *Matematychni Studii*, Vol. 24, No. 2, pp. 173–191, 2005).

## Verbatim Open Problem Resolved

From page 12 of the source paper (originally posed by J. Bourgain and H. P. Rosenthal, *J. Funct. Anal.* **52** (1983), 149–188):

> **Problem 16.** [14] Suppose that $T \in \mathcal{L}(L\sb 1, X)$ is such that $T\mathcal{P}$ is closed. Must $T$ be a semi-embedding?

Here $L\sb 1 = L\sb 1[0, 1]$, $\mathcal{P} = \{x \in S\sb {L\sb 1} : x \ge 0\}$ is the positive face of the unit sphere, $\mathcal{P}\sb B = \{x \in B\sb {L\sb 1} : x \ge 0\}$ is the positive face of the unit ball, and a bounded linear operator $T \in \mathcal{L}(L\sb 1, X)$ is a **semi-embedding** if $T$ is injective and $T(B\sb {L\sb 1})$ is closed in $X$.

## Answer

**No.** There exists an explicit injective bounded linear operator $T \in \mathcal{L}(L\sb 1[0, 1], L\sb 1[0, 1])$ (with $\|T\| \le 3$) such that:

1. $T(E)$ is closed in $L\sb 1[0, 1]$ for **every** closed subset $E \subseteq L\sb 1^+$ — in particular, $T(\mathcal{P})$, $T(\mathcal{P}\sb B)$, and $T(L\sb 1^+)$ are all closed in $L\sb 1[0, 1]$;
2. $T(B\sb {L\sb 1})$ is **not** closed in $L\sb 1[0, 1]$, so $T$ is **not** a semi-embedding.

## Counterexample Summary

Partition $[0, 1) = I\sb 0 \sqcup A \sqcup B$ with $I\sb 0 = [0, 1/2)$, $A = [1/2, 3/4)$, $B = [3/4, 1)$. Identifying $A$ and $B$ with $[0, 1/4)$, write $x = (f, g, h) \in L\sb 1(I\sb 0) \oplus\sb 1 L\sb 1(A) \oplus\sb 1 L\sb 1(B)$ and define
$$T(f, g, h) = \Bigl(f + 3 \int_0^{1/4} (g - h)\,ds,\;\; g + h,\;\; w \cdot (g - h)\Bigr),$$
where $w(s) = 2^{-n}$ on the dyadic interval $J\sb n = [2^{-n}/4, 2^{-(n-1)}/4)$ for $n \ge 1$.

- **Boundedness & injectivity:** $\|T(f, g, h)\|\sb 1 \le 3\|(f, g, h)\|\sb 1$, and $w > 0$ a.e. implies $\ker T = \{0\}$.
- **Closedness on $L\sb 1^+$:** For $g, h \ge 0$, the second coordinate $g + h$ pointwise dominates $|g - h|$ and $g + h = |g| + |h|$, preventing mass escape to the small-weight tail $s \to 0^+$. Quantitatively, for any $N \ge 1$ and $x\sb j, x\sb k \in L\sb 1^+$, the $L\sb 1$-norm $\|x\sb j - x\sb k\|\sb 1$ is controlled by $4 \cdot 2^N \|T(x\sb j - x\sb k)\|\sb 1$ plus the $R\sb N$-tail of $T(x\sb j)$ and $T(x\sb k)$, forcing any sequence $(x\sb k) \subset L\sb 1^+$ with $T(x\sb k) \to y$ to be Cauchy in $L\sb 1[0, 1]$.
- **Failure of semi-embedding:** Taking $\phi\sb n = 4 \cdot 2^n \chi\sb {J\sb n}$ and $x\sb n = (0, \tfrac{1}{2}\phi\sb n, -\tfrac{1}{2}\phi\sb n) \in B\sb {L\sb 1}$ gives $\|x\sb n\|\sb 1 = 1$ and $\|T(x\sb n) - x^\ast \|\sb 1 = 2^{-n} \to 0$, where $x^\ast  = (3\chi\sb {[0, 1/2)}, 0, 0)$ satisfies $T(x^\ast ) = x^\ast $ and $\|x^\ast \|\sb 1 = 3/2 > 1$. By injectivity, $x^\ast  \notin T(B\sb {L\sb 1})$, so $T(B\sb {L\sb 1})$ is not closed.

## Files & Reproduction

- `Problem16Counterexample.lean` (4,176 lines): Self-contained pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) formalization constructing $\mathbb{Q}$, $\mathbb{R}$, dyadic step functions, the complete Banach space $L\sb 1[0, 1]$, the operator $T$, and the full disproof `Problem16.problem16_disproved`.
- `verify_all.py` (280 lines): Portable Python 3 stdlib-only exact rational (`fractions.Fraction`) verification of the counterexample sequence, boundedness, injectivity, and positive-cone Cauchy-modulus inequalities.
- `REPORT.md`: Detailed mathematical proof, literature audit through December 2026, and formal verification summary.

### Verification Commands

```bash
elan run leanprover/lean4:v4.36.0 lean Problem16Counterexample.lean
python3 verify_all.py
```

Expected Lean 4 output (exit 0, 0 warnings):
```text
'Problem16.problem16_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
```
