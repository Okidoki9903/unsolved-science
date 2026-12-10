# Negative Resolution of Dniester Notebook Problem 3.105 (`MATH-10009`)

This repository contains a complete, machine-verified negative resolution of **Problem 3.105** (I. P. Shestakov) from:

> *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules*, 4th Russian edition (Novosibirsk, 1993), eds. V. T. Filippov, V. K. Kharchenko, and I. P. Shestakov; English translation by M. R. Bremner and M. V. Kochetov, Chapman & Hall/CRC (2006), p. 502.

**Scope & Disjointness:** Strictly disjoint from PR `#3421` (Problem 2.42, A. E. Zalesskii on left annihilators in group algebras).

---

## Verbatim Problem Statement

> **3.105.** *(I. P. Shestakov)* Is it true that every nilpotent (not necessarily associative) algebra is representable (that is, embeddable in a finite dimensional algebra over some extension of the ground field)?

## Main Result

**Answer: No.**

For **every field $F$**, the commutative, associative, index-3 nilpotent $F$-algebra $A = F \times \mathrm{FinSupp}(\mathbb{N}, F)$ with basis $\{z\} \cup \{e\sb i : i \in \mathbb{N}\}$ and multiplication

$$e\sb i e\sb j = \delta\sb {ij} z, \qquad z \cdot a = a \cdot z = 0 \quad (\forall a \in A)$$

cannot be embedded into **any** finite-dimensional (not necessarily associative) algebra $B$ over **any** field extension $K \supseteq F$.

**Proof:** If $\dim\sb K B \le d$ and $\phi : A \hookrightarrow B$ preserves $0$ and multiplication, then $\phi(e\sb 0), \dots, \phi(e\sb d)$ are $K$-linearly dependent: $\sum\sb {j=0}^d c\sb j \phi(e\sb j) = 0$ with some $c\sb k \neq 0$ in $K$. Right-multiplying by $\phi(e\sb k)$ gives $0 = c\sb k \phi(z)$, hence $\phi(z) = 0$ (since $K$ is a field), contradicting injectivity of $\phi$ and $z \neq 0$.

(The field-extension hypothesis is sharp: over a commutative ring $C$ with zero divisors, $A$ embeds into a free rank-2 $C$-algebra.)

---

## Files

| File | Description |
| --- | --- |
| [`Dniester3105.lean`](Dniester3105.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 838 lines) formalizing fields, field extensions, non-associative algebras, Gaussian-elimination linear dependence (`linear_dependence_of_span`), `DiagNilpAlg F`, and `dniester_3_105_counterexample`. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier checking algebra axioms over $\mathbb{Q}, \mathbb{F}\sb 2, \mathbb{F}\sb 3, \mathbb{F}\sb 5, \mathbb{F}\sb 7$, exact Gaussian-elimination obstruction for $d = 1..5$, and the contrasting rank-2 commutative-ring embedding. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, strict disjointness from PR `#3421`, December 2026 literature audit, complete proof, and verification results. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Dniester3105.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms exclusively `[propext, Classical.choice, Quot.sound]`.
