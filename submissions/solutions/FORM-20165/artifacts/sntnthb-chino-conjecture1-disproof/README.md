# Disproof of Chino's Conjecture 1 (2012) on Sequential Likelihood Ratio Tests for Asymmetric MDS

This repository contains a complete, self-contained mathematical disproof and machine-checked Lean 4 formalization resolving **Problem 1, Conjecture 1** (and the associated ancillarity question for $G^2\sb {QS}$) from:

> Naohito Chino (2012), *"A Brief Survey of Asymmetric MDS and Some Open Problems"*, **Behaviormetrika**, Vol. 39, No. 1, pp. 127–165 (Section 4, Problem 1, Conjecture 1, p. 149).

## Exact Problem Statement

For an $N \times N$ square contingency table under the log-linear model (Birch 1963; Andersen 1980, pp. 208–209), Chino (2012, Eqs. 41–44, p. 149) defines four nested parameter spaces $\Omega \supset \omega\sb {QS} \supset \omega\sb S \supset \omega\sb {MH\sb 0}$:

- $\Omega$: unconstrained cell probabilities $p\sb {ij} > 0$, $\sum\sb {i,j} p\sb {ij} = 1$;
- $\omega\sb {QS}$: quasi-symmetry ($\theta\sb {ij}^{(12)} = \theta\sb {ji}^{(12)}$);
- $\omega\sb S$: symmetry ($\theta\sb {ij}^{(12)} = \theta\sb {ji}^{(12)}$ and $\theta\sb i^{(1)} = \theta\sb i^{(2)}$, i.e., $p\sb {ij} = p\sb {ji}$);
- $\omega\sb {MH\sb 0}$: symmetry with independence ($\theta\sb {ij}^{(12)} = 0$ and $\theta\sb i^{(1)} = \theta\sb i^{(2)}$, i.e., $p\sb {ij} = q\sb i q\sb j$).

Chino states **Conjecture 1** (p. 149):

> The three LR statistics, $G^2\sb {QS}$ to test $H\sb 0^{QS}$ against $H\sb 1^{QS}$, $G^2\sb {S^}$ to test $H\sb 0^S$ against $H\sb 1^{S^}$, and $G^2\sb {MH\sb 0^{}}$ to test $H\sb 0^{MH\sb 0}$ against $H\sb 1^{MH\sb 0^{}}$, are mutually independent stochastically, if the three hypotheses are tested seriatim and if the $H\sb 0^{QS}$ is accepted first and the $H\sb 0^S$ is accepted second.

Chino further identifies the central obstacle (p. 149):

> The most difficult problem is whether the LR-statistic for testing the quasi-symmetry hypothesis, $G^2\sb {QS}$, is an ancillary statistic (e.g., Lehmann, 1983) regarding its nuisance parameters.

## Summary of Results

We **disprove both claims universally** in finite samples:

1. Non-Ancillarity of $G^2\sb {QS}$ (`disproof_ancillarity_QS`, `disproof_ancillarity_QS_inS`, `disproof_ancillarity_QS_inQS`):
   For every table size $N \ge 3$ and every sample size $n \ge 3$, $G^2\sb {QS}$ (equivalently $\Lambda\sb {QS} = \exp(-\frac{1}{2} G^2\sb {QS})$) is **not** an ancillary statistic for $\omega\sb {MH\sb 0}$ (and hence not ancillary for $\omega\sb S$ or $\omega\sb {QS}$) under multinomial sampling $\mathrm{Multinomial}(n, p)$. The same holds under independent Poisson sampling for every $N \ge 3$.
2. **Universal Failure of Mutual Independence (Disproof of Conjecture 1)** (`disproof_indep_Sstar_MH0`, `disproof_indep_QS_Sstar`, `disproof_conjecture1_mutual_indep`):
   For every $N \ge 2$, every $n \ge 1$, and **every strictly positive cell probability matrix $p \in \Omega$ (in particular every $p \in \omega\sb {MH\sb 0} \subset \omega\sb S \subset \omega\sb {QS}$), the statistics $G^2\sb {S^}$ and $G^2\sb {MH\sb 0^{\ast }}$ are never** stochastically independent under $\mathrm{Multinomial}(n, p)$:
   $$\mathbb{P}_p(G^2_{S^*} = 2 n \log 2) > 0, \qquad \mathbb{P}_p(G^2_{MH_0^{**}} = 0) > 0, \qquad \mathbb{P}_p(G^2_{S^*} = 2 n \log 2 \land G^2_{MH_0^{**}} = 0) = 0.$$
   For every $N \ge 3$ and $n \ge 3$, $G^2\sb {QS}$ and $G^2\sb {S^}$ also fail to be stochastically independent for every $p \in \Omega$. Consequently, $(G^2\sb {QS}, G^2\sb {S^}, G^2\sb {MH\sb 0^{\ast }})$ are *never** mutually independent stochastically in finite samples (and likewise fail to be independent under independent Poisson sampling for all $N \ge 2$).

## Files

- `ChinoConjecture1Disproof.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalization of all four main disproof theorems.
- `verify_all.py` — Independent Python standard-library verification script checking witness tables, exact rational multinomial distributions for $N = 2, 3$, and independent Poisson bounds.
- `REPORT.md` — Detailed mathematical exposition, literature audit through December 2026, and formal verification summary.

## Verification

Compile the Lean 4 formalization:

```bash
lean ChinoConjecture1Disproof.lean
```

Run the independent Python verification:

```bash
python3 verify_all.py
```
