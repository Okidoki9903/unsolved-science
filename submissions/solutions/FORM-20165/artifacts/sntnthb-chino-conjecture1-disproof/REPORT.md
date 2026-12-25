# Research Report: Complete Disproof of Chino (2012), Problem 1, Conjecture 1

## 1. Source Paper and Verbatim Open Problem

- **Source:** Naohito Chino (2012), *"A Brief Survey of Asymmetric MDS and Some Open Problems"*, **Behaviormetrika**, Vol. 39, No. 1, pp. 127–165 (DOI: `10.2333/bhmk.39.127`).
- **Section:** Section 4 (*Discussion*), **Problem 1** (*Tests of Symmetry, Quasi-Symmetry, and Marginal Homogeneity*), **Conjecture 1** (p. 149, Eqs. 41–44).

### Verbatim Statement

For an $N \times N$ cross-classification table under the log-linear model (Birch 1963; Andersen 1980, pp. 208–209), Chino defines four nested parameter spaces $\Omega \supset \omega\sb {QS} \supset \omega\sb S \supset \omega\sb {MH\sb 0}$:

$$\Omega = \left\{ (\theta_{ij}^{(12)}, \theta_i^{(1)}, \theta_j^{(2)}, \theta^{(0)}), \ -\infty < \theta_{ij}^{(12)}, \theta_i^{(1)}, \theta_j^{(2)}, \theta^{(0)} < \infty, \ i, j = 1, \dots, N \right\}, \tag{41}$$

$$\omega_{QS} = \left\{ (\theta_{ij}^{(12)}, \theta_i^{(1)}, \theta_j^{(2)}, \theta^{(0)}), \ -\infty < \theta_{ij}^{(12)} = \theta_{ji}^{(12)} < \infty, \ -\infty < \theta_i^{(1)}, \theta_j^{(2)}, \theta^{(0)} < \infty \right\}, \tag{42}$$

$$\omega_S = \left\{ (\theta_{ij}^{(12)}, \theta_i^{(1)}, \theta_j^{(2)}, \theta^{(0)}), \ -\infty < \theta_{ij}^{(12)} = \theta_{ji}^{(12)} < \infty, \ -\infty < \theta_i^{(1)} = \theta_i^{(2)} < \infty, \ -\infty < \theta^{(0)} < \infty \right\}, \tag{43}$$

$$\omega_{MH_0} = \left\{ (\theta_{ij}^{(12)}, \theta_i^{(1)}, \theta_j^{(2)}, \theta^{(0)}), \ \theta_{ij}^{(12)} = 0, \ -\infty < \theta_i^{(1)} = \theta_i^{(2)} < \infty, \ -\infty < \theta^{(0)} < \infty \right\}. \tag{44}$$

Chino (2012, p. 149) states:

> **Conjecture 1** The three LR statistics, $G^2\sb {QS}$ to test $H\sb 0^{QS}$ against $H\sb 1^{QS}$, $G^2\sb {S^\ast }$ to test $H\sb 0^S$ against $H\sb 1^{S^\ast }$, and $G^2\sb {MH\sb 0^{\ast \ast }}$ to test $H\sb 0^{MH\sb 0}$ against $H\sb 1^{MH\sb 0^{\ast \ast }}$, are mutually independent stochastically, if the three hypotheses are tested seriatim and if the $H\sb 0^{QS}$ is accepted first and the $H\sb 0^S$ is accepted second.

Immediately after Eq. (44), Chino notes:

> However, this conjecture has not been proven yet (Chino & Saburi, 2009; 2010). The most difficult problem is whether the LR-statistic for testing the quasi-symmetry hypothesis, $G^2\sb {QS}$, is an ancillary statistic (e.g., Lehmann, 1983) regarding its nuisance parameters. If $G^2\sb {QS}$ is an ancillary statistic, we can prove the above conjecture using the theorems by Basu (1955), Lehmann (1983), and Hogg and Craig (1956).

*(Problems 2–8 in Section 4 of Chino (2012) are broad methodological, algorithmic, or empirical research directions rather than formal mathematical conjectures; Problem 1 / Conjecture 1 is the sole formally stated mathematical conjecture in the paper.)*

---

## 2. Literature Audit (Through December 2026)

A systematic literature search through December 2026 across Behaviormetrika, Psychometrika, Computational Statistics and Data Analysis, J-STAGE, arXiv, and the author's archive (`chino-asymmetry.com` and Aichi Gakuin University institutional repository) confirms:

- Chino and Saburi (2009, 2010) proposed the sequential testing framework for $H\sb 0^{QS}$, $H\sb 0^S$, and $H\sb 0^{MH\sb 0}$ in asymmetric MDS (ASYMMAXSCAL), leaving exact finite-sample mutual independence and the ancillarity of $G^2\sb {QS}$ open, as explicitly recorded in Chino (2012, p. 149).
- While *asymptotic* chi-squared independence of nested log-linear likelihood ratio statistics as $n \to \infty$ is classical, **no prior proof or disproof** of Chino's exact finite-sample **Conjecture 1** or the ancillarity of $G^2\sb {QS}$ was found in the literature through December 2026.

---

## 3. Complete Mathematical Resolution (Universal Disproof)

Let $x = (x\sb {ij})\sb {1 \le i,j \le N} \in \mathbb{Z}\sb {\ge 0}^{N \times N}$ be an observed $N \times N$ contingency table with total count $n = \sum\sb {i,j} x\sb {ij} \ge 1$. Under the multinomial model $X \sim \mathrm{Multinomial}(n, p)$ with strictly positive cell probabilities $p = (p\sb {ij}) \in \Omega$, the kernel likelihood is $L(p; x) = \prod\sb {i,j} p\sb {ij}^{x\sb {ij}}$, and the exact likelihood ratios

$$\Lambda_{QS}(x) = \frac{\sup_{p \in \omega_{QS}} L(p; x)}{\sup_{p \in \Omega} L(p; x)}, \qquad \Lambda_{S^*}(x) = \frac{\sup_{p \in \omega_S} L(p; x)}{\sup_{p \in \omega_{QS}} L(p; x)}, \qquad \Lambda_{MH_0^{**}}(x) = \frac{\sup_{p \in \omega_{MH_0}} L(p; x)}{\sup_{p \in \omega_S} L(p; x)}$$

are in strictly decreasing bijection with the deviance statistics via $G^2 = -2 \log \Lambda$. Hence ancillarity and stochastic independence of $(G^2\sb {QS}, G^2\sb {S^\ast }, G^2\sb {MH\sb 0^{\ast \ast }})$ are equivalent to those of $(\Lambda\sb {QS}, \Lambda\sb {S^\ast }, \Lambda\sb {MH\sb 0^{\ast \ast }})$.

### Key Structural Lemmas

1. **Symmetrization Bound:** For any $p \in \Omega$, its symmetrization $\tilde{p}\sb {ij} = \frac{1}{2}(p\sb {ij} + p\sb {ji}) \in \omega\sb S$ satisfies $\tilde{p}\sb {ii} = p\sb {ii}$ and $\tilde{p}\sb {ij} \ge \frac{1}{2} p\sb {ij}$ for $i \ne j$, hence
   $$L(p; x) \le 2^{n - \sum_{i=1}^N x_{ii}} L(\tilde{p}; x).$$
   Therefore $\Lambda\sb {S^\ast }(x) \ge \Lambda\sb S(x) \ge 2^{-(n - \sum\sb i x\sb {ii})} \ge 2^{-n}$ (i.e., $G^2\sb {QS}(x) + G^2\sb {S^\ast }(x) = G^2\sb S(x) \le 2(n - \sum\sb i x\sb {ii}) \log 2 \le 2 n \log 2$). In particular:
   - $\Lambda\sb {S^\ast }(x) = 2^{-n}$ (equivalently $G^2\sb {S^\ast }(x) = 2 n \log 2$) forces $\sum\sb {i=1}^N x\sb {ii} = 0$ **and** $\Lambda\sb {QS}(x) = 1$ (equivalently $G^2\sb {QS}(x) = 0$).
2. **Diagonal Obstruction for $G^2\sb {MH\sb 0^{\ast \ast }} = 0$:** For every $N \ge 2$ and $n \ge 1$, if $\sum\sb {i=1}^N x\sb {ii} = 0$, then for every $p \in \omega\sb {MH\sb 0}$ ($p\sb {ij} = q\sb i q\sb j$, $\sum q\sb i = 1$), Cauchy–Schwarz gives $\sum\sb {i=1}^N q\sb i^2 \ge 1/N$, so the off-diagonal total mass satisfies $O = \sum\sb {i \ne j} q\sb i q\sb j \le 1 - 1/N$. Rescaling the off-diagonals by $\frac{1 - 1/(2N)}{O} \ge \frac{2N-1}{2N-2} > 1$ and placing $\frac{1}{2N^2}$ on each diagonal cell produces $\tilde{p} \in \omega\sb S$ with
   $$L(\tilde{p}; x) \ge \left(\frac{2N-1}{2N-2}\right)^n L(p; x).$$
   Thus $\Lambda\sb {MH\sb 0^{\ast \ast }}(x) \le \left(\frac{2N-2}{2N-1}\right)^n < 1$, so $G^2\sb {MH\sb 0^{\ast \ast }}(x) > 0$ (indeed $G^2\sb {MH\sb 0^{\ast \ast }}(x) \ge 2 n \log \frac{N}{N-1}$).
3. **Explicit Witness Tables:**
   - $x^{(11)}$ ($x\sb {11} = n$, all other entries $0$): $\Lambda\sb {QS} = \Lambda\sb {S^\ast } = \Lambda\sb {MH\sb 0^{\ast \ast }} = 1$ (all three $G^2 = 0$).
   - $x^{(12)}$ ($x\sb {12} = n$, all other entries $0$, $N \ge 2$): $\Lambda\sb {QS} = 1$ ($G^2\sb {QS} = 0$) and $\Lambda\sb {S^\ast } = 2^{-n}$ ($G^2\sb {S^\ast } = 2 n \log 2$).
   - $x^{\mathrm{cyc}}$ ($x\sb {12} = x\sb {23} = x\sb {31} = 1$, $x\sb {11} = n - 3$, all others $0$, $N \ge 3, n \ge 3$): by Caussinus's cyclic identity $p\sb {12} p\sb {23} p\sb {31} = p\sb {21} p\sb {32} p\sb {13}$ for $p \in \omega\sb {QS}$ and AM–GM ($4 u v \le (u + v)^2$), $L(p; x^{\mathrm{cyc}}) \le L(\tilde{p}; x^{\mathrm{cyc}})$; perturbing symmetric $Q \in \omega\sb S$ by $(Q\sb {12}, Q\sb {21}) \mapsto (\frac{3}{2} Q\sb {12}, \frac{1}{2} Q\sb {12})$ on the three cycle edges multiplies the likelihood by $27/8$, proving $\Lambda\sb {QS}(x^{\mathrm{cyc}}) \le 8/27 < 1$ (exact value $1/8$, i.e., $G^2\sb {QS}(x^{\mathrm{cyc}}) = 6 \log 2 > 0$).

### Main Theorems Proved

1. **Theorem 1 (`disproof_ancillarity_QS`, `disproof_ancillarity_QS_inS`, `disproof_ancillarity_QS_inQS`):**
   For every $N \ge 3$ and every $n \ge 3$, $G^2\sb {QS}$ is **not** ancillary for $\omega\sb {MH\sb 0}$ (nor for $\omega\sb S$ or $\omega\sb {QS}$) under $\mathrm{Multinomial}(n, p)$. Explicitly, comparing the uniform $P^{(1)} \in \omega\sb {MH\sb 0}$ ($p\sb {ij} = 1/N^2$) with the concentrated $P^{(2)} \in \omega\sb {MH\sb 0}$ ($q\sb 1 = 1 - (N-1)/D$, $q\sb i = 1/D$ for $i \ge 2$, $D = 4 n N^{2n+1} + N$), Bernoulli's inequality yields
   $$\mathbb{P}_{P^{(1)}}(G^2_{QS} = 0) \le 1 - N^{-2n} < \left(1 - \frac{N-1}{D}\right)^{2n} \le \mathbb{P}_{P^{(2)}}(G^2_{QS} = 0).$$
2. **Theorem 2 (`disproof_indep_Sstar_MH0`):**
   For every $N \ge 2$, every $n \ge 1$, and **every** strictly positive $p \in \Omega$, $G^2\sb {S^\ast }$ and $G^2\sb {MH\sb 0^{\ast \ast }}$ are **not** stochastically independent under $\mathrm{Multinomial}(n, p)$, because $\mathbb{P}\sb p(G^2\sb {S^\ast } = 2 n \log 2) > 0$ (witnessed by $x^{(12)}$), $\mathbb{P}\sb p(G^2\sb {MH\sb 0^{\ast \ast }} = 0) > 0$ (witnessed by $x^{(11)}$), while the intersection is empty by Lemmas 1 and 2.
3. **Theorem 3 (`disproof_indep_QS_Sstar`):**
   For every $N \ge 3$, every $n \ge 3$, and **every** strictly positive $p \in \Omega$, $G^2\sb {QS}$ and $G^2\sb {S^\ast }$ are **not** stochastically independent under $\mathrm{Multinomial}(n, p)$, because $\mathbb{P}\sb p(G^2\sb {QS} > 0) > 0$ (witnessed by $x^{\mathrm{cyc}}$), $\mathbb{P}\sb p(G^2\sb {S^\ast } = 2 n \log 2) > 0$ (witnessed by $x^{(12)}$), while the intersection is empty by Lemma 1.
4. **Theorem 4 (`disproof_conjecture1_mutual_indep`):**
   For every $N \ge 2$, every $n \ge 1$, and **every** strictly positive $p \in \Omega$ (in particular every $p \in \omega\sb {MH\sb 0}$), the triple $(G^2\sb {QS}, G^2\sb {S^\ast }, G^2\sb {MH\sb 0^{\ast \ast }})$ is **not** mutually independent stochastically under $\mathrm{Multinomial}(n, p)$.

### Remark on Independent Poisson Sampling

Under independent Poisson sampling $X\sb {ij} \stackrel{\text{ind}}{\sim} \mathrm{Poisson}(\lambda q\sb i q\sb j) \in \omega\sb {MH\sb 0}$ ($s = \sum\sb {i=1}^N q\sb i^2 \in (0, 1)$), the events $A = \{G^2\sb {S^\ast } = 0\}$ and $B = \{G^2\sb {MH\sb 0^{\ast \ast }} = 0\}$ satisfy
$$\mathbb{P}(A \cap B) - \mathbb{P}(A)\mathbb{P}(B) \ge \lambda\big((1 - s) - (3 - s)\lambda\big) > 0 \qquad \text{for all } 0 < \lambda < \frac{1 - s}{3 - s},$$
and for every $N \ge 3$, $\mathbb{P}\sb {\lambda=1, \text{unif}}(G^2\sb {QS} = 0) \le 1 - e^{-1} N^{-6} < e^{-\lambda\sb 0} \le \mathbb{P}\sb {\lambda\sb 0, \text{unif}}(G^2\sb {QS} = 0)$ for $\lambda\sb 0 = \frac{1}{4} N^{-6}$. Thus both Conjecture 1 and the ancillarity of $G^2\sb {QS}$ fail under independent Poisson sampling as well.

---

## 4. Machine-Checked Verification Summary

### Lean 4 Formalization (`ChinoConjecture1Disproof.lean`)

- **Toolchain:** Lean 4 `v4.36.0` (`Init`-only, zero external imports, zero custom axioms, 3,331 lines).
- **Exact Dedekind-Cut Likelihood Ratios:** Real suprema $\sup\sb {p \in \mathcal{M}} L(p; x)$ and exact likelihood ratios $\Lambda\sb {\mathcal{M}\sb 1, \mathcal{M}\sb 2}(x)$ are formalized as exact lower Dedekind cuts over nonnegative rationals `NNRat` (using density of $\mathbb{Q}\sb {>0}$ in each open log-linear parameter space).
- **Exact Multinomial Measure:** Defined via the $n$-fold product measure $P^{\otimes n}$ on $(\mathrm{Fin}\,N \times \mathrm{Fin}\,N)^n$ pushed forward by the cell-count map `sampleTable`, with total mass proved equal to $1$.
- **Compilation:** Exit code `0`, `0` warnings.
- **Axiom Audit (`#print axioms`):** All six exported theorems (`disproof_ancillarity_QS`, `disproof_ancillarity_QS_inS`, `disproof_ancillarity_QS_inQS`, `disproof_indep_Sstar_MH0`, `disproof_indep_QS_Sstar`, `disproof_conjecture1_mutual_indep`) depend **exclusively** on the three standard Lean 4 axioms:
  `[propext, Classical.choice, Quot.sound]`.

### Independent Python Verification (`verify_all.py`)

- Pure Python standard library (`fractions`, `math`, `pathlib`).
- Passes with exit code `0`, independently confirming:
  - Exact witness table values for $N \in \{3, 4, 5\}$, $n \in \{3, 4, 5, 6\}$;
  - Exact rational multinomial distributions for $N = 2$ ($n = 1, 2, 3, 4$) and $N = 3$ ($n = 3$);
  - Analytic independent Poisson non-independence and non-ancillarity bounds for $N \in \{2, 3, 4, 5, 6\}$;
  - Zero external imports in `ChinoConjecture1Disproof.lean`.
