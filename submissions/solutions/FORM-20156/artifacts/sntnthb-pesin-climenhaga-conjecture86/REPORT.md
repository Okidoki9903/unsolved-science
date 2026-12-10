# FORM-20156 Technical Report: Complete Disproof of Conjecture 8.6 (Pesin & Climenhaga, 2010)

## 1. Source Specification & Verbatim Problem Statement

- **Title:** *Open problems in the theory of non-uniform hyperbolicity*
- **Authors:** Yakov Pesin and Vaughn Climenhaga
- **Publication:** *Discrete and Continuous Dynamical Systems* (DCDS), Vol. 27, No. 2 (2010), pp. 589–607
- **DOI:** `10.3934/dcds.2010.27.589`
- **Open-Access Author Copy:** `https://yakovpesin.com/surveys/open-problems.pdf`
- **Catalog ID:** `FORM-20156`
- **Resolution Status:** `SOLVED_PART` (Conjecture 8.6 completely disproved and formally verified in Lean 4; the remaining 9 open problems/conjectures in the survey remain open).

### Verbatim Statement of Conjecture 8.6 (Section 8.2, p. 20)

Context from Section 3 (p. 6–7), Section 7 (p. 16), and Section 8.2 (p. 18–20):
- $M$ is a compact smooth Riemannian manifold, $f : M \to M$ is a diffeomorphism, $U \subset M$ is a trapping region (a nonempty open set with $\overline{f(U)} \subset U$), and $\Lambda = \bigcap\sb {n \ge 0} f^n(U)$ is the associated topological attractor.
- If $f|\Lambda$ is uniformly partially hyperbolic ($T\sb y M = E^s(y) \oplus E^c(y) \oplus E^u(y)$ with uniform contraction on $E^s$, uniform expansion on $E^u$, and domination), $\Lambda$ is called a partially hyperbolic attractor (p. 6).
- For $x \in M$ and nonzero $v \in T\sb x M$, the forward upper Lyapunov exponent is $\chi^+(x, v) = \limsup\sb {n \to +\infty} \frac{1}{n} \log \|Df^n\sb x(v)\|$ (eq. 2.6, p. 4).
- Condition `(H)` (p. 16) is $\chi^+(x, v) \ne 0$ for $\mathrm{Leb}$-a.e. $x \in U$ and every $v \in T\sb x M \setminus \{0\}$.
- $\mu\sb n = \frac{1}{n} \sum\sb {k=0}^{n-1} f_\ast ^k m$ (eq. 3.2, p. 7), where $m$ is a probability measure supported on $U$ equivalent to Riemannian volume.

> **Conjecture 8.6** (p. 20). There exists a diffeomorphism $f : M \to M$ and a trapping region $U$ such that
> 1. the attractor $\Lambda$ is partially hyperbolic;
> 2. (H) fails in the strongest possible sense (for $\mathrm{Leb}$-a.e. $x \in U$, we have $\chi^+(x, v) = 0$ for every $v \in T\sb x M$);
> 3. any accumulation measure of the sequence of measures $\mu\sb n$ obtained from iterating a smooth measure under the dynamics of $f$ is a $u$-measure.

---

## 2. Literature Audit (Through December 2026)

A systematic audit of all 28 citing works indexed in OpenAlex (`W1966780936`) together with web/arXiv/Crossref searches through December 2026 yields the following status for all 10 numbered conjectures and problems in Pesin & Climenhaga (2010):

| # | Item | Page | Topic | Status (Dec 2026) |
|---|---|---|---|---|
| 1 | Conjecture 4.2 | p. 8 | Density of $\mathcal{H}$ in $\mathrm{Diff}^{1+\alpha}(M, \mu)$ | Open ($C^1$-density in $C^r$ known, $C^{1+\alpha}$-density open) |
| 2 | Conjecture 4.4 | p. 10 | Local residuality of $\mathcal{H}$ near $f$ with a.e. nonzero exponents | Open |
| 3 | Problem 4.6 | p. 11 | Ergodicity / stable ergodicity with mixed-sign central exponents | Open |
| 4 | Problem 4.7 | p. 11 | Perturbing $\dim E^c > 1$ to obtain all negative central exponents | Open |
| 5 | Problem 5.2 | p. 13 | Conjecture 4.4 for the Katok map | Open |
| 6 | Conjecture 7.1 | p. 17 | (H) holds on $U$ while every accumulation measure of $\mu\sb n$ has zero exponents | Open |
| 7 | Problem 7.2 | p. 17 | Additional conditions ensuring (H) implies hyperbolic/SRB physical measure | Open |
| 8 | Conjecture 7.3 | p. 17 | Accumulation measures hyperbolic while $\chi^+(x,v) = 0$ for Leb-a.e. $x \in U$ | Open |
| 9 | Problem 8.5 | p. 19 | Ergodicity / unique SRB / stable ergodicity on partially hyperbolic attractor with mixed-sign central exponents | Open |
| 10 | **Conjecture 8.6** | **p. 20** | **Partially hyperbolic attractor $\Lambda$ with $\chi^+(x,v) = 0$ for Leb-a.e. $x \in U$** | **DISPROVED HERE (no prior proof or disproof found through Dec 2026)** |

---

## 3. Complete Mathematical Disproof of Conjecture 8.6

**Theorem (Disproof of Conjecture 8.6).** Let $M$ be a compact smooth Riemannian manifold, $f : M \to M$ a $C^1$ diffeomorphism, and $U \subset M$ a nonempty trapping region ($\overline{f(U)} \subset U$) with topological attractor $\Lambda = \bigcap\sb {n \ge 0} f^n(U)$. Assume $\Lambda$ is uniformly partially hyperbolic:
1. If $\dim E^u \ge 1$ on $\Lambda$, then there exists $k \ge 1$ such that for **every** $x \in U$, there exists a nonzero vector $v \in T\sb x M$ with $\chi^+(x, v) \ge \frac{\log 2}{k} > 0$.
2. If $\dim E^s \ge 1$ on $\Lambda$, then there exists $k \ge 1$ such that for **every** $x \in U$, there exists a nonzero vector $v \in T\sb x M$ with $\chi^+(x, v) \le -\frac{\log 2}{k} < 0$.

In particular, conditions (1) and (2) of Conjecture 8.6 are mutually contradictory: no point $x \in U$ at all can satisfy $\chi^+(x, v) = 0$ for all $v \in T\sb x M \setminus \{0\}$. Hence Conjecture 8.6 is **false**.

### Proof

#### Step 1: Trapping-Region Convergence
Let $K\sb 0 = \overline{f(U)} \subset U$ and $K\sb n = f^n(K\sb 0)$ for $n \ge 0$. Since $f$ is a homeomorphism, each $K\sb n$ is closed, $f^{n+1}(U) \subset K\sb n \subset f^n(U)$, so $K\sb {n+1} \subset K\sb n$ and $\bigcap\sb {n \ge 0} K\sb n = \Lambda$. Given any open neighborhood $V \supset \Lambda$, the open sets $\{V\} \cup \{M \setminus K\sb n : n \ge 0\}$ cover the compact manifold $M$. Extracting a finite subcover $\{V, M \setminus K\sb {n\sb 1}, \dots, M \setminus K\sb {n\sb r}\}$ and setting $N\sb 0 = \max(n\sb 1, \dots, n\sb r)$ yields $K\sb {N\sb 0} \subset V$. Hence for $N = N\sb 0 + 1$,
$$f^n(x) \in V \qquad \text{for all } x \in U \text{ and all } n \ge N.$$

#### Step 2: Case 1 — Unstable Subbundle ($\dim E^u \ge 1$)
On $\Lambda$, write $T\sb y M = E^{cs}(y) \oplus E^u(y)$ ($E^{cs} = E^s \oplus E^c$) with projections $\pi^{cs}\sb y, \pi^u\sb y$. By uniform expansion on $E^u$ and domination of $E^u$ over $E^{cs}$, there exist $C, C' > 0$ and $\lambda, \theta \in (0, 1)$ such that for all $y \in \Lambda$, $n \ge 1$, $w \in E^{cs}(y)$, $u \in E^u(y)$:
$$\|u\| \le C \lambda^n \|Df^n_y(u)\|, \qquad \|Df^n_y(w)\| \cdot \|u\| \le C' \theta^n \|Df^n_y(u)\| \cdot \|w\|.$$
Choose $k \ge 1$ so that $C \lambda^k \le \frac{1}{8}$ and $C' \theta^k \le \frac{1}{4}$. Define $Q\sb y(v) = \|\pi^u\sb y(v)\|^2 - \|\pi^{cs}\sb y(v)\|^2$ on $T_\Lambda M$, and extend $Q$ continuously to a fiberwise quadratic form on $TM$ (via Tietze extension and a partition of unity).

For any $y \in \Lambda$ and any unit vector $v \in T\sb y M$ with $Q\sb y(v) \ge 0$:
- $\|\pi^u\sb y(v)\| \ge \|\pi^{cs}\sb y(v)\|$ and $1 = \|v\| \le \|\pi^u\sb y(v)\| + \|\pi^{cs}\sb y(v)\| \le 2\|\pi^u\sb y(v)\|$, so $\|\pi^u\sb y(v)\| \ge \frac{1}{2}$.
- Hence $\|Df^k\sb y(\pi^u\sb y(v))\| \ge 8 \|\pi^u\sb y(v)\| \ge 4$, and by domination $\|Df^k\sb y(\pi^{cs}\sb y(v))\| \le \frac{1}{4} \|Df^k\sb y(\pi^u\sb y(v))\|$.
- By $Df^k$-invariance of $E^{cs}, E^u$,
  $$Q_{f^k(y)}(Df^k_y(v)) \ge \frac{15}{16}\|Df^k_y(\pi^u_y(v))\|^2 \ge 15 > 0, \qquad \|Df^k_y(v)\| \ge \frac{3}{4}\|Df^k_y(\pi^u_y(v))\| \ge 3 > 2.$$

Since the unit sphere bundle projection $\pi : S(TM) \to M$ is open and closed (compact fiber $S^{d-1}$), the sets
$$V_1 = \{x \in M : \exists u \in S_x, Q_x(u) > 0\}, \qquad V_2 = \{x \in M : \forall v \in S_x,\; Q_x(v) < 0 \;\vee\; (Q_{f^k(x)}(Df^k_x(v)) > 0 \wedge \|Df^k_x(v)\| > 2)\}$$
are open neighborhoods of $\Lambda$, so $V = V\sb 1 \cap V\sb 2$ is an open neighborhood of $\Lambda$. By homogeneity, for every $x \in V$ and nonzero $w \in T\sb x M$ with $Q\sb x(w) \ge 0$, we have $Q\sb {f^k(x)}(Df^k\sb x(w)) \ge 0$ and $\|Df^k\sb x(w)\| \ge 2\|w\|$.

By Step 1, choose $N$ such that $f^n(U) \subset V$ for all $n \ge N$. For any $x \in U$, pick $w\sb 0 \in S\sb {f^N(x)}$ with $Q\sb {f^N(x)}(w\sb 0) > 0$ and set $v = (Df^N\sb x)^{-1}(w\sb 0) \ne 0$. By induction on $m \ge 0$, $\|Df^{N + mk}\sb x(v)\| \ge 2^m$.

To conclude $\neg(\chi^+(x, v) \le 0)$ without transcendental functions, set $\rho = (1 - \frac{1}{3k})^{-1} > 1$. By Bernoulli's inequality, $(1 - \frac{1}{3k})^k \ge \frac{2}{3}$, so $\rho^k \le \frac{3}{2}$. If $\chi^+(x, v) \le 0$, then eventually $\|Df^n\sb x(v)\| \le \rho^n$, giving $2^m \le \rho^{N + mk} \le \rho^N (3/2)^m$ and hence $(4/3)^m \le \rho^N$ for all large $m$, contradicting the Archimedean property.

#### Step 3: Case 2 — Dual Stable Subbundle ($\dim E^s \ge 1$)
Writing $T\sb y M = E^s(y) \oplus E^{cu}(y)$ and $Q^s\sb y(v) = \|\pi^s\sb y(v)\|^2 - \|\pi^{cu}\sb y(v)\|^2$ with $C\lambda^k \le \frac{1}{8}$ and $C'\theta^k \le \frac{1}{4}$, any unit vector $v \in S\sb y$ ($y \in \Lambda$) with $Q^s\sb {f^k(y)}(Df^k\sb y(v)) \ge 0$ satisfies $4\|\pi^{cu}\sb y(v)\| \le \|\pi^s\sb y(v)\|$, whence $\|\pi^s\sb y(v)\| \in [\frac{4}{5}, \frac{4}{3}]$, $Q^s\sb y(v) \ge \frac{3}{5} > 0$, and $\|Df^k\sb y(v)\| \le 2 \cdot \frac{1}{8}\|\pi^s\sb y(v)\| \le \frac{1}{3} < \frac{1}{2}$.

Passing to an open neighborhood $V \supset \Lambda$ and $N$ with $f^n(U) \subset V$ ($n \ge N$), for any $x \in U$ the closed sets $F\sb m = \{w \in S\sb {f^N(x)} : Q^s\sb {f^{N+mk}(x)}(Df^{mk}\sb {f^N(x)}(w)) \ge 0\}$ are nonempty and nested ($F\sb {m+1} \subset F\sb m$). By compactness of the fiber $S\sb {f^N(x)}$, there exists $w\sb 0 \in \bigcap\sb {m \ge 1} F\sb m$. Setting $v = (Df^N\sb x)^{-1}(w\sb 0) \ne 0$ yields $\|Df^{mk}\sb {f^N(x)}(w\sb 0)\| \le 2^{-m}$, and with $L = (\sup\sb {z \in M} \|Df\sb z\|)^k$ we obtain $\|Df^n\sb x(v)\| \le L \cdot 2^{-\lfloor (n-N)/k \rfloor}$ for all $n \ge N$. Taking $\rho = 1 - \frac{1}{3k} \in (0, 1)$ gives $2\rho^k \ge \frac{4}{3} > 1$, contradicting $\chi^+(x, v) \ge 0$. $\square$

---

## 4. Formal Verification in Lean 4 (`v4.36.0`) and Python

- **Lean file:** [`DisproofConjecture86.lean`](DisproofConjecture86.lean) (2,300 lines, `Init`-only, zero external imports, zero custom axioms, zero incomplete proofs).
- **Key verified theorems:**
  - `PesinClimenhaga2010.trapping_enters_neighborhood`
  - `PesinClimenhaga2010.SmoothDiffeo.disproof_conjecture_8_6_unstable`
  - `PesinClimenhaga2010.SmoothDiffeo.disproof_conjecture_8_6_stable`
- **Lean 4.36.0 `#print axioms` record (exit code 0, zero warnings):**
  ```text
  'PesinClimenhaga2010.trapping_enters_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound]
  'PesinClimenhaga2010.SmoothDiffeo.disproof_conjecture_8_6_unstable' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  'PesinClimenhaga2010.SmoothDiffeo.disproof_conjecture_8_6_stable' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  ```
- **Independent Python verification:** [`verify_all.py`](verify_all.py) (stdlib-only, exit code 0) verifies all exact rational bounds, a concrete partially hyperbolic attractor inside a trapping region $U = \mathbb{T}^2 \times (-1, 1)$ with $\mathrm{Leb}(\Lambda) = 0$, static hygiene of the Lean file, and Lean 4.36.0 compilation.
