# Complete Negative Resolution of Lyapin's Notebook Problems 3.2 and 3.3

**Status:** `SOLVED_COMPLETE` (both Problem 3.2 and Problem 3.3 completely disproved and machine-checked in standalone Lean 4 `v4.36.0`)  
**Source:** S. Bershadsky, S. Kublanovsky, G. Mashevitzky (eds.), *The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory*, `arXiv:2604.04763` (April 2026), Section 3 (*Endomorphisms*), Problems 3.2 and 3.3.

---

## 1. Verbatim Problem Statements

From Section 3 of `arXiv:2604.04763`:

> Let $K$ be a class of semigroups. For each natural number $n$, denote by $`f_K(n)`$ the minimal number of endomorphisms among all finite semigroups from $K$ having at least $n$ elements. The function $`f_K(n)`$ is called the **endomorphic function** of the class $K$. A class $K$ is called **endomorphic** if its endomorphic function is unbounded. In particular, we are interested in endomorphic varieties of semigroups.

> **Problem 3.2 (S. Kublanovsky).** Is it true that for every variety of commutative semigroups its endomorphic function is identical?  
> The variety of commutative semigroups is endomorphic (see [kubl]).

> **Problem 3.3 (S. Kublanovsky).** Is it true that for any endomorphic variety of semigroups its endomorphic function is identical?

---

## 2. Literature Audit (through December 2026)

A systematic literature audit was conducted across arXiv, MathSciNet/zbMATH references, and semigroup theory publications through December 2026:

- S. I. Kublanovsky, *Endomorphisms of finite semigroups*, in *Associative Actions*, Leningrad. Gos. Ped. Inst., Leningrad, 1983, pp. 65–75 (MR734514): introduced the endomorphic function $`f_K(n)`$, proved that the minimum number of endomorphisms of a finite semigroup of order $\ge 4$ is $4$ (answering Dlab–Neumann 1969), and proved that the variety of commutative semigroups is endomorphic.
- A. A. Borisov, *On the smallest number of endomorphisms of a finite commutative semigroup*, Modern Algebra 8(28), Rostov-on-Don, 2010, pp. 13–17: proved that every finite commutative semigroup with more than $4$ elements has at least $5$ endomorphisms.
- *The Lyapin's notebook* (`arXiv:2604.04763`, April 2026) explicitly lists Problems 3.2 and 3.3 as open. No prior proof or disproof of Problems 3.2 or 3.3 appears in the literature through December 2026.

---

## 3. Mathematical Resolution

The answer to **both Problem 3.2 and Problem 3.3 is NO**, under every conceivable mathematical reading of the phrase "its endomorphic function is identical":

- **Reading A** (Identity function, $`f_K(n) = n`$ for all $n \ge 1$ — the direct translation of Russian "тождественная"): False for both Problem 3.2 and Problem 3.3.
- **Reading B** (Uniformity, $`f_{K_1} = f_{K_2}`$ across all varieties of commutative semigroups / all endomorphic varieties): False for both Problem 3.2 and Problem 3.3.
- **Reading C** (Asymptotic equivalence up to constant or polynomial factors): False even within varieties of commutative semigroups.

### 3.1. Exact Endomorphic Function of the Zero-Semigroup Variety $\mathcal{Z} = [xy = zw]$

Consider the variety of **zero (null) semigroups** defined by the single identity $xy = zw$. Since $xy = zw$ implies $xy = yx$, $\mathcal{Z}$ is a variety of commutative semigroups.

**Theorem 1.** For every integer $m \ge 1$ and every zero semigroup $S \in \mathcal{Z}$ of cardinality $m$:

$$
|\mathrm{End}(S)| = m^{m-1}.
$$

*Proof.* Since $m \ge 1$, pick any element $`x_0 \in S`$ and set $`c = x_0 x_0`$. By $xy = zw$, every product in $S$ equals $c$. A map $\varphi : S \to S$ is an endomorphism of $S$ if and only if $\varphi(c) = c$:
- If $\varphi \in \mathrm{End}(S)$, then $\varphi(c) = \varphi(c \cdot c) = \varphi(c) \cdot \varphi(c) = c$.
- Conversely, if $\varphi(c) = c$, then for all $x, y \in S$, $\varphi(xy) = \varphi(c) = c = \varphi(x)\varphi(y)$.

Since the remaining $m - 1$ elements of $S \setminus \{c\}$ may be mapped independently to any of the $m$ elements of $S$, there is a bijection $\mathrm{End}(S) \simeq (S \setminus \{c\} \to S)$, giving $|\mathrm{End}(S)| = m^{m-1}$. $\square$

**Theorem 2.** The exact endomorphic function of $\mathcal{Z}$ is

$$
f_{\mathcal{Z}}(n) = n^{n-1} \qquad (n \ge 1).
$$

In particular, $\mathcal{Z}$ is an **endomorphic** variety of commutative semigroups (as $n^{n-1} \ge n$ for all $n \ge 1$), and $`f_{\mathcal{Z}}(n) > n`$ for all $n \ge 3$ (with $`f_{\mathcal{Z}}(3) = 9 \neq 3`$).

*Proof.* For $1 \le n \le m$, $n^{n-1} \le m^{n-1} \le m^{m-1}$, so every $S \in \mathcal{Z}$ with $|S| = m \ge n$ satisfies $|\mathrm{End}(S)| = m^{m-1} \ge n^{n-1}$. Equality is attained at $m = n$ by the canonical zero semigroup on $\{0, \dots, n-1\}$ with $x \cdot y = 0$. $\square$

This already disproves **Reading A** for both Problem 3.2 and Problem 3.3.

### 3.2. Semilattice Variety $\mathcal{SL} = [x^2 = x,\; xy = yx]$

The variety $\mathcal{SL}$ of semilattices is a variety of commutative semigroups.

**Theorem 3.** Every finite semilattice $S$ of cardinality $m \ge 2$ satisfies $|\mathrm{End}(S)| \ge m + 1$, and the $2$-element chain $(\{0, 1\}, \min)$ has exactly $3$ endomorphisms (the two constant maps and the identity map; the transposition $0 \leftrightarrow 1$ fails $\varphi(0 \cdot 1) = \varphi(0) \cdot \varphi(1)$). Consequently:

$$
f_{\mathcal{SL}}(2) = 3 \qquad \text{and} \qquad f_{\mathcal{SL}}(n) \ge n + 1 \quad (n \ge 2).
$$

*Proof.* In any semilattice $S$ of size $m \ge 2$, every constant map $x \mapsto a$ ($a \in S$) is an endomorphism because $a \cdot a = a$, and the identity map $`\mathrm{id}_S`$ is an endomorphism distinct from every constant map (since $|S| \ge 2$). This gives $m + 1$ distinct endomorphisms. At $m = 2$, the $2$-element chain attains $|\mathrm{End}(S)| = 3$, forcing $`f_{\mathcal{SL}}(2) = 3`$. $\square$

Comparing $\mathcal{Z}$ and $\mathcal{SL}$ immediately disproves **Reading B** for Problem 3.2 already at $n = 2$:

$$
f_{\mathcal{Z}}(2) = 2 \neq 3 = f_{\mathcal{SL}}(2).
$$

### 3.3. Variety of All Commutative Semigroups $\mathbf{Comm} = [xy = yx]$

For every $n \ge 1$, the cyclic group $`C_n = (\mathbb{Z}/n\mathbb{Z}, +)`$ belongs to $\mathbf{Comm}$ and has exactly $n$ endomorphisms (namely $x \mapsto kx \bmod n$ for $k \in \{0, \dots, n-1\}$). Therefore:

$$
f_{\mathbf{Comm}}(n) \le n < n^{n-1} = f_{\mathcal{Z}}(n) \qquad \text{for all } n \ge 3.
$$

This establishes a super-exponential separation between two varieties of commutative semigroups, refuting **Readings B and C** for Problem 3.2.

### 3.4. Left-Zero Variety $\mathcal{L} = [xy = x]$

In any left-zero semigroup $S \in \mathcal{L}$ of cardinality $m \ge 1$, every function $\varphi : S \to S$ satisfies $\varphi(xy) = \varphi(x) = \varphi(x)\varphi(y)$, so $|\mathrm{End}(S)| = m^m$. Thus $\mathcal{L}$ is an endomorphic variety of semigroups with exact endomorphic function

$$
f_{\mathcal{L}}(n) = n^n \qquad (n \ge 1).
$$

Comparing the two proved endomorphic varieties $\mathcal{Z}$ and $\mathcal{L}$ gives

$$
f_{\mathcal{Z}}(n) = n^{n-1} < n^n = f_{\mathcal{L}}(n) \qquad \text{for all } n \ge 2,
$$

disproving **Reading B** (and **Reading A**, since $`f_{\mathcal{L}}(2) = 4 \neq 2`$) for Problem 3.3 completely from first principles.

---

## 4. Lean 4 Formalization and Verification Summary

The complete resolution is formalized from first principles in [`LyapinProblems3_2_3_3.lean`](LyapinProblems3_2_3_3.lean) (standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero warnings, exit code `0`).

### Theorem Map

| Lean 4 Declaration | Mathematical Statement |
|---|---|
| `fin_inj_le`, `fin_equiv_eq` | Pigeonhole principle and uniqueness of finite cardinality for `Fin` |
| `equivFunFin`, `equivFixing` | Constructive bijections `(Fin a → Fin b) ≃ Fin (b^a)` and fixing-a-point reduction |
| `zero_semigroup_endoCount` | Every zero semigroup on `Fin (m + 1)` has `(m + 1)^m` endomorphisms |
| `zeroVariety_endomorphicFn` | Exact endomorphic function `f_Z(n) = n^(n-1)` for all `n ≥ 1` |
| `zeroVariety_isEndomorphic` | `ZeroVariety` is an endomorphic variety |
| `leftZero_semigroup_endoCount` | Every left-zero semigroup on `Fin m` has `m^m` endomorphisms |
| `leftZeroVariety_endomorphicFn` | Exact endomorphic function `f_L(n) = n^n` for all `n ≥ 1` |
| `leftZeroVariety_isEndomorphic` | `LeftZeroVariety` is an endomorphic variety |
| `semilattice_endoCount_ge` | Every semilattice on `Fin m` (`m ≥ 2`) has at least `m + 1` endomorphisms |
| `twoChainSemilattice_endoCount` | The 2-element semilattice has exactly `3` endomorphisms |
| `semilattice_endomorphicFn_at_two` | `f_SL(2) = 3` for any endomorphic function of `SemilatticeVariety` |
| `cyclicGroup_endoCount` | `|End(C_{n+1})| = n + 1` for all `n ≥ 0` |
| `commVariety_endomorphicFn_le` | `f_Comm(n) ≤ n` for all `n ≥ 1` |
| `lyapin_3_2_and_3_3_disproof_readingA` | Disproof of Reading A (`f_K(n) = n`) for Problems 3.2 and 3.3 via `ZeroVariety` |
| `lyapin_3_2_disproof_readingB_SL` | Disproof of Reading B for Problem 3.2 via `f_Z(2) = 2 ≠ 3 = f_SL(2)` |
| `lyapin_3_2_disproof_readingB_Comm` | Super-exponential separation `f_Comm(n) < f_Z(n)` for all `n ≥ 3` |
| `lyapin_3_3_disproof_readingB` | Disproof of Reading B for Problem 3.3 via `f_Z(n) < f_L(n)` for all `n ≥ 2` |

### Axiom Check

Every main theorem depends strictly on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) — verified via `#print axioms` with zero custom axioms and zero unproved goals.

### Independent Python Verification

[`verify_all.py`](verify_all.py) (stdlib-only) independently verifies by brute-force enumeration:
- $`|\mathrm{End}(Z_m)| = m^{m-1}`$ for $m = 1, \dots, 5$,
- $`|\mathrm{End}(L_m)| = m^m`$ for $m = 1, \dots, 4$,
- exhaustive enumeration of all labeled semilattices on $m = 1, 2, 3$ elements confirming $`f_{\mathcal{SL}}(1) = 1`$, $`f_{\mathcal{SL}}(2) = 3`$, $`f_{\mathcal{SL}}(3) = 9`$,
- $`|\mathrm{End}(C_n)| = n`$ for $n = 1, \dots, 6$,
- full source-hygiene checks on both `LyapinProblems3_2_3_3.lean` and `REPORT.md`.
