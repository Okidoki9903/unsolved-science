# FORM-21946: Complete Resolution of the Open Problems in Kanade–Kurşungöz–Russell (2017)

**Target Paper:** S. Kanade, K. Kurşungöz, and M. Russell, "An open problem of Corteel, Lovejoy, and Mallet", in Analytic Number Theory, Modular Forms and $q$-Hypergeometric Series (in honor of Krishna Alladi's 60th birthday), Springer Proc. Math. Stat. 221 (2017), pp. 343–370.
**Verbatim Source Verified:** Local copy `paper.pdf` downloaded from `https://research.sabanciuniv.edu/33346/1/KKR_-_An_open_question_of_Corteel_Lovejoy_and_Mallet-rev4.pdf` (27 pages, 384,481 bytes).
**Verdict:** `SOLVED_COMPLETE` (complete formal proof of both explicit unproved mathematical open problems stated in Sections 2 and 3 of the paper, plus necessity of $d \in \{1, 2\}$ for Theorem 2.1 and Corollary 2.1).

---

## 1. Literature Audit (through December 2026)

1. **Origin of the paper's title:** Corteel, Lovejoy, and Mallet (*J. Number Theory* 128, 2008) ended their paper by asking about the combinatorial merit of the multi-parameter $q$-series $J_{k,a,d}(y; x; q)$ for $d \ge 3$.
2. **What Kanade–Kurşungöz–Russell (2017) proved:** They embedded $H_{k,a,d}$ into a family $H_{k,a,d}^s(y; x; q)$ ($0 \le s \le d-1$) and proved Theorem 2.1 and Corollary 2.1 for $d \in \{1, 2\}$, giving overpartition generating-function interpretations for $H_{k,a,d}^s(y; xq; q)$ and $J_{k,a,d}^s(y; x; q)$, together with a constructive derivation in Section 3 and computer explorations for $k=5, d=3$ in Section 4.
3. **Explicit open mathematical problems left unproved in KKR (2017):**
   - **Open Problem 1 (Section 2, p. 11, immediately above eq. (2.9)):**
     > "The expression inside brackets in the last two lines vanishes for $s = 0$ or $2s = d$, i.e. $2s \equiv 0 \pmod d$. **Empirical evidence suggests that $H_{k,0,d}^s(y; xq; q)$ is nonzero in all other cases, but we do not have a proof of this.** So we have to be content with saying $H_{k,0,d}^s(y; xq; q) = 0$ if $2s \equiv 0 \pmod d$."
   - **Open Problem 2 (Section 3, p. 20, end of Section 3):**
     > "Now one can use a computer algebra system to examine the difference of the expressions in curly braces [in $Q_1^s(x)$ and $Q_{k-s}^0(xq)$ on p. 19]. Their difference is zero for $d = 1, 2$ and all corresponding $s$. It is empirically nonzero for $d \ge 3$ and various $s$. This ends the construction along with the proof of Corollary 2.1. **It should be possible to examine the aforementioned differences, and prove that the condition $d = 1, 2$ in the results is not only sufficient, but also necessary.**"
   - Note: Section 5 also lists four open-ended exploratory research directions, such as studying linear combinations of $F_i$ or automating §3 in computer algebra; those are open-ended programs rather than specific conjectures.
4. **Literature search through December 2026:** Web and arXiv searches for follow-up papers citing KKR (2017) or addressing `H_{k,0,d}^s`, `Q_1^s(x) = Q_{k-s}^0(xq)`, or the necessity of $d \in \{1, 2\}$ found **zero prior proofs or disproofs** of Open Problems 1 and 2.

---

## 2. Summary of Main Results Proved

All series live natively in the formal power series ring $\mathbb{Z}[[q, y]][[x]]$ (after clearing $q^{dn}$ between $\bar{c}_n$ / $\mathcal{C}_n$ and the inner brackets, every $q$-exponent is nonnegative for all $k \ge d \ge 1$, $0 \le s < d$, $n \ge 0$).

### Theorem 1 — Complete Resolution of Open Problem 1 (Section 2, p. 11)
For all integers $k \ge 1$, $1 \le d \le k$, $0 \le s < d$:
1. **Exact leading $x$-term (`H_k0d_s_lead_coeff`):** When $1 \le s < d$, the $n = 0$ summand vanishes identically ($B_0 = 0$) and every $n \ge 2$ summand has $x$-order $\ge 2(k+1-d) > k+1-d$. Thus $[x^{k+1-d}] H_{k,0,d}^s(y; xq; q)$ comes exclusively from $n = 1$ and satisfies

$$
(1 - q^d) \cdot [x^{k+1-d}] H_{k,0,d}^s(y; xq; q) = (1 + y)\big(q^{2k+2-2d+s} - q^{2k+2-d-s}\big).
$$

2. **Exact vanishing characterization (`H_k0d_s_eq_zero_iff`):**

$$
H_{k,0,d}^s(y; xq; q) = 0 \iff 2s \equiv 0 \pmod d.
$$

   Precision remark: at the degenerate specialization $y = -1$, the factor $(1 + y)$ vanishes for all $n \ge 1$ so $H_{k,0,d}^s(-1; xq; q) = 0$ identically; as a formal series in $(x, y, q)$ or for any $y \ne -1$, including $y = 0$, the equivalence is exact.

### Theorem 2 — Complete Resolution of Open Problem 2 (Section 3, p. 20)
Let $q^{dn}\Delta_n(d, s; x, y, q)$ denote the shifted difference of the curly-brace expressions in $Q_1^s(x) - Q_{k-s}^0(xq)$ (p. 19, using the true p. 18 bracket $(1 - (xq)^{d-s})$, correcting the typographical slip $(1 - (xq)^d)$ on p. 19).
1. **Term-by-term curly-brace characterization (`Delta_n_all_zero_iff`):** For all $d \ge 1$, $0 \le s < d$:

$$
\big(\forall n \ge 0,\; \Delta_n(d, s) = 0\big) \iff d \in \{1, 2\}.
$$

   Specifically, $\Delta_0(d, s) = 0$ always; for $d \in \{1, 2\}$, $\Delta_n(d, s) = 0$ for all $n \ge 0$; for every $d \ge 3$ and **every** $0 \le s < d$, $\Delta_1(d, s) \ne 0$, witnessed by:
   - Case 1 ($s + 1 < d$ and $2s \ne d - 2$): $[x^0 q^{d-s} y^0](q^d \Delta_1) = +1 \ne 0$;
   - Case 2 ($s = d - 1$): $[x^1 q^3 y^1](q^d \Delta_1) = +1 \ne 0$;
   - Case 3 ($2s = d - 2$, $d \ge 4$ even): $[x^1 q^{s+4} y^1](q^d \Delta_1) = +1 \ne 0$.
2. **Full series initial condition (`Q1_minus_Qks_lead_coeff`, `Q1_eq_Qk_s0_iff`, `Q1_eq_Qks_all_iff`):** For all $k \ge d \ge 1$ and $s + 1 < d$:

$$
(1 - q^d) \cdot [x^{k+1-d}]\big(Q_1^s(x) - Q_{k-s}^0(xq)\big) = (1 + y)\big(q^{2k+3-2d+s} - q^{2k+1-d-s}\big).
$$

   In particular, for all $k \ge d \ge 1$:

$$
Q_1^0(x) = Q_k^0(xq) \iff \big(\forall s < d,\; Q_1^s(x) = Q_{k-s}^0(xq)\big) \iff d \in \{1, 2\}.
$$

### Theorem 3 — Necessity of $d \in \{1, 2\}$ in Theorem 2.1 and Corollary 2.1
- **`theorem21_necessity`:** If $H_{k,a,d}^s(y; xq; q)$ coincides with a combinatorial family ${}_d\bar{\mathcal{B}}_{k,a}^s(y; x; q)$ satisfying (2.1)–(2.2) at $(1,0), (k,0), (k-1,0)$, subtracting (2.1) from (2.10) at $a=1, s=0$ forces $H_{k,0,d}^{1 \bmod d}(y; xq; q) = 0$, which by Theorem 1 forces $d \in \{1, 2\}$.
- **`corollary21_necessity`:** If $Q_a^s(x) = J_{k,a,d}^s(y; x; q)$ satisfies the combinatorial initial condition (3.6) at $s = 0$, then $Q_1^0(x) = Q_k^0(xq)$, which by Theorem 2 forces $d \in \{1, 2\}$.

---

## 3. Formalization & Independent Verification

- **Lean 4 file:** `CorteelLovejoyMallet.lean` (1,410 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero banned tokens, zero warnings).
- **Compiler command:**
  ```bash
  lean CorteelLovejoyMallet.lean
  ```
  Exit code `0`, with `#print axioms` reporting **only standard axioms** `[propext, Classical.choice, Quot.sound]` for all seven main theorems:
  - `CorteelLovejoyMallet.H_k0d_s_eq_zero_iff`
  - `CorteelLovejoyMallet.H_k0d_s_lead_coeff`
  - `CorteelLovejoyMallet.Delta_n_all_zero_iff`
  - `CorteelLovejoyMallet.Q1_eq_Qk_s0_iff`
  - `CorteelLovejoyMallet.Q1_eq_Qks_all_iff`
  - `CorteelLovejoyMallet.theorem21_necessity`
  - `CorteelLovejoyMallet.corollary21_necessity`
- **Independent Python verifier:** `verify_all.py` (portable stdlib-only exact integer power series arithmetic in $\mathbb{Z}[[q, y]][[x]]$) — verified all 55 triples $(k, d, s)$ for Theorem 1 ($2 \le k \le 6$), all 36 pairs $(d, s)$ for Theorem 2a ($1 \le d \le 8$), all 20 pairs $(k, d)$ for Theorem 2b/2c ($2 \le k \le 6$), and Lean 4 source hygiene. Exit code `0`, `ALL VERIFICATIONS PASSED.`
