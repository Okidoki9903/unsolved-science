# FORM-20199: Complete Resolution of Problems 8 and 9 of Bandura & Skaskiv (2015)

## 1. Source Paper and Disjointness

- **Problem ID:** `FORM-20199`
- **Source paper:** A. I. Bandura, O. B. Skaskiv, *"Open problems for entire functions of bounded index in direction"*, *Matematychni Studii*, Vol. 43, No. 1 (2015), pp. 103–109. DOI: `https://doi.org/10.15330/ms.43.1.103-109` (Diamond Open Access PDF retrieved directly via DOI from `http://matstud.org.ua/texts/2015/43_1/103-109.pdf`).
- **Disjointness from PR `#2365`:** PR `#2365` addresses *"Characterize testing sets for the directional index"* (Problems 10 and 12 of Bandura & Skaskiv 2015). Both Problem 10 and Problem 12 are completely excluded from this work. Here we resolve **Problem 8** (p. 106) and **Problem 9** (p. 107), which are strictly disjoint from testing sets.

---

## 2. December 2026 Literature Audit

We audited all 18 problems in Bandura & Skaskiv (2015) through December 2026 using:
1. O. B. Skaskiv, *"Progress in the open problems in theory of functions of bounded index"*, *Mat. Stud.* **49** (2018), no. 1, 109–112 (`doi:10.15330/ms.49.1.109-112`, read verbatim).
2. All 21 works citing `10.15330/ms.43.1.103-109` indexed in OpenAlex (`W2737191513`) through 2026.
3. Andriy Bandura's complete 2018–2026 OpenAlex publication record (`A5044515131`) and targeted web searches for Problems 8, 9, 11 (Conjecture 3), and 16 (Conjecture 4).

Summary of prior status of the 18 problems (2015–2026):
- **Problems 1–3 (PDEs):** Skaskiv (2018) noted initial conditions are required (citing Goldberg's counterexample $f(z\sb 1 z\sb 2)$ and $f(z\sb 1) + g(z\sb 2)$).
- **Problem 4 (ODE $w' = f(z,w)$):** Completely solved by Bandura, Skaskiv, Filevych (J. Appl. Math. Comput. Mech. **16**(2), 2017, 17–28).
- **Problem 6 (Conjecture 1):** Completely solved by Bandura (*Mat. Stud.* **47**(1), 2017, 27–32) and Bandura & Skaskiv (*Ukrain. Mat. J.* **69**(3), 2017, 500–508).
- **Problem 7 (Conjecture 2):** Partially solved in 2017 under the extra restriction $2 n(r\sb 2) r\sb 1 < r\sb 2 / \lambda\sb {\mathbf{b}}(r\sb 2)$.
- **Problems 10 & 12 (Testing / sufficient sets):** Excluded (addressed by PR `#2365`).
- **Problem 17:** Partially answered by Bandura (*Mat. Stud.* **44**(1), 2015, 107–112).
- **Problem 18 ($n \ge 3$ slice-bounded vs. direction-unbounded):** Partially solved for $L \equiv 1$ by I. M. Hural (Mat. Stud. **51**(1), 2019, 107–110).
- **Problems 8 and 9:** **Zero prior proof or disproof found in the literature through December 2026.**

---

## 3. Verbatim Problem Statements

Let $L: \mathbb{C}^n \to \mathbb{R}\sb +$ be a positive continuous function and $\mathbf{b} \in \mathbb{C}^n \setminus \{0\}$. An entire function $F(z)$, $z \in \mathbb{C}^n$, is of bounded $L$-index in direction $\mathbf{b}$ if there exists $m\sb 0 \in \mathbb{Z}\sb +$ such that for every $m \in \mathbb{Z}\sb +$ and every $z \in \mathbb{C}^n$,

$$
\frac{1}{m! L^m(z)} \left|\frac{\partial^m F(z)}{\partial \mathbf{b}^m}\right| \le \max \left\{ \frac{1}{k! L^k(z)} \left|\frac{\partial^k F(z)}{\partial \mathbf{b}^k}\right| : 0 \le k \le m\sb 0 \right\}. \tag{1}
$$

### Problem 8 (Bandura & Skaskiv 2015, p. 106, verbatim)

> **Problem 8.** Are there an entire function $F(z)$, a positive continuous function $L$ and unbounded domains $G\sb 1, G\sb 2$, $\overline{G\sb 1} \cup \overline{G\sb 2} = \mathbb{C}^n$, $G\sb 1 \cap G\sb 2 = \varnothing$ with the following properties: inequality (1) holds for all $z \in G\sb 1$, $\mathbf{b} = \mathbf{b}\sb 1$, inequality (1) holds for all $z \in G\sb 2$, $\mathbf{b} = \mathbf{b}\sb 2$, but inequality (1) does not hold for all $z \in G\sb 1$, $\mathbf{b} = \mathbf{b}\sb 2$, inequality (1) does not hold for all $z \in G\sb 2$, $\mathbf{b} = \mathbf{b}\sb 1$, i. e. $F$ is of bounded $L$-index in the direction $\mathbf{b}\sb 1$ in the domain $G\sb 1$ and $F$ is of bounded $L$-index in the direction $\mathbf{b}\sb 2$ in the domain $G\sb 2$, but $F$ is of unbounded $L$-index in the direction $\mathbf{b}\sb 2$ in the domain $G\sb 1$ and $F$ is of unbounded $L$-index in the direction $\mathbf{b}\sb 1$ in the domain $G\sb 2$?

### Problem 9 (Bandura & Skaskiv 2015, p. 107, verbatim)

> **Problem 9.** Are there numbers $a\sb 1, a\sb 2, c\sb 1, c\sb 2 \in \mathbb{C}$ and a function $F(z\sb 1, z\sb 2)$ such that $F(z\sb 1, z\sb 2)$ is of bounded $L$-index in a direction $\mathbf{b} = (b\sb 1, b\sb 2)$ but $F(a\sb 1 z\sb 1 + c\sb 1, a\sb 2 z\sb 2 + c\sb 2)$ is of unbounded $L$-index in the same direction $\mathbf{b} = (b\sb 1, b\sb 2)$?

---

## 4. Complete Proof of Problem 8 (Affirmative)

Let $n = 2$ (this immediately extends to any $n \ge 2$ by ignoring $z\sb 3, \dots, z\sb n$), and define:
- $F(z\sb 1, z\sb 2) := e^{z\sb 1 z\sb 2} = \sum\sb {j=0}^{\infty} \frac{z\sb 1^j z\sb 2^j}{j!}$ (entire on $\mathbb{C}^2$),
- $L(z\sb 1, z\sb 2) := \min(|z\sb 1|, |z\sb 2|) + 1$,
- $\mathbf{b}\sb 1 := (1, 0)$, $\mathbf{b}\sb 2 := (0, 1)$,
- $G\sb 1 := \{(z\sb 1, z\sb 2) \in \mathbb{C}^2 : |z\sb 2| < |z\sb 1|\}$, $G\sb 2 := \{(z\sb 1, z\sb 2) \in \mathbb{C}^2 : |z\sb 1| < |z\sb 2|\}$.

### Step 1: Weight regularity ($L > 0$, continuous, and $L \in Q^2\sb {\mathbf{b}}$)
Clearly $L(z\sb 1, z\sb 2) \ge 1 > 0$ and $L$ is continuous on $\mathbb{C}^2$. Moreover, $L \in Q^2\sb {\mathbf{b}}$ for every $\mathbf{b} = (b\sb 1, b\sb 2) \in \mathbb{C}^2 \setminus \{0\}$: letting $M\sb {\mathbf{b}} = \max(|b\sb 1|, |b\sb 2|)$, for any $z \in \mathbb{C}^2$, $t\sb 0, t \in \mathbb{C}$ with $|t - t\sb 0| \le \eta / L(z + t\sb 0 \mathbf{b})$, $1$-Lipschitzness of $\min(|\cdot|, |\cdot|)$ gives

$$
|L(z + t\mathbf{b}) - L(z + t\sb 0 \mathbf{b})| \le M\sb {\mathbf{b}} |t - t\sb 0| \le \frac{M\sb {\mathbf{b}} \eta}{L(z + t\sb 0 \mathbf{b})} \le M\sb {\mathbf{b}} \eta.
$$

Hence $L(z + t\mathbf{b}) / L(z + t\sb 0 \mathbf{b}) \le 1 + M\sb {\mathbf{b}} \eta < +\infty$, and if $L(z + t\sb 0 \mathbf{b}) \le 2 M\sb {\mathbf{b}} \eta$ then $L(z + t\mathbf{b}) / L(z + t\sb 0 \mathbf{b}) \ge 1 / (2 M\sb {\mathbf{b}} \eta) > 0$, while if $L(z + t\sb 0 \mathbf{b}) > 2 M\sb {\mathbf{b}} \eta$ then $L(z + t\mathbf{b}) / L(z + t\sb 0 \mathbf{b}) > 1/2$. Thus $0 < \lambda\sb 1^{\mathbf{b}}(\eta) \le \lambda\sb 2^{\mathbf{b}}(\eta) < +\infty$ for all $\eta > 0$.

### Step 2: Domain properties of $G\sb 1, G\sb 2$
- **Open:** $(z\sb 1, z\sb 2) \mapsto |z\sb 1| - |z\sb 2|$ is continuous, so $G\sb 1, G\sb 2$ are open.
- **Path-connected (domains):** Given $(z\sb 1, z\sb 2), (w\sb 1, w\sb 2) \in G\sb 1$, both $z\sb 1, w\sb 1 \neq 0$. The linear paths $t \mapsto (z\sb 1, (1-t)z\sb 2)$ and $t \mapsto (w\sb 1, t w\sb 2)$ stay in $G\sb 1$, and since $\mathbb{C} \setminus \{0\}$ is path-connected, $(z\sb 1, 0)$ connects to $(w\sb 1, 0)$ inside $G\sb 1$. Symmetrically $G\sb 2$ is path-connected.
- **Unbounded:** $(R + 1, 0) \in G\sb 1$ and $(0, R + 1) \in G\sb 2$ for every $R > 0$.
- **Disjoint:** $G\sb 1 \cap G\sb 2 = \varnothing$ since $|z\sb 2| < |z\sb 1|$ and $|z\sb 1| < |z\sb 2|$ are mutually exclusive.
- **Closure union:** $\overline{G\sb 1} = \{|z\sb 2| \le |z\sb 1|\}$ and $\overline{G\sb 2} = \{|z\sb 1| \le |z\sb 2|\}$ (for any $(z\sb 1, z\sb 2)$ with $|z\sb 2| \le |z\sb 1|$ and $\varepsilon > 0$, choosing $z\sb 1'$ with $|z\sb 1' - z\sb 1| < \varepsilon$ and $|z\sb 1'| = |z\sb 1| + \varepsilon/2 > |z\sb 2|$ gives $(z\sb 1', z\sb 2) \in G\sb 1$). Hence $\overline{G\sb 1} \cup \overline{G\sb 2} = \mathbb{C}^2$.

### Step 3: Directional derivatives and boundedness/unboundedness
By induction on $m \in \mathbb{Z}\sb +$ (formalized as `d1Iter_expXY` and `d2Iter_expXY` in `BanduraSkaskiv2015.lean`),

$$
\frac{\partial^m F}{\partial \mathbf{b}\sb 1^m}(z\sb 1, z\sb 2) = z\sb 2^m e^{z\sb 1 z\sb 2}, \qquad \frac{\partial^m F}{\partial \mathbf{b}\sb 2^m}(z\sb 1, z\sb 2) = z\sb 1^m e^{z\sb 1 z\sb 2}.
$$

Since $|e^{z\sb 1 z\sb 2}| > 0$ cancels on both sides of (1):
1. **Bounded on $G\sb 1$ in $\mathbf{b}\sb 1$ (`problem8_G1_b1_bounded`):** For $(z\sb 1, z\sb 2) \in G\sb 1$, $|z\sb 2| < |z\sb 1|$, so $L(z) = |z\sb 2| + 1 > |z\sb 2| \ge 0$. Hence for all $m \in \mathbb{Z}\sb +$,
   

$$
\frac{|z\sb 2|^m}{m! L(z)^m} = \frac{1}{m!} \left(\frac{|z\sb 2|}{|z\sb 2| + 1}\right)^m \le 1,
$$

   so inequality (1) holds for all $z \in G\sb 1$ with $m\sb 0 = 0$.
2. **Bounded on $G\sb 2$ in $\mathbf{b}\sb 2$ (`problem8_G2_b2_bounded`):** By symmetry, for $(z\sb 1, z\sb 2) \in G\sb 2$, $L(z) = |z\sb 1| + 1 > |z\sb 1|$, so inequality (1) holds with $m\sb 0 = 0$.
3. **Unbounded on $G\sb 1$ in $\mathbf{b}\sb 2$ (`problem8_G1_b2_unbounded`):** Given any $m\sb 0 \in \mathbb{Z}\sb +$, set $z = (m\sb 0 + 2, 0) \in G\sb 1$ and $m = m\sb 0 + 1$. Then $L(z) = 1$ and for every $0 \le k \le m\sb 0$,
   

$$
(m\sb 0 + 1)! = k! \prod\sb {j=k+1}^{m\sb 0+1} j < k! (m\sb 0 + 2)^{m\sb 0 + 1 - k} \implies \frac{(m\sb 0 + 2)^k}{k!} < \frac{(m\sb 0 + 2)^{m\sb 0 + 1}}{(m\sb 0 + 1)!}.
$$

   Thus inequality (1) fails at $z = (m\sb 0 + 2, 0) \in G\sb 1$ for every $m\sb 0 \in \mathbb{Z}\sb +$.
4. **Unbounded on $G\sb 2$ in $\mathbf{b}\sb 1$ (`problem8_G2_b1_unbounded`):** By exact symmetry at $z = (0, m\sb 0 + 2) \in G\sb 2$. $\square$

---

## 5. Complete Proof of Problem 9 (Affirmative)

Set $L(z\sb 1, z\sb 2) \equiv 1$ (positive, continuous, in $Q^2\sb {\mathbf{b}}$ for all $\mathbf{b} \neq 0$), $\mathbf{b} := (1, 1)$, $a\sb 1 := 1$, $a\sb 2 := 2$, $c\sb 1 := 0$, $c\sb 2 := 0$, and

$$
F(z\sb 1, z\sb 2) := e^{(z\sb 1 - z\sb 2)^2}, \qquad G(z\sb 1, z\sb 2) := F(a\sb 1 z\sb 1 + c\sb 1, a\sb 2 z\sb 2 + c\sb 2) = e^{(z\sb 1 - 2 z\sb 2)^2}.
$$

### Step 1: $F$ has bounded $1$-index in $\mathbf{b} = (1, 1)$
For $\mathbf{b} = (1, 1)$, $\frac{\partial F}{\partial \mathbf{b}} = \left(\frac{\partial}{\partial z\sb 1} + \frac{\partial}{\partial z\sb 2}\right) e^{(z\sb 1 - z\sb 2)^2} = \bigl(2(z\sb 1 - z\sb 2) - 2(z\sb 1 - z\sb 2)\bigr) e^{(z\sb 1 - z\sb 2)^2} \equiv 0$, hence $\frac{\partial^m F}{\partial \mathbf{b}^m} \equiv 0$ for all $m \ge 1$ (formalized in `problem9_F_bounded`). Therefore inequality (1) holds for all $z \in \mathbb{C}^2$ and all $m \in \mathbb{Z}\sb +$ with $m\sb 0 = 0$, i.e., $N\sb {\mathbf{b}}(F, 1) = 0$.

### Step 2: $G$ has unbounded $1$-index in $\mathbf{b} = (1, 1)$
Along the diagonal $z = (t, t)$, $G(t, t) = e^{(t - 2t)^2} = e^{t^2}$ (formalized via the binomial identity $\sum\sb {k=0}^{2n} \binom{2n}{k}(-2)^k = (-1)^{2n} = 1$ in `diag_expScaledDiffSq`). By the chain rule (`diag_dDiagIter`),

$$
\frac{\partial^m G}{\partial \mathbf{b}^m}(t, t) = \frac{d^m}{dt^m}\bigl(e^{t^2}\bigr) = P\sb m(t) e^{t^2},
$$

where $P\sb 0(t) = 1$ and $P\sb {m+1}(t) = P\sb m'(t) + 2t P\sb m(t)$ (`diag_dDiagIter_expScaledDiffSq`). Every coefficient of $P\sb m(t)$ is a nonnegative integer, the leading term is $(2t)^m$, and $P\sb {m+1}(1) = P\sb m'(1) + 2 P\sb m(1) \le (m + 2) P\sb m(1)$, giving $P\sb m(1) \le (m + 1)!$ by induction (`evalHermite_one_le`). Hence for every $R \in \mathbb{N}$ with $R \ge 1$,

$$
(2R)^m \le P\sb m(R) \le (m + 1)! R^m
$$

(`evalHermite_lower`, `evalHermite_upper`). Given any $m\sb 0 \in \mathbb{Z}\sb +$, set $R := (m\sb 0 + 1)(m\sb 0 + 1)! + 1 \ge 1$ and $m := m\sb 0 + 1$. Since $e^{R^2} > 0$, for every $0 \le k \le m\sb 0$:

$$
\frac{P\sb k(R)}{k!} \le (k + 1) R^k \le (m\sb 0 + 1) R^{m\sb 0} < \frac{2^{m\sb 0+1} R}{(m\sb 0 + 1)!} R^{m\sb 0} = \frac{(2R)^{m\sb 0+1}}{(m\sb 0 + 1)!} \le \frac{P\sb {m\sb 0+1}(R)}{(m\sb 0 + 1)!}
$$

(`problem9_G_unbounded`). Thus inequality (1) fails at $z = (R, R) \in \mathbb{C}^2$ for every $m\sb 0 \in \mathbb{Z}\sb +$, so $G$ has unbounded $1$-index in $\mathbf{b} = (1, 1)$. $\square$

---

## 6. Lean 4 Formalization and Verification Record

- **File:** `BanduraSkaskiv2015.lean` (1,498 lines, pure standalone Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero warnings).
- **Command:** `elan run leanprover/lean4:v4.36.0 lean BanduraSkaskiv2015.lean` — **exit code 0**.
- **`#print axioms` output:**
  ```text
  'BanduraSkaskiv2015.d1Iter_expXY' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.d2Iter_expXY' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.L8_ge_one' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.G1_G2_disjoint' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.G1_G2_closure_covers' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.problem8_G1_b1_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
  'BanduraSkaskiv2015.problem8_G2_b2_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
  'BanduraSkaskiv2015.problem8_G1_b2_unbounded' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.problem8_G2_b1_unbounded' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.problem9_F_bounded' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.diag_dDiagIter_expScaledDiffSq' depends on axioms: [propext, Quot.sound]
  'BanduraSkaskiv2015.problem9_G_unbounded' depends on axioms: [propext, Quot.sound]
  ```
- **Independent Python verifier:** `python verify_all.py` — **exit code 0** (`ALL CHECKS PASSED.`).
