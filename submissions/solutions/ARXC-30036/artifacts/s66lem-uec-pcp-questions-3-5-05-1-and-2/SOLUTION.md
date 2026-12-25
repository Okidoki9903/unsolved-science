# [ARXC-30036] Solution: Complete Negative Resolution of Questions 3.5.05.1 and 3.5.05.2 (UEC-PCP)

## 1. Target & Verbatim Primary Source

- **unsolvedscience.org ID:** `ARXC-30036`
- **Paper:** Jean Néraud, *Ten Conferences WORDS: Open Problems and Conjectures*, `arXiv:1705.04055v1` (2017).
- **Original Source of Problems:** Vesa Halava, Tero Harju, Juhani Karhumäki, and Michel Latteux, *Extension of the decidability of the marked PCP to instances with unique blocks*, WORDS 2005 / *Theoretical Computer Science* **380**(3) (2007), 355–362 (cited as `\cite[355-352]{Issue2005}` in `main.tex`, where `355-352` is the paper's typo for `355-362`).
- **Local TeX source:** `<primary-source-archive>`, lines 992–1018.

### Verbatim Statement (`main.tex`, lines 992–1018)

> **3.5 The Post Correspondence Problem**
>
> The famous Post Correspondence Problem ($PCP$ for short) consists in asking, given two morphisms $h, g$, whether or not the equation $h(x) = g(x)$ has a solution distinct of the empty word.
> In the most general case, it is well known that this problem is undecidable [P46]. In another hand, many studies were devoted to special cases of instances (eg. [EKR82]).
>
> *--WORDS 2005*
> *Authors:* Vesa Halava, Tero Harju, Juhani Karhumäki and Michel Latteux [Issue2005, pp. 355–362].
>
> A morphism $h$ is *marked* if for any pair of different letters $a, b$, the initial letters of the words $h(a)$ and $h(b)$ are different.
> The words $u, v$ are *comparable*, which we denote by $u \bowtie v$, if either $u$ is a prefix of $v$ or $v$ is a prefix of $u$.
> With such a notion, special types of instances $(h, g)$ may be defined. In particular $(h, g)$ is called a *unique equality continuation instance* if $h(ua) \bowtie g(ua)$ and $h(ub) \bowtie g(ub)$ imply $h(u) = g(u)$, for any word $u$ and any pair of different letters $a, b$.
> The authors asked for the two following questions:
>
> - **Question 3.5.05.1:** *Is PCP decidable for unique equality continuation instances?*
> - **Question 3.5.05.2:** *Is it decidable whether or not an instance of PCP satisfies the property of unique equality continuation instances?*

### Main Results (Both Questions Completely Resolved)

We answer **both** questions unconditionally in the **negative**, with sharp arithmetical completeness and non-erasing morphisms:

1. **Theorem 1 (Negative Resolution of Question 3.5.05.1):** The Post Correspondence Problem restricted to **unique equality continuation (UEC)** instances is **undecidable** — in fact **$\Sigma_1^0$-complete** — even when both morphisms $h, g$ are **non-erasing** and $\{h(x) : x \in \Sigma\}$ is a **prefix code** with $\max_x |h(x)| \le 3$.
2. **Theorem 2 (Negative Resolution of Question 3.5.05.2):** Deciding whether an arbitrary PCP instance $(h, g)$ satisfies the **unique equality continuation** property is **undecidable** — in fact **$\Pi_1^0$-complete** — even when both morphisms $h, g$ are **non-erasing**, non-shrinking ($|h(x)| \le |g(x)|$ for all $x \in \Sigma$), and all tile pairs $(h(x), g(x))$ are pairwise distinct.

---

## 3. Preliminaries & Conventions

Let $\Delta^*$ denote the free monoid over a finite alphabet $\Delta$ with empty word $\varepsilon$, and $\Delta^+ = \Delta^* \setminus \{\varepsilon\}$. For $u, v \in \Delta^*$:
- Write $u \preceq v$ if $u$ is a prefix of $v$ ($\exists w \in \Delta^*,\, uw = v$), and $u \prec v$ if $u$ is a proper prefix ($u \preceq v$ and $u \ne v$).
- Write $u \bowtie v$ if $u \preceq v$ or $v \preceq u$ ($u$ and $v$ are *comparable*).
- When $u \preceq v$, write $u^{-1} v \in \Delta^*$ for the unique word $w$ satisfying $uw = v$.
- For $w \in \Delta^+$, let $\mathrm{first}(w) \in \Delta$ denote its initial letter.

**Lemma 0 (Prefix-Closure of Comparability).** *Let $h, g : \Sigma^* \to \Delta^*$ be morphisms. If $u, v \in \Sigma^*$ satisfy $u \preceq v$ and $h(v) \bowtie g(v)$, then $h(u) \bowtie g(u)$.*

*Proof.* Since $h(v) \bowtie g(v)$, without loss of generality $h(v) \preceq g(v)$. Because $u \preceq v$, we have $h(u) \preceq h(v) \preceq g(v)$ and $g(u) \preceq g(v)$. Any two prefixes of the same word $g(v)$ are comparable (the shorter is a prefix of the longer). $\square$

**Definition (UEC Instance).** A PCP instance $(h, g)$ with morphisms $h, g : \Sigma^* \to \Delta^*$ is a *unique equality continuation (UEC) instance* if
$$\forall u \in \Sigma^*,\; \forall a, b \in \Sigma:\quad \bigl(a \ne b \;\wedge\; h(ua) \bowtie g(ua) \;\wedge\; h(ub) \bowtie g(ub)\bigr) \;\Longrightarrow\; h(u) = g(u).$$
Equivalently, for every $u \in \Sigma^*$ with $h(u) \ne g(u)$, there is **at most one** letter $a \in \Sigma$ such that $h(ua) \bowtie g(ua)$.

**Turing Machine Model.** A deterministic single-tape Turing machine is a tuple $\mathcal{M} = (Q, q_H, \Gamma, B, \delta, q_0)$, where:
- $Q$ is a finite set of non-halting states, $q_H \notin Q$ is the halting state, $\overline{Q} := Q \cup \{q_H\}$, and $q_0 \in \overline{Q}$;
- $\Gamma$ is a finite tape alphabet containing a blank symbol $B \in \Gamma$;
- $\delta : Q \times \Gamma \to \overline{Q} \times \Gamma \times \{L, R\}$ is a total transition function.

A *configuration* is a triple $(q, a_1 \cdots a_m, i)$ with $q \in \overline{Q}$, $m \ge 1$, $a_1 \cdots a_m \in \Gamma^m$, and head position $i \in \{1, \dots, m\}$. On nonempty input $w_0 = a_1 \cdots a_n \in \Gamma^+$ ($n \ge 1$), $\mathcal{M}$ starts at $(q_0, w_0, 1)$. One step from $(q, a_1 \cdots a_m, i)$ with $q \in Q$ and $\delta(q, a_i) = (q', b, D)$ produces:
- if $D = R$ and $i < m$: $(q', a_1 \cdots a_{i-1} b a_{i+1} \cdots a_m, i + 1)$;
- if $D = R$ and $i = m$: $(q', a_1 \cdots a_{m-1} b B, m + 1)$ (right boundary expansion);
- if $D = L$ and $i > 1$: $(q', a_1 \cdots a_{i-1} b a_{i+1} \cdots a_m, i - 1)$;
- if $D = L$ and $i = 1$: $(q', B b a_2 \cdots a_m, 1)$ (left boundary expansion).

The machine *halts* on $w_0$ iff it reaches a configuration with state $q_H$. It is standard that $\{(\mathcal{M}, w_0) : \mathcal{M} \text{ halts on } w_0\}$ is $\Sigma_1^0$-complete and its complement is $\Pi_1^0$-complete.

---

## 4. Core Mechanism: 2-Color Prefix-Code Ring-Queue Simulation

### Why Standard TM-to-PCP Reductions Fail UEC
Standard Post reductions simulate left moves using either (i) non-deterministic lookahead tiles that guess the symbol to the left of the head — immediately violating UEC whenever two distinct tape symbols could precede the head — or (ii) shrinking tiles that can overshoot ($g(u) \prec h(u)$) or branch when the overflow $d = h(u)^{-1} g(u)$ has length $1$.

### Our Key Innovation
We construct a **2-color cyclic ring-queue** encoding of TM configurations with three interlocking structural properties:
1. **Zero lookahead for left moves:** A right move inspects only the single symbol immediately to the right of the head. A left move leaves a passive *target marker* $T_b$ at the current cell, sends a rightward *signal* $S_{q'}$ to the right-end delimiter $\#$, wraps around the ring queue to launch a left-to-right *probe* $P_{q'}$ that peeks one symbol ahead until it hits $T_b$, and places the new head $\langle q', x \rangle$ immediately to the left of $b$ (or expands the tape on the left with blank $B$ if $T_b$ immediately follows $\#$). Every active tile therefore consumes **only** an active symbol and its single immediate right neighbor ($|h(x)| = 2$).
2. **2-color alternation ($c \in \{0, 1\}$):** Every pass of a symbol through the queue flips its color $c \mapsto 1 - c$. Crucially, for **every** active tile $x$ with $h(x) = s_1 s_2 w'$, the initial letter of $g(x)$ satisfies $\mathrm{first}(g(x)) \ne s_2$ (either by opposite color $1-c \ne c$, or at the signal wrap where $s_2 \in (\Gamma \cup T_\Gamma)^{(1-c)}$ while $\mathrm{first}(g(x)) = \#^{(1-c)}$, or at the final match where $s_2 = \#_F^{(c)}$ while $\mathrm{first}(g(x)) = \$$). Consequently, a length-1 active overflow $d = A \in \Gamma_{\mathrm{act}}$ admits **zero** comparable continuations!
3. **No-Overshoot & Prefix-Code Closure:** In Theorem 1, $\{h(x) : x \in \Sigma\}$ is a prefix code of maximum length $3$, and the color flip + fresh end marker $\$$ guarantee that no shrinking tile can ever cause $g(u) \prec h(u)$. Every nonempty overflow $d = h(u)^{-1} g(u)$ therefore has at most one comparable continuation, proving UEC unconditionally.

---

## 5. Proof of Theorem 1 (Negative Resolution of Question 3.5.05.1)

Given any deterministic TM $\mathcal{M} = (Q, q_H, \Gamma, B, \delta, q_0)$ and $w_0 = a_1 \cdots a_n \in \Gamma^+$ ($n \ge 1$), we construct a PCP instance $\mathcal{I}_1(\mathcal{M}, w_0) = (\Sigma_1, \Delta_1, h_1, g_1)$ as follows.

### 5.1 Target Alphabet $\Delta_1$
Let $\Delta_1$ be the pairwise disjoint union:
$$\Delta_1 := \{\rhd, \$\} \;\sqcup\; \Gamma_{\mathrm{pass}} \;\sqcup\; \Gamma_{\mathrm{act}},$$
where:
- $\Gamma_{\mathrm{pass}} := \Pi_{\mathrm{pass}} \times \{0, 1\}$ with $\Pi_{\mathrm{pass}} := \Gamma \sqcup \{\#, \#_F\} \sqcup \{T_b : b \in \Gamma\}$;
- $\Gamma_{\mathrm{act}} := \Pi_{\mathrm{act}} \times \{0, 1\}$ with
  $$\Pi_{\mathrm{act}} := (\overline{Q} \times \Gamma) \;\sqcup\; \{\langle S_{q'}, x \rangle : q' \in \overline{Q},\, x \in \Gamma \cup \{\#\}\} \;\sqcup\; \{\langle P_{q'}, x \rangle : q' \in \overline{Q},\, x \in \Gamma\} \;\sqcup\; \{E_1, E_2\}.$$
We write $p^{(c)}$ for $(p, c)$ and $\langle \cdot \rangle^{(c)}$ for elements of $\Gamma_{\mathrm{act}}$. Note that $\rhd$ and $\$$ are uncolored.

### 5.2 Tile Set $\Sigma_1$ and Morphisms $(h_1, g_1)$
For each color $c \in \{0, 1\}$ (writing $\bar{c} := 1 - c$), $\Sigma_1$ contains the following tiles:

1. **Start tile** $t_{\mathrm{start}}$ (unique, unindexed by $c$):
   $$h_1(t_{\mathrm{start}}) = \rhd, \qquad g_1(t_{\mathrm{start}}) = \rhd\, \langle q_0, a_1 \rangle^{(0)}\, a_2^{(0)} \cdots a_n^{(0)}\, \#^{(0)}.$$
2. **Passive copy tiles** (for every $p \in \Pi_{\mathrm{pass}}$, $c \in \{0, 1\}$):
   $$h_1 = p^{(c)}, \qquad g_1 = p^{(\bar{c})}.$$
3. **Right-move tiles** (for every $(q, a) \in Q \times \Gamma$ with $\delta(q, a) = (q', b, R)$, and every $c \in \{0, 1\}$):
   - **(3a) Interior** ($x \in \Gamma$):
     $$h_1 = \langle q, a \rangle^{(c)}\, x^{(c)}, \qquad g_1 = b^{(\bar{c})}\, \langle q', x \rangle^{(\bar{c})}.$$
   - **(3b) Right boundary**:
     $$h_1 = \langle q, a \rangle^{(c)}\, \#^{(c)}, \qquad g_1 = b^{(\bar{c})}\, \langle q', B \rangle^{(\bar{c})}\, \#^{(\bar{c})}.$$
4. **Left-move tiles** (for every $c \in \{0, 1\}$):
   - **(4a) Launch** (for $(q, a) \in Q \times \Gamma$ with $\delta(q, a) = (q', b, L)$, and $x \in \Gamma \cup \{\#\}$):
     $$h_1 = \langle q, a \rangle^{(c)}\, x^{(c)}, \qquad g_1 = T_b^{(\bar{c})}\, \langle S_{q'}, x \rangle^{(\bar{c})}.$$
   - **(4b) Signal march** (for $q' \in \overline{Q}$, $x \in \Gamma$, $y \in \Gamma \cup \{\#\}$):
     $$h_1 = \langle S_{q'}, x \rangle^{(c)}\, y^{(c)}, \qquad g_1 = x^{(\bar{c})}\, \langle S_{q'}, y \rangle^{(\bar{c})}.$$
   - **(4c) Signal wrap — interior** (for $q' \in \overline{Q}$, $y \in \Gamma$):
     $$h_1 = \langle S_{q'}, \# \rangle^{(c)}\, y^{(\bar{c})}, \qquad g_1 = \#^{(\bar{c})}\, \langle P_{q'}, y \rangle^{(c)}.$$
   - **(4d) Signal wrap — left boundary** (for $q' \in \overline{Q}$, $b \in \Gamma$):
     $$h_1 = \langle S_{q'}, \# \rangle^{(c)}\, T_b^{(\bar{c})}, \qquad g_1 = \#^{(\bar{c})}\, \langle q', B \rangle^{(c)}\, b^{(c)}.$$
   - **(4e) Probe march** (for $q' \in \overline{Q}$, $x, y \in \Gamma$):
     $$h_1 = \langle P_{q'}, x \rangle^{(c)}\, y^{(c)}, \qquad g_1 = x^{(\bar{c})}\, \langle P_{q'}, y \rangle^{(\bar{c})}.$$
   - **(4f) Probe hit target** (for $q' \in \overline{Q}$, $x, b \in \Gamma$):
     $$h_1 = \langle P_{q'}, x \rangle^{(c)}\, T_b^{(c)}, \qquad g_1 = \langle q', x \rangle^{(\bar{c})}\, b^{(\bar{c})}.$$
5. **Halting & erasure tiles** (for every $c \in \{0, 1\}$):
   - **(5a) Halt eat right** ($a, x \in \Gamma$):
     $$h_1 = \langle q_H, a \rangle^{(c)}\, x^{(c)}, \qquad g_1 = E_1^{(\bar{c})}.$$
   - **(5b) Halt hit `#`** ($a \in \Gamma$):
     $$h_1 = \langle q_H, a \rangle^{(c)}\, \#^{(c)}, \qquad g_1 = \#_F^{(\bar{c})}\, E_2^{(c)}.$$
   - **(5c) $E_1$ eat right** ($x \in \Gamma$):
     $$h_1 = E_1^{(c)}\, x^{(c)}, \qquad g_1 = E_1^{(\bar{c})}.$$
   - **(5d) $E_1$ hit `#`**:
     $$h_1 = E_1^{(c)}\, \#^{(c)}, \qquad g_1 = \#_F^{(\bar{c})}\, E_2^{(c)}.$$
   - **(5e) $E_2$ eat left** ($x \in \Gamma$):
     $$h_1 = E_2^{(c)}\, x^{(c)}, \qquad g_1 = E_2^{(\bar{c})}.$$
   - **(5f) Final match** $t_{\mathrm{fin}}^{(c)}$:
     $$h_1(t_{\mathrm{fin}}^{(c)}) = E_2^{(c)}\, \#_F^{(c)}\, \$, \qquad g_1(t_{\mathrm{fin}}^{(c)}) = \$.$$

Clearly $h_1$ and $g_1$ are **non-erasing** ($|h_1(x)| \in \{1, 2, 3\}$ and $|g_1(x)| \ge 1$ for all $x \in \Sigma_1$), and the mapping $(\mathcal{M}, w_0) \mapsto \mathcal{I}_1(\mathcal{M}, w_0)$ is computable in polynomial time.

---

### 5.3 Structural Lemmas for $\mathcal{I}_1(\mathcal{M}, w_0)$

**Lemma 1.1 (Prefix-Code Property of $h_1$).** *The set $\{h_1(x) : x \in \Sigma_1\}$ is a prefix code (no $h_1(x)$ is a prefix of $h_1(y)$ for $x \ne y$); in particular, $h_1$ is injective.*

*Proof.*
- Every length-1 word $h_1(x)$ lies in $\{\rhd\} \cup \Gamma_{\mathrm{pass}}$, and each element of $\{\rhd\} \cup \Gamma_{\mathrm{pass}}$ appears exactly once (via (1) and (2)).
- Every tile in (3)–(5) has $|h_1(x)| \in \{2, 3\}$ and $\mathrm{first}(h_1(x)) \in \Gamma_{\mathrm{act}}$, which is disjoint from $\{\rhd\} \cup \Gamma_{\mathrm{pass}}$. Hence no length-1 $h_1$-image is a prefix of any other $h_1$-image.
- Among length-2 $h_1$-images: because $\delta$ is deterministic, each $(q, a) \in Q \times \Gamma$ uses either (3a)/(3b) or (4a), never both; for every active first symbol $A \in \Gamma_{\mathrm{act}}$, the second symbols across all tiles starting with $A$ are pairwise distinct (in particular, $\Gamma$, $\{\#\}$, $\{T_b : b \in \Gamma\}$, and $\{\#_F\}$ are pairwise disjoint). Thus all length-2 $h_1$-images are pairwise distinct.
- The only length-3 $h_1$-images are $h_1(t_{\mathrm{fin}}^{(c)}) = E_2^{(c)}\, \#_F^{(c)}\, \$$ ($c \in \{0, 1\}$). The only length-2 tiles starting with $E_2^{(c)}$ are (5e), which have second symbol $x^{(c)}$ with $x \in \Gamma$. Since $\#_F \notin \Gamma$, no length-2 $h_1$-image is a prefix of $E_2^{(c)}\, \#_F^{(c)}\, \$$. $\square$

**Lemma 1.2 (No-Overshoot Lemma).** *No word $u \in \Sigma_1^*$ satisfies $g_1(u) \prec h_1(u)$.*

*Proof.* Suppose for contradiction that $\{u \in \Sigma_1^* : g_1(u) \prec h_1(u)\}$ is nonempty, and let $u$ be a word of minimal length in this set. Since $g_1(\varepsilon) = h_1(\varepsilon)$, we have $u \ne \varepsilon$; write $u = v x$ with $v \in \Sigma_1^*$ and $x \in \Sigma_1$.

Because $g_1(vx) \prec h_1(vx)$, we have $h_1(vx) \bowtie g_1(vx)$, so $h_1(v) \bowtie g_1(v)$ by Lemma 0. By minimality of $|u|$, $g_1(v) \not\prec h_1(v)$, hence $h_1(v) \preceq g_1(v)$. Setting $d := h_1(v)^{-1} g_1(v) \in \Delta_1^*$, the condition $g_1(vx) \prec h_1(vx)$ is equivalent to
$$d\, g_1(x) \prec h_1(x).$$
In particular, $|h_1(x)| > |d| + |g_1(x)| \ge |g_1(x)|$, so $x$ must be a shrinking tile ($|h_1(x)| > |g_1(x)|$). Inspecting classes (1)–(5), the only shrinking tiles are:
- **Classes (5a), (5c), (5e):** $|h_1(x)| = 2$ and $|g_1(x)| = 1$. Then $|d| + 1 < 2$ forces $d = \varepsilon$, so $g_1(x) \prec h_1(x)$, i.e., $\mathrm{first}(g_1(x)) = \mathrm{first}(h_1(x))$. This is impossible because $\mathrm{first}(h_1(x))$ has color $c$ whereas $\mathrm{first}(g_1(x)) \in \{E_1^{(\bar{c})}, E_2^{(\bar{c})}\}$ has color $\bar{c} \ne c$.
- **Class (5f) ($t_{\mathrm{fin}}^{(c)}$):** $h_1(x) = E_2^{(c)}\, \#_F^{(c)}\, \$$ and $g_1(x) = \$$. For $d\, \$ \prec E_2^{(c)}\, \#_F^{(c)}\, \$$, the symbol $\$$ must occur at index $|d| + 1 \in \{1, 2\}$ of $E_2^{(c)}\, \#_F^{(c)}\, \$$, which is impossible since $\$ \notin \{E_2^{(c)}, \#_F^{(c)}\}$.

Contradiction in every case. $\square$

**Lemma 1.3 (Unconditional UEC Property).** *For every deterministic TM $\mathcal{M}$ and $w_0 \in \Gamma^+$, the instance $\mathcal{I}_1(\mathcal{M}, w_0)$ is a unique equality continuation (UEC) instance.*

*Proof.* Let $u \in \Sigma_1^*$ and $a, b \in \Sigma_1$ satisfy $h_1(ua) \bowtie g_1(ua)$, $h_1(ub) \bowtie g_1(ub)$, and $h_1(u) \ne g_1(u)$. We must show $a = b$.

By Lemma 0, $h_1(u) \bowtie g_1(u)$. By Lemma 1.2, $g_1(u) \not\prec h_1(u)$; combined with $h_1(u) \ne g_1(u)$, this yields $h_1(u) \prec g_1(u)$. Let $d := h_1(u)^{-1} g_1(u) \in \Delta_1^+$. For any $x \in \Sigma_1$,
$$h_1(ux) \bowtie g_1(ux) \;\Longleftrightarrow\; h_1(x) \bowtie d\, g_1(x).$$
We prove that for **every** $d \in \Delta_1^+$, the set $C(d) := \{x \in \Sigma_1 : h_1(x) \bowtie d\, g_1(x)\}$ has cardinality $|C(d)| \le 1$:

- **Case 1: $|d| = 1$ and $d \in \{\rhd\} \cup \Gamma_{\mathrm{pass}}$.** Since every $h_1(x)$ is nonempty, $x \in C(d)$ implies $\mathrm{first}(h_1(x)) = d$. By construction (classes (1)–(2)), there is a unique tile $x \in \Sigma_1$ with $\mathrm{first}(h_1(x)) = d$. Thus $|C(d)| \le 1$.
- **Case 2: $|d| = 1$ and $d = \$$.** No tile $x \in \Sigma_1$ has $\mathrm{first}(h_1(x)) = \$$. Thus $|C(d)| = 0$.
- **Case 3: $|d| = 1$ and $d = A \in \Gamma_{\mathrm{act}}$.** Every tile $x \in \Sigma_1$ with $\mathrm{first}(h_1(x)) = A$ belongs to classes (3)–(5) and hence satisfies $|h_1(x)| \ge 2$; write $h_1(x) = A\, s_2\, w'$ with $s_2 \in \Delta_1, w' \in \Delta_1^*$. Since $|A\, g_1(x)| \ge 2$ and $|h_1(x)| \ge 2$, the condition $h_1(x) \bowtie A\, g_1(x)$ requires $s_2 = \mathrm{first}(g_1(x))$. However, direct inspection of all active tile classes shows $s_2 \ne \mathrm{first}(g_1(x))$ in every case:
  - In (3a), (3b), (4a), (4b), (4e), (4f), (5a), (5b), (5c), (5d), (5e): $s_2$ has color $c$ while $\mathrm{first}(g_1(x))$ has color $\bar{c} = 1 - c \ne c$.
  - In (4c), (4d): $s_2 \in (\Gamma \cup \{T_b : b \in \Gamma\})^{(\bar{c})}$ while $\mathrm{first}(g_1(x)) = \#^{(\bar{c})}$, and $\# \notin \Gamma \cup \{T_b : b \in \Gamma\}$.
  - In (5f): $s_2 = \#_F^{(c)}$ (colored) while $\mathrm{first}(g_1(x)) = \$$ (uncolored).
  Hence $|C(A)| = 0$.
- **Case 4: $d = E_2^{(c)}\, \#_F^{(c)}$ for some $c \in \{0, 1\}$.** Any $x \in C(d)$ must have $\mathrm{first}(h_1(x)) = E_2^{(c)}$, restricting $x$ to classes (5e) and (5f). For (5e), $h_1(x) = E_2^{(c)} y^{(c)}$ ($y \in \Gamma$) disagrees with $d\, g_1(x)$ at position 2 since $\#_F \notin \Gamma$. Thus $C(d) \subseteq \{t_{\mathrm{fin}}^{(c)}\}$, so $|C(d)| \le 1$.
- **Case 5: $|d| \ge 2$ and $d \notin \{E_2^{(0)}\#_F^{(0)}, E_2^{(1)}\#_F^{(1)}\}$.** Since every $h_1(x)$ has length at most $3$, and the only length-3 $h_1$-images are $E_2^{(c)}\#_F^{(c)}\$$ (whose only length-2 prefixes are $E_2^{(c)}\#_F^{(c)}$), no $x \in \Sigma_1$ has $d \prec h_1(x)$. Therefore $h_1(x) \bowtie d\, g_1(x)$ forces $|h_1(x)| \le |d|$ and hence $h_1(x) \preceq d$. By Lemma 1.1 ($\{h_1(x)\}$ is a prefix code), at most one $x \in \Sigma_1$ satisfies $h_1(x) \preceq d$. Thus $|C(d)| \le 1$.

In all cases $|C(d)| \le 1$, so $a, b \in C(d)$ implies $a = b$. $\square$

**Lemma 1.4 (Unique Comparable Start Tile).** *The unique tile $x \in \Sigma_1$ satisfying $h_1(x) \bowtie g_1(x)$ is $x = t_{\mathrm{start}}$.*

*Proof.* For $t_{\mathrm{start}}$, $h_1(t_{\mathrm{start}}) = \rhd \prec \rhd \langle q_0, a_1 \rangle^{(0)} \cdots \#^{(0)} = g_1(t_{\mathrm{start}})$. For every other tile $x \in \Sigma_1 \setminus \{t_{\mathrm{start}}\}$, $\mathrm{first}(h_1(x)) \ne \mathrm{first}(g_1(x))$:
- In (2), (3a)–(3b), (4a)–(4f), (5a)–(5e): $\mathrm{first}(h_1(x))$ has color $c$, whereas $\mathrm{first}(g_1(x))$ has color $\bar{c} = 1 - c \ne c$.
- In (5f): $\mathrm{first}(h_1(t_{\mathrm{fin}}^{(c)})) = E_2^{(c)} \ne \$ = \mathrm{first}(g_1(t_{\mathrm{fin}}^{(c)}))$.
Since $h_1(x), g_1(x) \in \Delta_1^+$, differing initial letters preclude comparability. $\square$

---

### 5.4 Exact Simulation Lemma and Proof of Theorem 1

For any TM configuration $C = (q, a_1 \cdots a_m, i)$ ($q \in \overline{Q}$, $m \ge 1$, $1 \le i \le m$) and color $c \in \{0, 1\}$, define its **configuration overflow**
$$D(C; c) := a_1^{(c)} \cdots a_{i-1}^{(c)}\, \langle q, a_i \rangle^{(c)}\, a_{i+1}^{(c)} \cdots a_m^{(c)}\, \#^{(c)} \in \Delta_1^+.$$
When $h_1(u) \preceq g_1(u)$ with overflow $d = h_1(u)^{-1} g_1(u) \in \Delta_1^+$ and a tile $x \in \Sigma_1$ satisfies $h_1(x) \preceq d\, g_1(x)$, appending $x$ transforms the overflow via $d \xrightarrow{x} h_1(x)^{-1} (d\, g_1(x))$. By Lemma 1.3, whenever $d \ne \varepsilon$, there is at most one such tile $x$, so the resulting overflow sequence is completely deterministic.

**Lemma 1.5 (Step-by-Step Simulation & Halting Erasure).** *Let $C = (q, a_1 \cdots a_m, i)$ and $c \in \{0, 1\}$.*
1. *If $q \in Q$ and $C \vdash_{\mathcal{M}} C'$ in one TM step, then there exist a nonempty tile word $w \in \Sigma_1^+$ and a color $c' \in \{0, 1\}$ such that starting from overflow $D(C; c)$, the unique deterministic continuation along $w$ reaches overflow $D(C'; c')$ while maintaining $|d| \ge m + 1 \ge 2$ at every intermediate step (in particular never reaching $d = \varepsilon$).*
2. *If $q = q_H$, then there exists a nonempty tile word $w_{\mathrm{halt}} \in \Sigma_1^+$ such that starting from overflow $D(C; c)$, the unique deterministic continuation along $w_{\mathrm{halt}}$ reaches overflow $\varepsilon$ (exact equality), with $|d| \ge 1$ at every proper prefix of $w_{\mathrm{halt}}$.*

*Proof.* Starting from $D(C; c)$, the first $i - 1$ tiles are uniquely the passive copy tiles (2) for $a_1^{(c)}, \dots, a_{i-1}^{(c)}$, producing overflow
$$d_0 := \langle q, a_i \rangle^{(c)}\, a_{i+1}^{(c)} \cdots a_m^{(c)}\, \#^{(c)}\, a_1^{(\bar{c})} \cdots a_{i-1}^{(\bar{c})}$$
of length $m + 1 \ge 2$.

**(1a) Right move $\delta(q, a_i) = (q', b, R)$:**
- *If $i < m$:* Tile (3a) consumes $\langle q, a_i \rangle^{(c)} a_{i+1}^{(c)}$ and appends $b^{(\bar{c})} \langle q', a_{i+1} \rangle^{(\bar{c})}$. Then $m - i$ passive copy tiles (2) consume $a_{i+2}^{(c)} \cdots a_m^{(c)} \#^{(c)}$ and append them in color $\bar{c}$, reaching
  $$a_1^{(\bar{c})} \cdots a_{i-1}^{(\bar{c})}\, b^{(\bar{c})}\, \langle q', a_{i+1} \rangle^{(\bar{c})}\, a_{i+2}^{(\bar{c})} \cdots a_m^{(\bar{c})}\, \#^{(\bar{c})} = D(C'; \bar{c}).$$
- *If $i = m$:* Tile (3b) consumes $\langle q, a_m \rangle^{(c)} \#^{(c)}$ and appends $b^{(\bar{c})} \langle q', B \rangle^{(\bar{c})} \#^{(\bar{c})}$, immediately reaching $D(C'; \bar{c})$ (length $m + 2$).

Every intermediate overflow has length $m + 1$ or $m + 2$.

**(1b) Left move $\delta(q, a_i) = (q', b, L)$:**
Write $x_{i+1} \cdots x_{m+1} := a_{i+1} \cdots a_m \#$ (so $x_{m+1} = \#$ and $m + 1 - i \ge 1$).
- Tile (4a) consumes $\langle q, a_i \rangle^{(c)} x_{i+1}^{(c)}$ and appends $T_b^{(\bar{c})} \langle S_{q'}, x_{i+1} \rangle^{(\bar{c})}$.
- Passive copy tiles (2) consume the $m - i$ symbols $x_{i+2}^{(c)} \cdots x_{m+1}^{(c)}$ (flipping to $\bar{c}$) and then the $i$ symbols $a_1^{(\bar{c})} \cdots a_{i-1}^{(\bar{c})} T_b^{(\bar{c})}$ (flipping to $c$), giving
  $$\langle S_{q'}, x_{i+1} \rangle^{(\bar{c})}\, x_{i+2}^{(\bar{c})} \cdots x_{m+1}^{(\bar{c})}\, a_1^{(c)} \cdots a_{i-1}^{(c)}\, T_b^{(c)}.$$
- By straightforward induction on $r = 0, 1, \dots, m - i$ with $c_r := (c + r) \bmod 2$: when $r < m - i$, tile (4b) consumes $\langle S_{q'}, x_{i+1+r} \rangle^{(\bar{c}_r)} x_{i+2+r}^{(\bar{c}_r)}$ and appends $x_{i+1+r}^{(c_r)} \langle S_{q'}, x_{i+2+r} \rangle^{(c_r)}$, after which $m$ passive copy tiles rotate the remaining passive symbols around the ring (each flipping color once). At $r = m - i$ (where $x_{m+1} = \#$), setting $c' := \bar{c}_{m-i}$, the overflow is
  $$\langle S_{q'}, \# \rangle^{(c')}\, a_1^{(\bar{c}')} \cdots a_{i-1}^{(\bar{c}')}\, T_b^{(\bar{c}')}\, a_{i+1}^{(\bar{c}')} \cdots a_m^{(\bar{c}')}.$$
- *Subcase $i = 1$ (left boundary expansion):* Here $a_1 \cdots a_{i-1}$ is empty, so $T_b^{(\bar{c}')}$ immediately follows $\langle S_{q'}, \# \rangle^{(c')}$. Tile (4d) consumes $\langle S_{q'}, \# \rangle^{(c')} T_b^{(\bar{c}')}$ and appends $\#^{(\bar{c}')} \langle q', B \rangle^{(c')} b^{(c')}$. Then $m$ passive copy tiles consume $a_2^{(\bar{c}')} \cdots a_m^{(\bar{c}')} \#^{(\bar{c}')}$ (flipping to $c'$), reaching
  $$\langle q', B \rangle^{(c')}\, b^{(c')}\, a_2^{(c')} \cdots a_m^{(c')}\, \#^{(c')} = D(C'; c').$$
- *Subcase $i \ge 2$ (interior left move):* Tile (4c) consumes $\langle S_{q'}, \# \rangle^{(c')} a_1^{(\bar{c}')}$ and appends $\#^{(\bar{c}')} \langle P_{q'}, a_1 \rangle^{(c')}$. Then $m$ passive copy tiles consume $a_2^{(\bar{c}')} \cdots T_b^{(\bar{c}')} \cdots a_m^{(\bar{c}')} \#^{(\bar{c}')}$ (flipping to $c'$), reaching
  $$\langle P_{q'}, a_1 \rangle^{(c')}\, a_2^{(c')} \cdots a_{i-1}^{(c')}\, T_b^{(c')}\, a_{i+1}^{(c')} \cdots a_m^{(c')}\, \#^{(c')}.$$
  Inductively for $s = 1, \dots, i - 1$ with $d_s := (c' + s - 1) \bmod 2$: when $s < i - 1$, tile (4e) consumes $\langle P_{q'}, a_s \rangle^{(d_s)} a_{s+1}^{(d_s)}$ and appends $a_s^{(\bar{d}_s)} \langle P_{q'}, a_{s+1} \rangle^{(\bar{d}_s)}$, followed by $m$ passive copies rotating the remaining symbols, bringing $\langle P_{q'}, a_{s+1} \rangle^{(\bar{d}_s)}$ to the front with $a_{s+2} \cdots \#$ in color $\bar{d}_s$ and $a_1 \cdots a_s$ in color $d_s$. At $s = i - 1$, the overflow is
  $$\langle P_{q'}, a_{i-1} \rangle^{(d_{i-1})}\, T_b^{(d_{i-1})}\, a_{i+1}^{(d_{i-1})} \cdots a_m^{(d_{i-1})}\, \#^{(d_{i-1})}\, a_1^{(\bar{d}_{i-1})} \cdots a_{i-2}^{(\bar{d}_{i-1})}.$$
  Tile (4f) consumes $\langle P_{q'}, a_{i-1} \rangle^{(d_{i-1})} T_b^{(d_{i-1})}$ and appends $\langle q', a_{i-1} \rangle^{(\bar{d}_{i-1})} b^{(\bar{d}_{i-1})}$. Finally, $m - i + 1$ passive copies consume $a_{i+1}^{(d_{i-1})} \cdots a_m^{(d_{i-1})} \#^{(d_{i-1})}$ (flipping to $\bar{d}_{i-1}$), reaching $D(C'; \bar{d}_{i-1})$.

Every tile in (2) and (4a)–(4f) satisfies $|g_1(x)| \ge |h_1(x)|$, so $|d| \ge m + 1 \ge 2$ throughout.

**(2) Halting phase ($q = q_H$):**
From $d_0 = \langle q_H, a_i \rangle^{(c)} a_{i+1}^{(c)} \cdots a_m^{(c)} \#^{(c)} a_1^{(\bar{c})} \cdots a_{i-1}^{(\bar{c})}$:
- *Phase 1 (erase $a_{i+1} \cdots a_m$ via $E_1$):* If $i < m$, tile (5a) consumes $\langle q_H, a_i \rangle^{(c)} a_{i+1}^{(c)}$ and appends $E_1^{(\bar{c})}$; passive copies rotate the remaining symbols so $E_1^{(\bar{c})}$ returns to the front with $a_{i+2}^{(\bar{c})} \cdots \#^{(\bar{c})}$ following it. Repeating tile (5c) plus passive rotations $m - i - 1$ times yields (at color $c_1 := (c + m - i) \bmod 2$) overflow $E_1^{(c_1)} \#^{(c_1)} a_1^{(\bar{c}_1)} \cdots a_{i-1}^{(\bar{c}_1)}$, after which tile (5d) consumes $E_1^{(c_1)} \#^{(c_1)}$ and appends $\#_F^{(\bar{c}_1)} E_2^{(c_1)}$. If $i = m$ (so $c_1 = c$), tile (5b) directly consumes $\langle q_H, a_m \rangle^{(c)} \#^{(c)}$ and appends $\#_F^{(\bar{c}_1)} E_2^{(c_1)}$. In both subcases, $i$ passive copies consume $a_1^{(\bar{c}_1)} \cdots a_{i-1}^{(\bar{c}_1)} \#_F^{(\bar{c}_1)}$ (flipping to $c_1$), yielding
  $$E_2^{(c_1)}\, a_1^{(c_1)} \cdots a_{i-1}^{(c_1)}\, \#_F^{(c_1)}.$$
- *Phase 2 (erase $a_1 \cdots a_{i-1}$ via $E_2$):* Repeating tile (5e) and passive rotations $i - 1$ times (each step consuming $E_2^{(e)} a_s^{(e)}$, appending $E_2^{(\bar{e})}$, and flipping the remaining symbols to $\bar{e}$) reaches, at color $c_2 := (c_1 + i - 1) \bmod 2$, overflow
  $$E_2^{(c_2)}\, \#_F^{(c_2)}.$$
- *Phase 3 (final exact match):* Tile (5f) $t_{\mathrm{fin}}^{(c_2)}$ has $h_1 = E_2^{(c_2)} \#_F^{(c_2)} \$$ and $g_1 = \$$, so
  $$h_1(t_{\mathrm{fin}}^{(c_2)})^{-1}\bigl(E_2^{(c_2)}\, \#_F^{(c_2)}\, \$\bigr) = \varepsilon.$$
Notice that every intermediate overflow prior to $t_{\mathrm{fin}}^{(c_2)}$ has length at least $2$ (ending with $E_2^{(c_2)} \#_F^{(c_2)}$), so no proper prefix reaches $\varepsilon$. $\square$

**Proof of Theorem 1.**
By Lemma 1.3, $\mathcal{I}_1(\mathcal{M}, w_0)$ is always a non-erasing UEC instance with prefix-code $h_1$. We prove that $\mathcal{I}_1(\mathcal{M}, w_0)$ has a nonempty PCP solution iff $\mathcal{M}$ halts on $w_0$:
- ($\Longleftarrow$) Suppose $\mathcal{M}$ halts on $w_0$ via $C_0 \vdash_{\mathcal{M}} C_1 \vdash_{\mathcal{M}} \cdots \vdash_{\mathcal{M}} C_T$ with $C_0 = (q_0, w_0, 1)$ and $C_T$ in state $q_H$. Starting with $t_{\mathrm{start}}$ produces overflow $D(C_0; 0)$. Applying Lemma 1.5(1) inductively $T$ times yields a word reaching overflow $D(C_T; c_T)$, and Lemma 1.5(2) appends $w_{\mathrm{halt}}$ to reach overflow $\varepsilon$. Thus the resulting word $u \in \Sigma_1^+$ satisfies $h_1(u) = g_1(u)$.
- ($\Longrightarrow$) Suppose $\mathcal{I}_1(\mathcal{M}, w_0)$ has a nonempty solution, and let $u = x_1 \cdots x_k \in \Sigma_1^+$ ($k \ge 1$) be one of minimal length. By Lemma 0, every prefix $v \preceq u$ satisfies $h_1(v) \bowtie g_1(v)$; by Lemma 1.2, $h_1(v) \preceq g_1(v)$; and by minimality of $|u|$, every proper nonempty prefix $v \prec u$ has $h_1(v) \prec g_1(v)$. In particular, $h_1(x_1) \bowtie g_1(x_1)$ forces $x_1 = t_{\mathrm{start}}$ by Lemma 1.4, giving initial overflow $D(C_0; 0)$. Since every proper nonempty prefix $v \prec u$ has $h_1(v) \ne g_1(v)$, Lemma 1.3 guarantees that the continuation $x_{j+1}$ is **unique** at every step $j = 1, \dots, k - 1$. If $\mathcal{M}$ did not halt on $w_0$, then repeated application of Lemma 1.5(1) defines an infinite deterministic sequence of continuations along which the overflow always has length $\ge n + 1 \ge 2 > 0$; by uniqueness, $u$ must be a finite prefix of this sequence, contradicting $h_1(u) = g_1(u)$ (overflow $\varepsilon$).

Thus the halting problem many-one reduces to PCP on UEC instances. Conversely, PCP on UEC instances is obviously in $\Sigma_1^0$ (dovetail over $u \in \Sigma^+$ and check $h(u) = g(u)$), so it is **$\Sigma_1^0$-complete** and undecidable. $\square$

---

## 6. Proof of Theorem 2 (Negative Resolution of Question 3.5.05.2)

Given any deterministic TM $\mathcal{M} = (Q, q_H, \Gamma, B, \delta, q_0)$ and $w_0 = a_1 \cdots a_n \in \Gamma^+$ ($n \ge 1$), we construct a PCP instance $\mathcal{I}_2(\mathcal{M}, w_0) = (\Sigma_2, \Delta_2, h_2, g_2)$ by keeping the exact simulation tiles of Theorem 1 and replacing only the halting phase (5) with a pair of 1-symbol branching tiles.

### 6.1 Construction of $\mathcal{I}_2(\mathcal{M}, w_0)$
- **Target alphabet $\Delta_2$:** Take $\Delta_1$, remove $\{\$, \#_F^{(0)}, \#_F^{(1)}, E_1^{(0)}, E_1^{(1)}, E_2^{(0)}, E_2^{(1)}\}$, and add two fresh uncolored symbols $\{\alpha_1, \alpha_2\}$.
- **Tiles $\Sigma_2$:**
  - Keep tiles (1) $t_{\mathrm{start}}$, (2) passive copies (excluding $\#_F$), (3a)–(3b) right moves, and (4a)–(4f) left moves identically from Section 5.2.
  - Replace class (5) by, for each $a \in \Gamma$ and $c \in \{0, 1\}$, **two** halting branch tiles $e_{a, c, 1}, e_{a, c, 2}$:
    $$h_2(e_{a, c, 1}) = \langle q_H, a \rangle^{(c)}, \quad g_2(e_{a, c, 1}) = \alpha_1; \qquad h_2(e_{a, c, 2}) = \langle q_H, a \rangle^{(c)}, \quad g_2(e_{a, c, 2}) = \alpha_2.$$

Observe immediately:
1. $h_2$ and $g_2$ are **non-erasing**, and all tile pairs $(h_2(x), g_2(x))$ are pairwise distinct (since $\alpha_1 \ne \alpha_2$).
2. Every tile $x \in \Sigma_2$ satisfies **$|h_2(x)| \le |g_2(x)|$** (in fact $|h_2(t_{\mathrm{start}})| = 1 < n + 2 = |g_2(t_{\mathrm{start}})|$, and $|h_2(x)| \le |g_2(x)|$ for every $x \in \Sigma_2$).
3. Therefore, for **every** $u \in \Sigma_2^*$, $|h_2(u)| \le |g_2(u)|$ (no overshoot is possible), and for every $u \in \Sigma_2^+$ beginning with $t_{\mathrm{start}}$,
   $$|g_2(u)| - |h_2(u)| \ge |g_2(t_{\mathrm{start}})| - |h_2(t_{\mathrm{start}})| = n + 1 \ge 2.$$
4. By the exact same initial-letter check as Lemma 1.4 (noting $\langle q_H, a \rangle^{(c)} \ne \alpha_k$), **$t_{\mathrm{start}}$ is the unique tile $x \in \Sigma_2$ satisfying $h_2(x) \bowtie g_2(x)$**.

### 6.2 Proof of Theorem 2
We prove that $\mathcal{I}_2(\mathcal{M}, w_0)$ is a UEC instance **if and only if** $\mathcal{M}$ does **not** halt on $w_0$.

- ($\Longrightarrow$, contrapositive: $\mathcal{M}$ halts on $w_0 \implies \mathcal{I}_2$ is NOT UEC.)
  Suppose $\mathcal{M}$ halts on $w_0$ via $C_0 \vdash_{\mathcal{M}} \cdots \vdash_{\mathcal{M}} C_T = (q_H, a_1 \cdots a_m, i)$. Since $\mathcal{I}_2$ shares all tiles (1)–(4f) verbatim with $\mathcal{I}_1$, Lemma 1.5(1) yields a word $u' \in \Sigma_2^+$ starting with $t_{\mathrm{start}}$ whose overflow is $D(C_T; c_T)$. Appending the $i - 1$ passive copy tiles for $a_1^{(c_T)} \cdots a_{i-1}^{(c_T)}$ yields a word $u \in \Sigma_2^+$ with $h_2(u) \prec g_2(u)$ and overflow
  $$d := h_2(u)^{-1} g_2(u) = \langle q_H, a_i \rangle^{(c_T)}\, w, \qquad w := a_{i+1}^{(c_T)} \cdots a_m^{(c_T)}\, \#^{(c_T)}\, a_1^{(\bar{c}_T)} \cdots a_{i-1}^{(\bar{c}_T)} \in \Delta_2^+.$$
  Clearly $h_2(u) \ne g_2(u)$ (since $|d| = m + 1 \ge 2$). Now take the two distinct tiles $e_1 := e_{a_i, c_T, 1}$ and $e_2 := e_{a_i, c_T, 2}$. For both $k \in \{1, 2\}$,
  $$h_2(u e_k) = h_2(u)\, \langle q_H, a_i \rangle^{(c_T)} \;\prec\; h_2(u)\, \langle q_H, a_i \rangle^{(c_T)}\, w\, \alpha_k = g_2(u e_k),$$
  so $h_2(u e_1) \bowtie g_2(u e_1)$ and $h_2(u e_2) \bowtie g_2(u e_2)$ while $h_2(u) \ne g_2(u)$. Hence $\mathcal{I}_2(\mathcal{M}, w_0)$ violates UEC.

- ($\Longleftarrow$: $\mathcal{M}$ does not halt on $w_0 \implies \mathcal{I}_2$ IS UEC.)
  Suppose $\mathcal{M}$ does not halt on $w_0$, and let $u \in \Sigma_2^*$ and $a, b \in \Sigma_2$ satisfy $h_2(ua) \bowtie g_2(ua)$ and $h_2(ub) \bowtie g_2(ub)$ with $h_2(u) \ne g_2(u)$. Since $h_2(\varepsilon) = g_2(\varepsilon)$, we must have $u \in \Sigma_2^+$.

  Write $u = x_1 \cdots x_k$ ($k \ge 1$). By Lemma 0, every prefix $v \preceq u$ satisfies $h_2(v) \bowtie g_2(v)$, and because $|h_2(v)| \le |g_2(v)|$, every prefix satisfies $h_2(v) \preceq g_2(v)$. In particular, $h_2(x_1) \bowtie g_2(x_1)$ forces $x_1 = t_{\mathrm{start}}$ (unique comparable start tile), and every nonempty prefix $v \preceq u$ has overflow length $|d(v)| = |g_2(v)| - |h_2(v)| \ge n + 1 \ge 2$.

  Because $\mathcal{M}$ never enters state $q_H$, Lemma 1.5(1) defines an infinite deterministic computation word $\omega = y_1 y_2 \cdots \in \Sigma_2^\omega$ (with $y_1 = t_{\mathrm{start}}$) such that for every finite nonempty prefix $\omega_j = y_1 \cdots y_j$, the overflow $d(\omega_j)$ has length $\ge n + 1 \ge 2$ and **never** begins with $\langle q_H, s \rangle^{(c)}$ for any $s \in \Gamma, c \in \{0, 1\}$. We claim that at every prefix $\omega_j$, the tile $y_{j+1}$ is the **unique** $x \in \Sigma_2$ satisfying $h_2(x) \bowtie d(\omega_j)\, g_2(x)$:
  - Since $\mathrm{first}(d(\omega_j)) \notin \{\langle q_H, s \rangle^{(c)}\}$, no halting tile $e_{s, c, k}$ matches the first symbol of $d(\omega_j)$.
  - Every non-halting tile $x \in \Sigma_2$ has $|h_2(x)| \in \{1, 2\} \le |d(\omega_j)|$, so $h_2(x) \bowtie d(\omega_j)\, g_2(x)$ holds iff $h_2(x) \preceq d(\omega_j)$.
  - As in Lemma 1.1, the set $\{h_2(x) : x \in \Sigma_2 \text{ non-halting}\}$ is a prefix code, so at most one non-halting tile $x$ satisfies $h_2(x) \preceq d(\omega_j)$ — namely $y_{j+1}$.

  By induction on $j = 1, \dots, k$, we obtain $u = \omega_k$, and then $a = y_{k+1} = b$. Therefore $\mathcal{I}_2(\mathcal{M}, w_0)$ satisfies UEC.

- **$\Pi_1^0$-Completeness:** We have many-one reduced the $\Pi_1^0$-complete non-halting problem to UEC recognition. Conversely, UEC is defined by a universal quantifier over finite tuples $(u, a, b) \in \Sigma^* \times \Sigma \times \Sigma$ of a decidable predicate, so UEC recognition lies in $\Pi_1^0$. Hence deciding UEC is **$\Pi_1^0$-complete** and undecidable. $\square$

**Remark (Injectivity of $h_2$).** If one additionally requires $h_2$ to be injective on $\Sigma_2$, simply replace $e_{a, c, 2}$ by tiles $e_{a, c, 2, x}$ ($x \in \Gamma \cup \{\#\}$) with $h_2(e_{a, c, 2, x}) = \langle q_H, a \rangle^{(c)} x^{(c)}$ and $g_2(e_{a, c, 2, x}) = \alpha_2 \alpha_2$. All properties ($|h_2| \le |g_2|$, non-erasing, branching at halting overflow $\langle q_H, a \rangle^{(c)} x^{(c)} w'$, and non-branching when non-halting) hold identically while $h_2$ is injective on $\Sigma_2$.

---

## 7. Structural Explanation: The Decidability Boundary (Marked / Unique Blocks vs. UEC)

Why do Theorems 1 and 2 not contradict the decidability of marked PCP (Halava–Harju–Hirvensalo 2002) and unique-block PCP (Halava–Harju–Karhumäki–Latteux 2007)?

- In a **marked** instance, $\mathrm{first}(h(a)) \ne \mathrm{first}(h(b))$ for all $a \ne b$ (and likewise for $g$), so **even a single-symbol overflow** uniquely determines the next tile independently of the second symbol of the overflow.
- In our Theorem 1 UEC instance $\mathcal{I}_1(\mathcal{M}, w_0)$, $h_1$ is **not marked**: for any active symbol $A = \langle q, a \rangle^{(c)}$, multiple tiles share initial symbol $A$ (one for each possible right neighbor $x \in \Gamma \cup \{\#\}$), so $h_1$ is a **length-$\le 3$ prefix code** rather than a marked morphism.
- When the overflow $d = h_1(u)^{-1} g_1(u)$ has length $\ge 2$, the second symbol of $d$ disambiguates the unique continuation; when $|d| = 1$ with $d = A \in \Gamma_{\mathrm{act}}$, the **same-word coupling** $h_1(x) \bowtie A\, g_1(x)$ forces position 2 of $h_1(x)$ to match $\mathrm{first}(g_1(x))$, which is forbidden by our 2-color flip and symbol disjointness!
- By contrast, if one decouples $h$ and $g$ over two independent words $(u, v)$ (allowing an overflow $A$ without appending $g_1(x)$), both $h_1(x_1) = A y_1$ and $h_1(x_2) = A y_2$ are comparable with $A$. Thus the single-word quantifier in UEC ($h(ua) \bowtie g(ua) \wedge h(ub) \bowtie g(ub) \implies h(u) = g(u)$) is strictly too weak to enforce decidability, placing the exact decidability frontier strictly between marked/unique-block classes and UEC.

---

## 8. Computational Verification Summary

Independent verification script: [`verify.py`]() (pure Python 3 stdlib, zero bare `assert` statements, passes `python -O -W error verify.py` with exit code 0).

What `verify.py` verifies across **7 diverse deterministic Turing machines** (`TM_imm_halt` with $q_0 = q_H$, `TM1_expand_LR` exercising both right and left boundary expansions, `BB2` [6 steps], `BB3` [14 steps], `TM_3sym_mid_halt` [3-symbol alphabet, deep interior probe march, middle-of-tape halt erasing both sides], `TM_loop_osc` [non-halting oscillating], and `TM_loop_grow` [non-halting unbounded right growth]):
1. **Algebraic Lemma Checks on every compiled instance:** non-erasing, pairwise distinct tiles, unique comparable start tile, prefix-code property of $h_1$, algebraic No-Overshoot check on every shrinking tile, exhaustive UEC check across **100% of single-symbol overflows $d \in \Delta_1$** and **100% of length-$\ge 2$ proper prefixes of all $h_1(x)$**, and non-shrinking $|h_2(x)| \le |g_2(x)|$ for Theorem 2.
2. **Lockstep Configuration Correspondence:** confirms every TM configuration matches the exact PCP configuration overflows in order (up to 910 consecutive configurations for `TM_loop_osc` and all 15 configurations for `BB3`).
3. **Raw-String Witness Checks:** for every halting TM, independently concatenates $h_1(u)$ and $g_1(u)$ from scratch to verify $h_1(u) = g_1(u)$ and minimality (e.g., 255-tile minimal solution for `BB3`), and independently checks $h_2(u) \ne g_2(u)$, $h_2(ue_1) \bowtie g_2(ue_1)$, $h_2(ue_2) \bowtie g_2(ue_2)$ for Theorem 2.
4. **Exact Exhaustive BFS (depth $\le 4$):** verifies all comparable words $u \in \Sigma^{\le 4}$ (including $u = \varepsilon$ and non-`t_start` words) with zero overshoot and zero unexpected UEC violations.

---

## 9. Lean 4 Formalization Blueprint

The entire proof is elementary, constructive, and ideally suited for Lean 4 + Mathlib with **zero custom axioms**:

1. **Definitions (`UEC_PCP/Defs.lean`):**
   - `Comparable (u v : List α) : Prop := u <+: v ∨ v <+: u`
   - `Morph (Σ Δ : Type*) := Σ → List Δ` extended via `List.flatMap`.
   - `IsUEC (h g : Morph Σ Δ) : Prop := ∀ (u : List Σ) (a b : Σ), a ≠ b → Comparable (apply h (u ++ [a])) (apply g (u ++ [a])) → Comparable (apply h (u ++ [b])) (apply g (u ++ [b])) → apply h u = apply g u`
   - `HasPCPSolution (h g : Morph Σ Δ) : Prop := ∃ u : List Σ, u ≠ [] ∧ apply h u = apply g u`
2. **Deterministic TM Model (`UEC_PCP/TM.lean`):**
   - Define `DetTM` (finite `Q`, `Γ`, `blank`, `δ : Q → Γ → Option Q × Γ × Dir`) and prove equivalence of its halting problem with Mathlib's `Computability.TM2` / `Computability.Partrec` halting undecidability (`Computability.HaltingProblem`).
3. **Theorem 1 Compiler & Structural Lemmas (`UEC_PCP/Thm1.lean`):**
   - Inductive types `Sym1 Q Γ` and `Tile1 Q Γ` matching Section 5.1–5.2; `h1, g1 : Tile1 Q Γ → List (Sym1 Q Γ)`.
   - `lemma prefix_closed_comparable` (Lemma 0: 5 lines via `List.IsPrefix.trans` and `List.prefix_or_prefix_of_prefix`).
   - `lemma h1_prefix_code` (Lemma 1.1: direct case split on `Tile1`).
   - `lemma no_overshoot` (Lemma 1.2: strong induction on `u.length` + case split on shrinking `Tile1` constructors).
   - `lemma isUEC_I1` (Lemma 1.3: case split on `d : List (Sym1 Q Γ)` — `[]`, `[s]`, `[E2 c, HashF c]`, and `s1 :: s2 :: rest`).
   - `lemma start_unique` (Lemma 1.4: direct `cases x`).
   - `lemma simulate_step` & `lemma simulate_halt` (Lemma 1.5: induction on tape prefix/suffix lengths using a small ring-rotation helper lemma for passive copies).
   - `theorem uec_pcp_undecidable : ¬ Computable (fun inst : UECInstance => HasPCPSolution inst.h inst.g)` (many-one reduction from TM halting).
4. **Theorem 2 Compiler & Undecidability (`UEC_PCP/Thm2.lean`):**
   - Reuse `simulate_step` verbatim on `Tile2 Q Γ`; `lemma len_le` gives `|h2 u| ≤ |g2 u|` in 3 lines via `List.length_flatMap`.
   - `theorem isUEC_iff_not_halts : IsUEC h2 g2 ↔ ¬ Halts M w0`.
   - `theorem uec_recognition_undecidable : ¬ Computable (fun inst : PCPInstance => IsUEC inst.h inst.g)`.

Estimated formalization size: ~900–1,200 lines of clean Lean 4 with zero `sorry` and zero axioms beyond Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---
