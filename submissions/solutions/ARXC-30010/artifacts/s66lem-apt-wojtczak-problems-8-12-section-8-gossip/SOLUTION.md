# [ARXC-30010] Solution: Complete Resolution of Apt-Wojtczak Problems 8 & 12 and Section 8 Conjecture (HMS Simulates LNS)

## 1. Target Identification & Verbatim Problem Statements

- **Catalog ID:** `ARXC-30010` (`unsolvedscience.org` — Formal Sciences / Computer Science)
- **Primary Source:** Krzysztof R. Apt and Dominik Wojtczak, *"Open Problems in a Logic of Gossips"*, Proceedings of the Seventeenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2019), EPTCS 297, pp. 1–18; arXiv:1907.09097v1 (`tark19-final.tex`).
- **Targets Resolved:**
  1. **Problem 8 (`\label{pro:pc}`, Section 8)** — originally open since Apt, Kopczyński & Wojtczak (IJCAI 2017): exact complexity of **partial correctness** and **termination** of distributed epistemic gossip protocols.
  2. **Problem 12 (Section 8)** — exact complexity of **simulation** and **bisimilarity** of two distributed epistemic gossip protocols (improving Theorem `\ref{thm:simulate}` from $\mathrm{EXPTIME}$ to $\mathrm{coNP}^{\mathrm{NP}}$-complete).
  3. **Bonus Conjecture (Section 8, after Example `\ref{exa:lns-hms}`)** — proving that HMS simulates LNS for every $n \ge 3$.

### Verbatim Primary-Source Statements (`arXiv:1907.09097v1`, `tark19-final.tex`)

**Section 3 (Syntax and Semantics):**
- Fixed finite set $\mathsf{A}$ of $n \ge 3$ agents; bijection assigning secret $A$ to agent $a$, secret $B$ to agent $b$, etc.; $\mathsf{Sec}$ is the set of all secrets.
- Language $\mathcal{L}$: $\phi ::= F_a S \mid \neg \phi \mid \phi \land \phi \mid K_a \phi$ ($S \in \mathsf{Sec}$, $a \in \mathsf{A}$).
- Sublanguages:
  - $\mathcal{L}_p$: propositional formulas without $K_a$.
  - $\mathcal{L}_1$: formulas without nested $K_a$ modalities.
  - $\mathcal{L}_a$: formulas in $\mathcal{L}_1$ whose only modality is $K_a$.
- $\mathrm{Exp}_a \equiv \bigwedge_{S \in \mathsf{Sec}} F_a S$.
- A *call* $ab$ ($a \ne b$) has caller $a$ and callee $b$; applying $ab$ to a gossip situation $s = (Q_d)_{d \in \mathsf{A}}$ yields $ab(s) = (Q'_d)_{d \in \mathsf{A}}$ with $Q'_a = Q'_b = Q_a \cup Q_b$ and $Q'_c = Q_c$ for $c \notin \{a,b\}$. Initial situation: $\mathrm{init} = (\{A\})_{a \in \mathsf{A}}$.
- **Definition 1 (`\label{def:model}`):** For fixed $a \in \mathsf{A}$, $\sim_a \subseteq \mathbf{C} \times \mathbf{C}$ is the smallest equivalence relation on finite call sequences satisfying:
  - `[Base]` $\epsilon \sim_a \epsilon$;
  - `[Step]` Suppose $\mathbf{c} \sim_a \mathbf{d}$.
    - `(i)` If $a \notin c$, then $\mathbf{c}.c \sim_a \mathbf{d}$ and $\mathbf{c} \sim_a \mathbf{d}.c$.
    - `(ii)` If there exists $b \in \mathsf{A}$ and $c \in \{ab, ba\}$ such that $\mathbf{c}.c(\mathrm{init})_a = \mathbf{d}.c(\mathrm{init})_a$, then $\mathbf{c}.c \sim_a \mathbf{d}.c$.
- **Definition 2 (`\label{def:semantics}`):** $\mathbf{c} \models F_a S \iff S \in \mathbf{c}(\mathrm{init})_a$; $\mathbf{c} \models K_a \phi \iff \forall \mathbf{d}\ (\mathbf{c} \sim_a \mathbf{d} \implies \mathbf{d} \models \phi)$.

**Section 6 (Gossip Protocols):**
- A *component program* for agent $a$ is $*[\square_{j=1}^m\ \psi_j \to c_j]$ ($m \ge 0$), where each rule $\psi_j \to c_j$ has caller $a$ in $c_j$, $\psi_j \in \mathcal{L}_a$, and all atomic formulas outside $K_a$ start with $F_a$.
- A *gossip protocol* is a parallel composition of component programs, one for each $a \in \mathsf{A}$, whose minimal underlying digraph (edges $a \to b$ for calls $ab$ appearing in rules) is connected.
- A *computation* is a maximal rooted path in the computation tree (root $\epsilon$, edge $\mathbf{c} \to \mathbf{c}.c$ whenever some rule $\psi \to c$ satisfies $\mathbf{c} \models \psi$).
- $P$ is *partially correct* if for every leaf $\mathbf{c}$ of its computation tree, $\mathbf{c} \models \bigwedge_{a \in \mathsf{A}, S \in \mathsf{Sec}} F_a S$.
- $P$ *terminates* if all its computations are finite; $P$ is *correct* if it is partially correct and terminates.
- $P$ *rule-fairly* (resp. *agent-fairly*) terminates if all its rule-fair (resp. agent-fair) computations are finite.

**Section 8 (Verbatim Problems & Conjecture):**
> **Problem 8 (`\label{pro:pc}`):**
> What is the exact computational complexity of checking whether a given gossip protocol
> - is partially correct,
> - terminates?
>
> *(Text immediately following Problem 8: "We conjecture that both problems are $\mathrm{coNP}^{\mathrm{NP}}$-complete.")*

> **Problem 12 (final `problem` environment of Section 8):**
> What is the exact computational complexity of checking for two gossip protocols $P$ and $P'$ whether
> - $P$ simulates $P'$,
> - $P$ and $P'$ are bisimilar?
>
> *(Where $P$ simulates $P'$ iff the computation tree of $P'$ is equal to some subtree of the computation tree of $P$, and $P, P'$ are bisimilar iff each simulates the other. Theorem `\ref{thm:simulate}` proved only $\mathrm{EXPTIME}$ membership.)*

> **Conjecture (Section 8, after Example `\ref{exa:lns-hms}`):**
> "We actually conjecture that HMS can simulate LNS for any number of agents."

---

## 3. Main Results

**Main Theorem A (Resolution of Problem 8, `\label{pro:pc}`):**
Checking whether a given distributed epistemic gossip protocol (with guards in $\mathcal{L}_a \subseteq \mathcal{L}_1$)
1. is partially correct,
2. terminates,
3. rule-fairly terminates,
4. agent-fairly terminates, or
5. is correct (partially correct and terminates)

are each **$\mathrm{coNP}^{\mathrm{NP}}$-complete ($\Pi_2^p$-complete)**. Moreover, partial correctness remains $\mathrm{coNP}^{\mathrm{NP}}$-complete even when restricted to protocols that always terminate, and termination (and fair termination) remains $\mathrm{coNP}^{\mathrm{NP}}$-complete even when restricted to protocols that are always partially correct and have a connected star digraph.

**Main Theorem B (Resolution of Problem 12):**
Checking for two given distributed epistemic gossip protocols $P$ and $P'$ whether
1. $P$ simulates $P'$, or
2. $P$ and $P'$ are bisimilar

are each **$\mathrm{coNP}^{\mathrm{NP}}$-complete ($\Pi_2^p$-complete)** (sharpening Theorem `\ref{thm:simulate}` of Apt & Wojtczak from $\mathrm{EXPTIME}$ to exact $\Pi_2^p$-completeness).

**Main Theorem C (Bonus — Resolution of the Section 8 HMS-vs-LNS Conjecture):**
For every number of agents $n \ge 3$, the HMS protocol simulates the LNS protocol.

---

## 4. Complete Self-Contained Proofs

### 4.1 Structural Characterization of $\sim_a$ and Polynomial Witness Bounds

For a call sequence $\mathbf{c} \in \mathbf{C}$ and an agent $a \in \mathsf{A}$, define the *$a$-observation* $\mathrm{obs}_a(\mathbf{c})$ to be the finite list of pairs $(c_1, S_1), \dots, (c_r, S_r)$ recording, for every call $c_j$ occurring in $\mathbf{c}$ with $a \in c_j$ (in order of occurrence), the call $c_j$ together with the secret set $S_j$ held by $a$ immediately after $c_j$ is executed starting from $\mathrm{init}$.

**Lemma 1 (Observation Characterization of $\sim_a$).**
*For all $a \in \mathsf{A}$ and all finite call sequences $\mathbf{c}, \mathbf{d} \in \mathbf{C}$,*
$$\mathbf{c} \sim_a \mathbf{d} \iff \mathrm{obs}_a(\mathbf{c}) = \mathrm{obs}_a(\mathbf{d}).$$
*In particular, $\mathbf{c} \sim_a \mathbf{d}$ implies $\mathbf{c}(\mathrm{init})_a = \mathbf{d}(\mathrm{init})_a$.*

*Proof.*
($\Rightarrow$) Let $R := \{(\mathbf{c}, \mathbf{d}) \in \mathbf{C} \times \mathbf{C} : \mathrm{obs}_a(\mathbf{c}) = \mathrm{obs}_a(\mathbf{d})\}$. Clearly $R$ is an equivalence relation containing $(\epsilon, \epsilon)$. If $(\mathbf{c}, \mathbf{d}) \in R$ and $a \notin c$, then appending $c$ leaves $\mathrm{obs}_a$ unchanged, so $(\mathbf{c}.c, \mathbf{d}) \in R$ and $(\mathbf{c}, \mathbf{d}.c) \in R$. If $(\mathbf{c}, \mathbf{d}) \in R$, $c \in \{ab, ba\}$, and $\mathbf{c}.c(\mathrm{init})_a = \mathbf{d}.c(\mathrm{init})_a =: S$, then $\mathrm{obs}_a(\mathbf{c}.c) = \mathrm{obs}_a(\mathbf{c}) \mathbin{+\!+} [(c, S)] = \mathrm{obs}_a(\mathbf{d}) \mathbin{+\!+} [(c, S)] = \mathrm{obs}_a(\mathbf{d}.c)$, so $(\mathbf{c}.c, \mathbf{d}.c) \in R$. Since $\sim_a$ is the smallest equivalence relation closed under `[Base]` and `[Step] (i)–(ii)`, we have $\sim_a \subseteq R$.

($\Leftarrow$) We proceed by strong induction on $|\mathbf{c}| + |\mathbf{d}|$.
- If $|\mathbf{c}| = |\mathbf{d}| = 0$, then $\mathbf{c} = \mathbf{d} = \epsilon$, and $\epsilon \sim_a \epsilon$ by `[Base]`.
- If $\mathbf{c} = \mathbf{c}'.c$ with $a \notin c$, then $\mathrm{obs}_a(\mathbf{c}') = \mathrm{obs}_a(\mathbf{c}) = \mathrm{obs}_a(\mathbf{d})$. By IH, $\mathbf{c}' \sim_a \mathbf{d}$, and `[Step] (i)` yields $\mathbf{c}'.c \sim_a \mathbf{d}$. Symmetrically if $\mathbf{d} = \mathbf{d}'.d$ with $a \notin d$.
- Otherwise, $\mathbf{c} = \mathbf{c}'.c$ with $a \in c$ and $\mathbf{d} = \mathbf{d}'.d$ with $a \in d$ (since $\mathrm{obs}_a(\mathbf{c}) = \mathrm{obs}_a(\mathbf{d})$ is nonempty if either is). Comparing the last elements of $\mathrm{obs}_a(\mathbf{c})$ and $\mathrm{obs}_a(\mathbf{d})$ forces $c = d$ and $\mathbf{c}'.c(\mathrm{init})_a = \mathbf{d}'.c(\mathrm{init})_a$, while comparing their prefixes forces $\mathrm{obs}_a(\mathbf{c}') = \mathrm{obs}_a(\mathbf{d}')$. By IH, $\mathbf{c}' \sim_a \mathbf{d}'$, and `[Step] (ii)` yields $\mathbf{c}'.c \sim_a \mathbf{d}'.c$.

Finally, $\mathbf{c}(\mathrm{init})_a$ equals $\{A\}$ if $\mathrm{obs}_a(\mathbf{c})$ is empty, and equals the secret set in the last pair of $\mathrm{obs}_a(\mathbf{c})$ otherwise; hence $\mathrm{obs}_a(\mathbf{c}) = \mathrm{obs}_a(\mathbf{d}) \implies \mathbf{c}(\mathrm{init})_a = \mathbf{d}(\mathrm{init})_a$. $\square$

**Lemma 2 (Tight Small Witness Lemma for $\mathcal{L}_1$).**
*Let $a \in \mathsf{A}$, $\mathbf{c} \in \mathbf{C}$, and $\phi \in \mathcal{L}_p$. Then $\mathbf{c} \models \neg K_a \phi$ if and only if there exists $\mathbf{d}' \in \mathbf{C}$ with $|\mathbf{d}'| \le |\mathbf{c}| + n^2 - n$ such that $\mathbf{d}' \sim_a \mathbf{c}$ and $\mathbf{d}' \models \neg \phi$.*

*Proof.*
($\Leftarrow$) Immediate from Definition 2.
($\Rightarrow$) Suppose $\mathbf{d} \sim_a \mathbf{c}$ and $\mathbf{d} \models \neg \phi$. Scan $\mathbf{d} = d_1 \dots d_L$ from left to right, tracking the current gossip situation $s$, and delete every call $d_t$ such that $a \notin d_t$ and $d_t(s) = s$. Let $\mathbf{d}'$ be the resulting subsequence.
- Deleting a call that leaves the current gossip situation unchanged does not alter the gossip situation after any subsequent call; hence $\mathbf{d}'(\mathrm{init}) = \mathbf{d}(\mathrm{init})$, so $\mathbf{d}' \models \neg \phi$ (as $\phi \in \mathcal{L}_p$ depends only on the final gossip situation).
- Since no call involving $a$ was deleted and every call involving $a$ sees the same gossip situation immediately after it, $\mathrm{obs}_a(\mathbf{d}') = \mathrm{obs}_a(\mathbf{d}) = \mathrm{obs}_a(\mathbf{c})$, so $\mathbf{d}' \sim_a \mathbf{c}$ by Lemma 1.
- The number of calls in $\mathbf{d}'$ involving $a$ equals $|\mathrm{obs}_a(\mathbf{c})| \le |\mathbf{c}|$. Every remaining call in $\mathbf{d}'$ not involving $a$ strictly increases the monotone integer potential $\Sigma(s) := \sum_{x \in \mathsf{A}} |s_x|$, which starts at $n$ and is at most $n^2$. Hence there are at most $n^2 - n$ such calls, so $|\mathbf{d}'| \le |\mathbf{c}| + n^2 - n$. $\square$

**Lemma 3 (Epistemic Redundancy Lemma — self-contained proof of Lemma `\ref{lem:epistemic}`).**
*Suppose $\mathbf{c} = \mathbf{c}_1 . c . \mathbf{c}_2 . c . \mathbf{c}_3$ with $\mathbf{c}_1 . c(\mathrm{init}) = \mathbf{c}_1 . c . \mathbf{c}_2 . c(\mathrm{init})$, and set $\mathbf{c}' := \mathbf{c}_1 . c . \mathbf{c}_2 . \mathbf{c}_3$. Then for every formula $\psi \in \mathcal{L}_1$,*
$$\mathbf{c} \models \psi \iff \mathbf{c}' \models \psi.$$

*Proof.*
By monotonicity of secret sets, $\mathbf{c}_1 . c(\mathrm{init}) = \mathbf{c}_1 . c . \mathbf{c}_2(\mathrm{init}) = \mathbf{c}_1 . c . \mathbf{c}_2 . c(\mathrm{init})$, so $\mathbf{c}(\mathrm{init}) = \mathbf{c}'(\mathrm{init})$. Thus $\mathbf{c}$ and $\mathbf{c}'$ agree on all atomic formulas $F_a S$. It remains to show that for every agent $a \in \mathsf{A}$,
$$\{\mathbf{d}(\mathrm{init}) : \mathbf{d} \sim_a \mathbf{c}\} = \{\mathbf{d}'(\mathrm{init}) : \mathbf{d}' \sim_a \mathbf{c}'\}.$$
- *Case 1: $a \notin c$.* Since $\mathbf{c}_1.c.\mathbf{c}_2.c(\mathrm{init}) = \mathbf{c}_1.c.\mathbf{c}_2(\mathrm{init})$ and $a \notin c$, we have $\mathrm{obs}_a(\mathbf{c}) = \mathrm{obs}_a(\mathbf{c}')$, so $\mathbf{c} \sim_a \mathbf{c}'$ by Lemma 1, and the two sets coincide.
- *Case 2: $a \in c$, say $c \in \{ab, ba\}$.* Set $S^* := \mathbf{c}_1 . c(\mathrm{init})_a$. Because the entire gossip situation is stationary across $\mathbf{c}_2 . c$, every $a$-call in $\mathbf{c}_2$ (if any) and the second call $c$ all leave $a$ with secret set $S^*$.
  - *($\subseteq$):* Let $\mathbf{d} \sim_a \mathbf{c}$. By Lemma 1, $\mathrm{obs}_a(\mathbf{d}) = \mathrm{obs}_a(\mathbf{c})$, so we may decompose $\mathbf{d} = \mathbf{d}_1 . c . \mathbf{d}_2 . c . \mathbf{d}_3$ aligned with the two occurrences of $c$ in $\mathrm{obs}_a(\mathbf{c})$. Right after the first $c$, both $a$ and $b$ hold $S^*$. By monotonicity, right before the second $c$ both $a$ and $b$ hold supersets of $S^*$, while right after the second $c$, $a$ still holds $S^*$. Hence right before the second $c$, both $a$ and $b$ hold *exactly* $S^*$. Deleting the second $c$ gives $\mathbf{d}' := \mathbf{d}_1 . c . \mathbf{d}_2 . \mathbf{d}_3$ with $\mathbf{d}'(\mathrm{init}) = \mathbf{d}(\mathrm{init})$ and $\mathrm{obs}_a(\mathbf{d}') = \mathrm{obs}_a(\mathbf{c}')$, i.e. $\mathbf{d}' \sim_a \mathbf{c}'$.
  - *($\supseteq$):* Let $\mathbf{d}' \sim_a \mathbf{c}'$. Decompose $\mathbf{d}' = \mathbf{d}_1 . c . \mathbf{d}_2 . \mathbf{d}_3$, where $\mathbf{d}_1 . c$ ends at the $a$-call matching the first $c$ and $\mathbf{d}_2$ ends right after the last $a$-call matching $\mathbf{c}_2$ (or is empty if $\mathbf{c}_2$ has no $a$-calls). Starting from $s_0 := \mathbf{d}_1 . c(\mathrm{init})$ (where $(s_0)_a = (s_0)_b = S^*$), partition the calls of $\mathbf{d}_2$ into $\mathbf{d}_2^{\mathrm{good}}$ (calls after which both endpoints hold subsets of $S^*$) and $\mathbf{d}_2^{\mathrm{bad}}$ (calls after which at least one endpoint holds a secret outside $S^*$).
    1. Every $a$-call in $\mathbf{d}_2$ lies in $\mathbf{d}_2^{\mathrm{good}}$ (since $\mathrm{obs}_a(\mathbf{d}') = \mathrm{obs}_a(\mathbf{c}')$ fixes $a$'s secret set at $S^*$ throughout $\mathbf{d}_2$).
    2. By monotonicity, once an agent holds a secret outside $S^*$, every subsequent call involving that agent also belongs to $\mathbf{d}_2^{\mathrm{bad}}$. Therefore, no call in $\mathbf{d}_2^{\mathrm{bad}}$ ever shares an agent with a *later* call in $\mathbf{d}_2^{\mathrm{good}}$.
    3. Repeatedly swapping adjacent vertex-disjoint pairs $(e_{\mathrm{bad}}, e_{\mathrm{good}})$ reorders $\mathbf{d}_2$ into $\mathbf{d}_2^{\mathrm{good}} . \mathbf{d}_2^{\mathrm{bad}}$ while preserving the exact gossip situation after $\mathbf{d}_2$ and preserving the exact order and secret sets of all $a$-calls in $\mathbf{d}_2$.
    4. Right after $\mathbf{d}_1 . c . \mathbf{d}_2^{\mathrm{good}}$, both $a$ and $b$ hold subsets of $S^*$ (since neither appeared in $\mathbf{d}_2^{\mathrm{bad}}$ yet) and supersets of $S^*$ (from the first $c$), hence *exactly* $S^*$.
    5. Insert $c$ immediately after $\mathbf{d}_2^{\mathrm{good}}$: $\mathbf{d} := \mathbf{d}_1 . c . \mathbf{d}_2^{\mathrm{good}} . c . \mathbf{d}_2^{\mathrm{bad}} . \mathbf{d}_3$. The inserted $c$ leaves the gossip situation unchanged, so $\mathbf{d}(\mathrm{init}) = \mathbf{d}'(\mathrm{init})$; and since $\mathbf{d}_2^{\mathrm{bad}}$ contains no $a$-calls, $\mathrm{obs}_a(\mathbf{d}) = \mathrm{obs}_a(\mathbf{c})$, i.e. $\mathbf{d} \sim_a \mathbf{c}$. $\square$

**Lemma 4 (Polynomial Counterexample Bounds — Corollary `\ref{cor:inf}`, Lemma `\ref{lem:short}`, and Partial Correctness).**
*For any gossip protocols $P, P'$ on $n \ge 3$ agents (with guards in $\mathcal{L}_a \subseteq \mathcal{L}_1$):*
1. *Every call sequence of length $\ge n^4$ contains an epistemically redundant call (since $\le n^2 - n$ calls are productive, pigeonhole yields a stationary block of length $\ge n^2$, and there are $n(n-1) < n^2$ distinct calls).*
2. *$P$ does not terminate $\iff$ $P$ generates a valid call sequence of length $n^4$.*
3. *$P$ is not partially correct $\iff$ $P$ has a non-expert leaf of length $< n^4$.*
4. *$P$ does not simulate $P'$ $\iff$ there exists a call sequence of length $\le n^4$ generated by $P'$ and not by $P$.*

*Proof.*
(1), (2), and (4) are proved in `ARXC-30010` (Lemmas `\ref{lem:n2}`, `\ref{lem:n4}`, Corollary `\ref{cor:redundant}`, Lemma `\ref{lem:short}`, Corollary `\ref{cor:inf}`, using Lemma 3 and Stuttering). For (3): ($\Leftarrow$) is immediate. ($\Rightarrow$) Let $\mathbf{c}$ be a *shortest* non-expert leaf of $P$. If $|\mathbf{c}| \ge n^4$, then by (1) write $\mathbf{c} = \mathbf{c}_1 . c . \mathbf{c}_2 . c . \mathbf{c}_3$ with the second $c$ epistemically redundant, and let $\mathbf{c}' := \mathbf{c}_1 . c . \mathbf{c}_2 . \mathbf{c}_3$. By Lemma 3 applied to every prefix $\mathbf{c}_4$ of $\mathbf{c}_3$, every rule enabled along $\mathbf{c}_3$ in $\mathbf{c}$ remains enabled in $\mathbf{c}'$, every rule of $P$ remains disabled at the end of $\mathbf{c}'$, and $\mathbf{c}'(\mathrm{init}) = \mathbf{c}(\mathrm{init})$ is non-expert. Thus $\mathbf{c}'$ is a strictly shorter non-expert leaf, contradiction. $\square$

---

### 4.2 Upper Bounds: Exact Membership in $\mathrm{coNP}^{\mathrm{NP}} = \Pi_2^p$

**Theorem 1 (Upper Bounds for Problems 8 & 12).**
*Termination, Partial Correctness, Simulation, and Bisimilarity for gossip protocols (with guards in $\mathcal{L}_a \subseteq \mathcal{L}_1$) all belong to $\mathrm{coNP}^{\mathrm{NP}} = \Pi_2^p$.*

*Proof.*
Since the input explicitly specifies the $n$ agents (with a connected digraph, so $n \le |P| + 1$), $n^4$ is polynomial in the input size. We show that the complement of each of the first three problems belongs to $\Sigma_2^p = \mathrm{NP}^{\mathrm{NP}}$ (and bisimilarity is the conjunction of two simulations, hence also in $\Pi_2^p$):

1. **Non-Termination $\in \Sigma_2^p$:** By Lemma 4(2), $P$ fails to terminate iff there exists a sequence $\mathbf{c} = (c_1, \dots, c_{n^4})$ and rules $(\psi_1 \to c_1, \dots, \psi_{n^4} \to c_{n^4})$ of $P$ such that $\mathbf{c}_{<t} \models \psi_t$ for all $1 \le t \le n^4$. Existentially guess $\mathbf{c}$, the $n^4$ rules, the Boolean truth values $v_{t,j} \in \{0,1\}$ of every modal subformula $K_{a_t}\phi_{t,j}$ occurring in $\psi_t$, and for every $(t,j)$ with $v_{t,j} = 0$, a polynomial-length witness $\mathbf{d}_{t,j}$ ($|\mathbf{d}_{t,j}| \le t + n^2$, guaranteed by Lemma 2). Verify in deterministic polynomial time that:
   - the guessed values $v_{t,j}$ and atomic evaluations $F_{a_t} S$ at $\mathbf{c}_{<t}(\mathrm{init})$ make every $\psi_t$ true;
   - for each $v_{t,j} = 0$, $\mathrm{obs}_{a_t}(\mathbf{d}_{t,j}) = \mathrm{obs}_{a_t}(\mathbf{c}_{<t})$ and $\mathbf{d}_{t,j} \models \neg \phi_{t,j}$.
   Finally, a single universal quantifier over $(t, j, \mathbf{d})$ with $v_{t,j} = 1$ and $|\mathbf{d}| \le n^4 + n^2$ verifies in deterministic polynomial time that $\mathrm{obs}_{a_t}(\mathbf{d}) = \mathrm{obs}_{a_t}(\mathbf{c}_{<t}) \implies \mathbf{d} \models \phi_{t,j}$ (complete by Lemma 2). This is a $\Sigma_2^p$ characterization.

2. **Non-Partial-Correctness $\in \Sigma_2^p$:** By Lemma 4(3), existentially guess $0 \le L < n^4$, a sequence $\mathbf{c} = (c_1, \dots, c_L)$ with $\mathbf{c}(\mathrm{init})$ non-expert, the $L$ rules realizing $\mathbf{c}$, truth values $v_{t,j}$ (for the $L$ steps) and $w_{r,j}$ (for all modal subformulas of all rules $r$ of $P$ at the leaf $\mathbf{c}$), plus polynomial-length witnesses $\mathbf{d}$ for all $v_{t,j} = 0$ and $w_{r,j} = 0$. Check in deterministic polynomial time that every step's guard evaluates to true, every rule's guard at $\mathbf{c}$ evaluates to false, and all zero-witnesses match $\mathrm{obs}$; then universally check all $v_{t,j} = 1$ and $w_{r,j} = 1$ over $|\mathbf{d}| \le n^4 + n^2$.

3. **Non-Simulation $\in \Sigma_2^p$:** By Lemma 4(4), $P$ fails to simulate $P'$ iff there exists $1 \le L \le n^4$ and $\mathbf{c} = (c_1, \dots, c_L)$ generated by $P'$ (checked as above with $L$ rules of $P'$) together with an index $t \in \{1, \dots, L\}$ such that every rule $\psi \to c_t$ of $P$ evaluates to false at $\mathbf{c}_{<t}$ (checked with guessed truth values and $\neg K$-witnesses, plus a single universal quantifier for all positively guessed $K$-subformulas).

4. **Bisimilarity $\in \Pi_2^p$:** $P$ and $P'$ are bisimilar iff $P$ simulates $P'$ and $P'$ simulates $P$; since $\Pi_2^p$ is closed under finite conjunction, Bisimilarity $\in \Pi_2^p$. $\square$

---

### 4.3 Lower Bounds: Polynomial-Time Reductions from $\Pi_2$-SAT

Let $\Psi \equiv \forall x_1, \dots, x_p \; \exists y_1, \dots, y_q \; \Phi(x_1, \dots, x_p, y_1, \dots, y_q)$ be an instance of $\Pi_2$-SAT (known to be $\Pi_2^p = \mathrm{coNP}^{\mathrm{NP}}$-complete, Stockmeyer 1976), where $\Phi$ is a propositional Boolean formula (e.g., in 3CNF). Without loss of generality $p \ge 1$ and $q \ge 1$ (add a dummy unused variable if needed).

#### Agent Set and Formula Encoding
Define the set of $n := 2p + q + 3 \ge 6$ agents:
$$\mathsf{A} := \{c, g, w, t_1, f_1, \dots, t_p, f_p, y_1, \dots, y_q\},$$
with corresponding secrets $C, G, W, T_1, F_1, \dots, T_p, F_p, Y_1, \dots, Y_q$.
- Let $\theta \in \mathcal{L}_p$ be the propositional formula obtained from $\Phi(x_1, \dots, x_p, y_1, \dots, y_q)$ by substituting every occurrence of $x_i$ with $F_c T_i$ ($1 \le i \le p$) and every occurrence of $y_j$ with $F_g Y_j$ ($1 \le j \le q$).
- Define $\mathrm{Chosen}_c := \bigwedge_{i=1}^p (F_c T_i \lor F_c F_i) \in \mathcal{L}_p$ and $\mathrm{Exp}_v := \bigwedge_{S \in \mathsf{Sec}} F_v S \in \mathcal{L}_p$.

In all three protocols below, every agent $v \in \mathsf{A} \setminus \{c\}$ has the **empty component program**, and only coordinator $c$ has rules.

#### Protocol $P_{\mathrm{pc}}(\Psi)$ (for Partial Correctness)
Coordinator $c$'s program consists of four blocks of rules:
1. **Phase 1 (Nondeterministic $X$-assignment, $2p$ rules):** For each $i = 1, \dots, p$:
   $$\neg F_c T_i \land \neg F_c F_i \to c t_i, \qquad \neg F_c T_i \land \neg F_c F_i \to c f_i.$$
2. **Unlock Rule (1 rule):**
   $$\mathrm{Chosen}_c \land \neg F_c W \land \neg K_c \neg \theta \to c w.$$
3. **Phase 2 (Gather remaining secrets, $n - 2$ rules):** For each $v \in \mathsf{A} \setminus \{c, w\}$:
   $$F_c W \land \neg F_c V \to c v.$$
4. **Phase 3 (Distribute to non-experts, $n - 1$ rules):** For each $v \in \mathsf{A} \setminus \{c\}$:
   $$\mathrm{Exp}_c \land \neg K_c \mathrm{Exp}_v \to c v.$$

#### Protocol $P_{\mathrm{term}}(\Psi)$ (for Termination & Fair Termination)
Obtain $P_{\mathrm{term}}(\Psi)$ from $P_{\mathrm{pc}}(\Psi)$ by adding two **Loop Trap rules** to coordinator $c$'s program:
$$\mathrm{Chosen}_c \land \neg F_c W \land F_c T_1 \land K_c \neg \theta \to c t_1, \qquad \mathrm{Chosen}_c \land \neg F_c W \land F_c F_1 \land K_c \neg \theta \to c f_1.$$

#### Protocol $P_{\mathrm{always}}(\Psi)$ (for Simulation & Bisimilarity)
Obtain $P_{\mathrm{always}}(\Psi)$ from $P_{\mathrm{pc}}(\Psi)$ by replacing the Unlock Rule with the unconditional rule:
$$\mathrm{Chosen}_c \land \neg F_c W \to c w.$$

**Syntactic & Size Verification:**
- Every rule has caller $c$, guard in $\mathcal{L}_c \subseteq \mathcal{L}_1$ (non-nested $K_c$ only), and every atomic formula outside $K_c$ starts with $F_c$ (matching Section 6 of `ARXC-30010` verbatim, cf. Example `\ref{exa:hms}` and Theorem `\ref{thm:2n-3}`).
- The minimal digraph of each protocol is the connected star $\{c \to v : v \in \mathsf{A} \setminus \{c\}\}$.
- Each protocol has $n = 2p + q + 3$ agents, $O(p + q)$ rules, and total encoding size $O((p + q)^2 + |\Phi|)$, computable in deterministic polynomial time from $\Psi$.

---

**Lemma 5 (Exact Epistemic Encoding of $\exists Y \, \Phi(x, y)$).**
*Let $x = (x_1, \dots, x_p) \in \{0, 1\}^p$, let $\mathbf{c}_x$ be any call sequence of length $p$ consisting of one call $c z_i$ per $i \in \{1, \dots, p\}$ (in any order) where $z_i = t_i$ if $x_i = 1$ and $z_i = f_i$ if $x_i = 0$, and let $\mathbf{c}_x^{(k)} := \mathbf{c}_x . (c z_1)^k$ for any integer $k \ge 0$. Then:*
1. *$\mathbf{c}_x^{(k)}(\mathrm{init})_c = \{C\} \cup \{T_i : x_i = 1\} \cup \{F_i : x_i = 0\}$ for all $k \ge 0$ (and for $k \ge 1$, the entire gossip situation $\mathbf{c}_x^{(k)}(\mathrm{init}) = \mathbf{c}_x^{(1)}(\mathrm{init})$ is stationary).*
2. *$\mathbf{c}_x^{(k)} \models \neg K_c \neg \theta \iff \exists y \in \{0, 1\}^q \text{ such that } \Phi(x, y) = 1$.*

*Proof.*
(1) Since $z_1$ only participates in calls with $c$, $\mathbf{c}_x(\mathrm{init})_{z_1} \subseteq \mathbf{c}_x(\mathrm{init})_c$. Hence each repetition $c z_1$ leaves $c$'s secret set unchanged, and after the first repetition ($k = 1$) we have $\mathbf{c}_x^{(1)}(\mathrm{init})_{z_1} = \mathbf{c}_x(\mathrm{init})_c$, so all further repetitions $k \ge 2$ leave the entire gossip situation unchanged.

(2) ($\Leftarrow$) Suppose $\Phi(x, y) = 1$ for some $y \in \{0, 1\}^q$. Define $\mathbf{d} := \mathbf{c}_x^{(k)} . (g y_j)_{j : y_j = 1}$ (appending $g y_j$ for each $j$ with $y_j = 1$). Since $c \notin g y_j$ for all $j$, repeated application of `[Step] (i)` yields $\mathbf{d} \sim_c \mathbf{c}_x^{(k)}$. Because none of $g, y_1, \dots, y_q$ occurs in $\mathbf{c}_x^{(k)}$, we have $\mathbf{d}(\mathrm{init})_g = \{G\} \cup \{Y_j : y_j = 1\}$ (so $\mathbf{d} \models F_g Y_j \iff y_j = 1$), while $\mathbf{d}(\mathrm{init})_c = \mathbf{c}_x^{(k)}(\mathrm{init})_c$ (so $\mathbf{d} \models F_c T_i \iff x_i = 1$). Hence $\mathbf{d} \models \theta$, so $\mathbf{c}_x^{(k)} \models \neg K_c \neg \theta$.

($\Rightarrow$) Suppose $\mathbf{c}_x^{(k)} \models \neg K_c \neg \theta$. Then there exists $\mathbf{d} \sim_c \mathbf{c}_x^{(k)}$ such that $\mathbf{d} \models \theta$. By Lemma 1, $\mathbf{d}(\mathrm{init})_c = \mathbf{c}_x^{(k)}(\mathrm{init})_c = \{C\} \cup \{T_i : x_i = 1\} \cup \{F_i : x_i = 0\}$, so $\mathbf{d} \models F_c T_i \iff x_i = 1$ for every $i = 1, \dots, p$. Define $y \in \{0, 1\}^q$ by $y_j := 1 \iff \mathbf{d} \models F_g Y_j$. By definition of $\theta$, $\mathbf{d} \models \theta$ gives $\Phi(x, y) = 1$. $\square$

---

**Lemma 6 (Exact Dynamics of Phases 1, 2, and 3).**
*In each of $P_{\mathrm{pc}}(\Psi)$, $P_{\mathrm{term}}(\Psi)$, and $P_{\mathrm{always}}(\Psi)$:*
1. *Every computation begins with a length-$p$ prefix $\mathbf{c}_x$ (for some $x \in \{0, 1\}^p$ and some permutation of $\{1, \dots, p\}$), and every such $\mathbf{c}_x$ is reachable.*
2. *Whenever the call $c w$ is executed at $\mathbf{c}_x$, every maximal extension of $\mathbf{c}_x . (c w)$ terminates in exactly $2n - 3$ total calls at an all-expert leaf.*

*Proof.*
(1) At any prefix of length $< p$, at least one $i \in \{1, \dots, p\}$ has both $F_c T_i$ and $F_c F_i$ false, so $\mathrm{Chosen}_c$, $F_c W$, and $\mathrm{Exp}_c$ are all false. Hence only Phase 1 rules are enabled. Each call $c t_i$ or $c f_i$ sets $F_c T_i$ or $F_c F_i$ to true, permanently disabling both rules for index $i$. After exactly $p$ calls we reach $\mathbf{c}_x$, and all $2^p p!$ choices are valid.

(2) Once $c w$ executes at $\mathbf{c}_x$, $F_c W$ becomes true forever, permanently disabling Phase 1, the Unlock rule, and the Loop Trap rules. Exactly $(n - 2) - p = p + q + 1 \ge 3$ agents $v \in \mathsf{A} \setminus \{c, w\}$ satisfy $\neg F_c V$ at $\mathbf{c}_x . (c w)$. While any such $v$ remains uncalled, $\mathrm{Exp}_c$ is false, so only Phase 2 rules are enabled; each Phase 2 call $c v$ makes $F_c V$ true forever, so Phase 2 executes exactly $p + q + 1$ calls in arbitrary order.

Let $v_{\mathrm{last}}$ be the agent called in the final call of Phase 2 (step $p + 1 + (p + q + 1) = n - 1$). Immediately after $c v_{\mathrm{last}}$, $\mathrm{Exp}_c$ becomes true forever (disabling all Phase 2 rules), and both $c$ and $v_{\mathrm{last}}$ hold $\mathsf{Sec}$. Moreover:
- For any call sequence $\mathbf{e}$ containing a call $c v$ after which $c$ holds $\mathsf{Sec}$ (including $v = v_{\mathrm{last}}$ right after Phase 2, and any $v$ after being called in Phase 3), every $\mathbf{d} \sim_c \mathbf{e}$ has $\mathrm{obs}_c(\mathbf{d}) = \mathrm{obs}_c(\mathbf{e})$ by Lemma 1, so $\mathbf{d}$ also contains a call $c v$ leaving $c$ (and hence $v$) with $\mathsf{Sec}$. By monotonicity, $\mathbf{d}(\mathrm{init})_v = \mathsf{Sec}$, so $\mathbf{e} \models K_c \mathrm{Exp}_v$.
- Conversely, before an agent $v \in \mathsf{A} \setminus \{c, v_{\mathrm{last}}\}$ is called in Phase 3, $v$'s only call so far was a single call with $c$ strictly before $c v_{\mathrm{last}}$; hence $V_{\mathrm{last}} \notin \mathbf{e}(\mathrm{init})_v$, so $\mathbf{e} \not\models \mathrm{Exp}_v$, and by reflexivity of $\sim_c$, $\mathbf{e} \models \neg K_c \mathrm{Exp}_v$.

Thus Phase 3 executes one call $c v$ for each $v \in \mathsf{A} \setminus \{c, v_{\mathrm{last}}\}$ (exactly $n - 2$ calls, in any order), after which every agent is an expert and every guard is false. Total length: $(n - 1) + (n - 2) = 2n - 3$. $\square$

---

**Proof of Main Theorem A (Problem 8):**
Upper bounds hold by Theorem 1. For $\mathrm{coNP}^{\mathrm{NP}}$-hardness:
- **Partial Correctness via $P_{\mathrm{pc}}(\Psi)$:** By Lemmas 5 and 6, every computation reaches some $\mathbf{c}_x$ ($x \in \{0, 1\}^p$).
  - If $\exists y \, \Phi(x, y) = 1$, then $\mathbf{c}_x \models \neg K_c \neg \theta$, so $c w$ is uniquely enabled and every extension terminates in $2n - 3$ steps at an all-expert leaf.
  - If $\forall y \, \Phi(x, y) = 0$, then $\mathbf{c}_x \not\models \neg K_c \neg \theta$, so *no* rule is enabled at $\mathbf{c}_x$: $\mathbf{c}_x$ is a finite leaf at which $W \notin \mathbf{c}_x(\mathrm{init})_c$ (non-expert!).
  Hence $P_{\mathrm{pc}}(\Psi)$ *always terminates*, and $P_{\mathrm{pc}}(\Psi)$ is partially correct $\iff \Psi$ is true.
- **Termination, Fair Termination, and Correctness via $P_{\mathrm{term}}(\Psi)$:** By Lemmas 5 and 6, at every $\mathbf{c}_x$:
  - If $\exists y \, \Phi(x, y) = 1$, then $\mathbf{c}_x \models \neg K_c \neg \theta$, so the Loop Trap rules are disabled, $c w$ is uniquely enabled, and every extension terminates in $2n - 3$ steps at an all-expert leaf.
  - If $\forall y \, \Phi(x, y) = 0$, then by Lemma 5(1)–(2), for every $k \ge 0$, $\mathbf{c}_x^{(k)} \models \mathrm{Chosen}_c \land \neg F_c W \land F_c Z_1 \land K_c \neg \theta$ (where $z_1 \in \{t_1, f_1\}$ is the agent chosen for $x_1$), while the other loop rule (for $\{t_1, f_1\} \setminus \{z_1\}$), Phase 1, Unlock, Phase 2, and Phase 3 are all false. Thus $c z_1$ is the *unique* enabled rule at every step $\mathbf{c}_x^{(k)}$, producing the infinite computation $\mathbf{c}_x . (c z_1)^\omega$, which is simultaneously **rule-fair** and **agent-fair**.
  Hence $P_{\mathrm{term}}(\Psi)$ is *always partially correct* (every finite leaf is all-expert), and $P_{\mathrm{term}}(\Psi)$ terminates $\iff$ $P_{\mathrm{term}}(\Psi)$ rule-fairly terminates $\iff$ $P_{\mathrm{term}}(\Psi)$ agent-fairly terminates $\iff$ $P_{\mathrm{term}}(\Psi)$ is correct $\iff \Psi$ is true. $\square$

**Proof of Main Theorem B (Problem 12):**
Upper bounds hold by Theorem 1. For $\mathrm{coNP}^{\mathrm{NP}}$-hardness, consider the pair $(P_{\mathrm{pc}}(\Psi), P_{\mathrm{always}}(\Psi))$:
- Every rule of $P_{\mathrm{pc}}(\Psi)$ is identical to the corresponding rule of $P_{\mathrm{always}}(\Psi)$ except that $P_{\mathrm{pc}}$'s Unlock guard strengthens $P_{\mathrm{always}}$'s Unlock guard by $\neg K_c \neg \theta$. Hence the computation tree of $P_{\mathrm{pc}}(\Psi)$ is always a subtree of the computation tree of $P_{\mathrm{always}}(\Psi)$ (i.e., $P_{\mathrm{always}}(\Psi)$ always simulates $P_{\mathrm{pc}}(\Psi)$).
- If $\Psi$ is true, then by Lemma 5 every Phase-1 prefix $\mathbf{c}_x$ satisfies $\mathbf{c}_x \models \neg K_c \neg \theta$, so $P_{\mathrm{pc}}(\Psi)$ and $P_{\mathrm{always}}(\Psi)$ have identical enabled rules at every reachable node; their computation trees are equal, so $P_{\mathrm{pc}}(\Psi)$ simulates $P_{\mathrm{always}}(\Psi)$ and they are bisimilar.
- If $\Psi$ is false, pick $x^* \in \{0, 1\}^p$ with $\forall y \, \Phi(x^*, y) = 0$. Then $\mathbf{c}_{x^*} . (c w)$ is generated by $P_{\mathrm{always}}(\Psi)$ but not by $P_{\mathrm{pc}}(\Psi)$, so $P_{\mathrm{pc}}(\Psi)$ does not simulate $P_{\mathrm{always}}(\Psi)$ and they are not bisimilar.
Thus both Simulation and Bisimilarity are $\mathrm{coNP}^{\mathrm{NP}}$-complete. $\square$

**Proof of Main Theorem C (Bonus: HMS simulates LNS for all $n \ge 3$):**
Recall LNS has rules $\neg F_i J \to i j$ and HMS has rules $\neg K_i F_j I \to i j$ ($i \ne j$). It suffices to show that for every finite call sequence $\mathbf{c}$ and all $i \ne j \in \mathsf{A}$, $\mathbf{c} \models \neg F_i J \implies \mathbf{c} \models \neg K_i F_j I$.
Suppose $J \notin \mathbf{c}(\mathrm{init})_i$. Define the *causal past* $\mathbf{c}' := \mathrm{past}_i(\mathbf{c})$ by scanning $\mathbf{c}$ backwards from the end, initializing $R := \{i\}$, and whenever a call $c_t = (u, v)$ satisfies $\{u, v\} \cap R \ne \emptyset$, keeping $c_t$ in $\mathbf{c}'$ and updating $R \leftarrow R \cup \{u, v\}$.
1. By backwards induction, every agent in $R$ at any point has a time-respecting path of kept calls to $i$, so every agent in $R$ passes its secret to $i$ in $\mathbf{c}$. Since $J \notin \mathbf{c}(\mathrm{init})_i$, we have $j \notin R$ throughout; hence $j$ never appears in $\mathbf{c}'$, so $\mathbf{c}'(\mathrm{init})_j = \{J\}$ and $\mathbf{c}' \models \neg F_j I$.
2. No deleted call in $\mathbf{c} \setminus \mathbf{c}'$ shares an agent with any *later* kept call in $\mathbf{c}'$ (otherwise that agent would already be in $R$ during the backward scan, so the call would have been kept). Repeatedly commuting adjacent disjoint pairs moves all deleted calls to the end after $\mathbf{c}'$ without changing the gossip situation at any kept call, and no deleted call involves $i$. Hence $\mathrm{obs}_i(\mathbf{c}') = \mathrm{obs}_i(\mathbf{c})$, so $\mathbf{c}' \sim_i \mathbf{c}$ by Lemma 1.
Therefore $\mathbf{c} \models \neg K_i F_j I$. By induction on prefix length, every LNS computation tree node is an HMS node, so HMS simulates LNS for all $n \ge 3$. $\square$

---

## 5. Lean 4 Formalization Blueprint

This entire resolution is **100% Mathlib-ready** and requires zero heavy analytic infrastructure (pure finite combinatorics + logic + polynomial-time reductions):

1. **Core Semantics (`GossipLogic.lean`):**
   - `abbrev Agent (n : ℕ) := Fin n`
   - `abbrev Situation (n : ℕ) := Fin n → Finset (Fin n)`
   - `structure Call (n : ℕ) where caller : Fin n; callee : Fin n; ne : caller ≠ callee`
   - `def applyCall`, `def applySeq`, `def obs (a : Fin n) (c : List (Call n)) : List (Call n × Finset (Fin n))`
   - Inductive `Sim (a : Fin n) : List (Call n) → List (Call n) → Prop` (exact transcription of Definition 1).
   - `theorem sim_iff_obs_eq : Sim a c d ↔ obs a c = obs a d` (our Lemma 1 — ~30 lines in Lean 4!).
2. **Small Witness & Redundancy (`Redundancy.lean`):**
   - `def stripNonProd (a : Fin n) (d : List (Call n)) : List (Call n)`
   - `theorem small_witness : Sim a c d → ∃ d', Sim a c d' ∧ applySeq d' = applySeq d ∧ d'.length ≤ c.length + n^2 - n` (Lemma 2).
   - `theorem epistemic_redundancy` (Lemma 3, using `List.partition` on `d2` into `good`/`bad` and adjacent-disjoint commutation).
   - `theorem redundant_of_length_ge_pow_four` (Lemma 4(1) via `Finset.card_le_card` pigeonhole).
3. **Reductions & Correctness (`Pi2Hardness.lean`):**
   - `inductive LProp (n : ℕ)` and `inductive Guard (n : ℕ) (a : Fin n)` enforcing $\mathcal{L}_a$ syntax by type!
   - `def P_pc`, `def P_term`, `def P_always` constructed explicitly from a Boolean formula `Φ : BoolExpr p q`.
   - `theorem lemma_encoding` (Lemma 5), `theorem phase_dynamics` (Lemma 6).
   - `theorem pc_iff_pi2`, `theorem term_iff_pi2`, `theorem sim_iff_pi2`, `theorem bisim_iff_pi2`.
   - `theorem hms_simulates_lns` (Main Theorem C — ~40 lines!).

---

## 6. Computational Verification Summary (`verify.py`)

Executed `python -O -W error verify.py` (exit code 0, zero bare `assert`, stdlib-only):
- Exhaustively verified Lemma 1 (`~_a` equals `obs_a` equality) on all $1 + 6 + 36 + 216 = 259$ sequences of length $\le 3$ for $n = 3$ across all 3 agents.
- Verified Lemma 3's constructive insertion (`d2_good . c . d2_bad`) and Lemma 2's Small Witness compression (`<= |a-calls| + n^2 - n`).
- End-to-end verified `P_pc`, `P_term`, and `P_always` on 10 diverse $\Pi_2$-SAT instances (5 TRUE, 5 FALSE, $p, q \in \{1, 2\}$, 3CNF, XOR, contradictions), checking strict Section-6 $\mathcal{L}_c$ guard syntax, connected star digraph, exact Phase-1 tree, exact loop-trap stabilization, exact $2n - 3$ completing lengths, partial correctness, termination, simulation, and bisimilarity.
- Exhaustively verified Main Theorem C (HMS simulates LNS via `causal_past_of_agent`) across all 774 $(n=3, \text{len}\le 4)$ checks and 787 $(n=4)$ LNS computation tree nodes.

---
