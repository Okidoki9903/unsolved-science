# Resolution of Coman–Guedj–Zeriahi's Dimension-2 Monge–Ampère Domain Problems (`ARXM-30009`)

**Target Catalog Entry:** `ARXM-30009` (*Open problems in pluripotential theory*, S. Dinew, V. Guedj, and A. Zeriahi, `arXiv:1511.00705v1`, *Complex Variables and Elliptic Equations* **61** (2016), no. 7, 902–930).
**Primary Companion Source:** D. Coman, V. Guedj, and A. Zeriahi, *Domains of definition of Monge–Ampère operators on compact Kähler manifolds*, `arXiv:0705.4529v1`, *Mathematische Zeitschrift* **259** (2008), no. 2, 393–418 (`[CGZ08]`).
**Domain:** Complex Analysis / Pluripotential Theory / Nonlinear Elliptic PDEs (Complex Monge–Ampère Equations).
**Deliverables:**
- Proof & Audit: [`SOLUTION.md`](SOLUTION.md)
- Computational Verifier: [`verify.py`](verify.py) (100% Python stdlib, zero `assert`, passes `python -O -W error`).

---

## 1. Exact Verbatim Problem Statements & Primary Source Citations

### 1.1 Definitions and Questions in `ARXM-30009` (`arXiv:1511.00705v1`, Section 1.2)

Let $(X, \omega)$ be a compact Kähler manifold of complex dimension $n$, and let $\mathrm{PSH}(X, \omega)$ denote the set of all $\omega$-plurisubharmonic ($\omega$-psh) functions on $X$. We use the standard normalization $d^c = \frac{i}{2\pi}(\bar{\partial} - \partial)$, $dd^c = \frac{i}{\pi}\partial\bar{\partial}$, and write $\omega_\varphi := \omega + dd^c \varphi$.

> **Definition (`arXiv:1511.00705v1`, §1.2):** Fix $\varphi \in \mathrm{PSH}(X, \omega)$. We say that the complex Monge–Ampère measure $(\omega + dd^c \varphi)^n$ is well defined and write $\varphi \in \mathrm{DMA}(X, \omega)$, if there exists a Radon measure $\mu$ such that for any sequence $(\varphi_j)$ of smooth $\omega$-plurisubharmonic functions decreasing to $\varphi$ on $X$, the Monge–Ampère measures $(\omega + dd^c \varphi_j)^n$ converge weakly to $\mu$. If such is the case, one sets $(\omega + dd^c \varphi)^n := \mu$.

*(As remarked in `[DGZ16]`, §1.2 and `[CGZ08]`, §1, replacing smooth approximants by bounded $\omega$-psh approximants gives the same class $\mathrm{DMA}(X, \omega)$.)*

> **Question 5 [Coman–Guedj–Zeriahi] (`arXiv:1511.00705v1`, §1.2):**
> *Characterize $\mathrm{DMA}(X, \omega)$.*

> **Question 6 [Coman–Guedj–Zeriahi] (`arXiv:1511.00705v1`, §1.2):**
> *Is $\mathrm{DMA}(X, \omega)$ convex? If $\varphi \in \mathrm{DMA}(X, \omega)$ and $\psi \in \mathrm{PSH}(X, \omega)$, does it imply that $\max(\varphi, \psi) \in \mathrm{DMA}(X, \omega)$?*
>
> *We refer the reader to `[CGZ08]` for more open questions, notably a tentative candidate for describing $\mathrm{DMA}(X, \omega)$ in complex dimension $n = 2$.*

### 1.2 Exact Verbatim Questions in `[CGZ08]` (`arXiv:0705.4529v1`, §§5.2–5.3)

For complex dimension $n = 2$, Coman, Guedj, and Zeriahi defined the candidate class
$$\mathcal{E}(\omega, \omega) := \left\{ \varphi \in \mathrm{PSH}(X, \omega) \;\middle|\; (\omega + dd^c \varphi) \wedge \omega\big(\{\varphi = -\infty\}\big) = 0 \right\},$$
and posed two explicit open problems:

1. **Dimension-2 Inclusion Question (`[CGZ08]`, §5.3, *A candidate?*):**
   > **Question:** *Assume $n = \dim_{\mathbb{C}} X = 2$. Do we have $\mathrm{DMA}(X, \omega) \subset \mathcal{E}(\omega, \omega)$ and/or $\mathcal{E}(\omega, \omega) \subset \mathrm{DMA}(X, \omega)$?*

2. **Maximal-Lelong-Number Characterization & the $\varphi_\alpha$ Problem on $\mathbb{P}^2$ (`[CGZ08]`, §5.2):**
   On $X = \mathbb{P}^2$ with Fubini–Study form $\omega$ ($\int_{\mathbb{P}^2} \omega^2 = 1$) and homogeneous coordinates $[t:z:w]$, any $\varphi \in \mathrm{PSH}(\mathbb{P}^2, \omega)$ with Lelong number $\nu(\varphi, p) = 1$ at $p = [1:0:0]$ decomposes uniquely as
   $$\varphi([t:z:w]) = \frac{1}{2}\log\frac{|z|^2 + |w|^2}{|t|^2 + |z|^2 + |w|^2} + u([z:w]), \qquad u \in \mathrm{PSH}(\mathbb{P}^1, \omega'). \tag{1}$$
   > *It is an interesting question whether $\varphi \in \mathrm{DMA}(\mathbb{P}^2, \omega)$ if $u \in \mathcal{E}(\mathbb{P}^1, \omega')$. A concrete example is*
   > $$\varphi_\alpha([t:z:w]) := \frac{1}{2}\log\frac{|z|^2 + |w|^2}{|t|^2 + |z|^2 + |w|^2} - \left[1 - \frac{1}{2}\log\frac{|z|^2}{|z|^2 + |w|^2}\right]^\alpha, \qquad 0 < \alpha < 1.$$
   > *Then $\varphi_\alpha \notin \mathcal{E}(\mathbb{P}^2, \omega)$ since it has positive Lelong number at $p$, and $\varphi_\alpha \notin \mathrm{DMA}_{\mathrm{loc}}(\mathbb{P}^2, \omega)$ if $\alpha \ge 1/2$. It would be of interest to know if $\varphi_\alpha \in \mathrm{DMA}(\mathbb{P}^2, \omega)$ for some $\alpha \in [1/2, 1]$.*

---

## 2. Main Results

We resolve the `[CGZ08]` §5.2 characterization problem on $\mathbb{P}^2$ in full generality (for arbitrary — not merely toric — decreasing bounded approximations, settling $\varphi_\alpha$ across the entire closed range $\alpha \in [1/2, 1]$), extend the global inclusion direction of `[CGZ08]` §5.3 from $\mathrm{DMA} \cap \mathcal{G}(X, \omega)$ (proved by Liu `[Liu25]` using Andersson–Witt Nyström–Wulcan `[AWNW22]`) to all of $\mathrm{DMA}(X, \omega)$ on every compact Kähler surface (and $\mathrm{DMA}_2$ in all dimensions $n \ge 2$), and establish the complete toric characterization on $\mathbb{P}^2$:

- **Theorem 1 (Exact Limiting Difference Formula & Global Inclusion in $n = 2$).** Let $(X, \omega)$ be any compact Kähler surface ($\dim_{\mathbb{C}} X = 2$), $\varphi \in \mathrm{PSH}(X, \omega)$ with $\varphi \le 0$, $v \in C^\infty(X) \cap \mathrm{PSH}(X, \omega)$ with $v \le 0$, and $\chi \in C^\infty(X)$. Setting $\varphi_j := \max(\varphi, -j)$ and $\psi_j := \max(\varphi, v - j)$, we have
  $$\lim_{j \to \infty} \int_X \chi \Big( (\omega + dd^c \varphi_j)^2 - (\omega + dd^c \psi_j)^2 \Big) = \int_{\{\varphi = -\infty\}} (-v)\, dd^c \chi \wedge (\omega + dd^c \varphi).$$
  Consequently, on every compact Kähler surface $(X, \omega)$,
  $$\mathrm{DMA}(X, \omega) \;\subset\; \mathcal{E}(\omega, \omega).$$
  More generally, on every compact Kähler manifold $(X, \omega)$ of dimension $n \ge 2$, letting $\mathrm{DMA}_2(X, \omega)$ denote the set of $\varphi \in \mathrm{PSH}(X, \omega)$ such that $(\omega + dd^c \varphi_j)^2 \wedge \omega^{n-2}$ converges weakly to the same Radon measure for every sequence of smooth (equivalently, bounded) $\omega$-psh functions $\varphi_j \downarrow \varphi$, we have
  $$\mathrm{DMA}_2(X, \omega) \;\subset\; \mathcal{E}(\omega^{n-1}, \omega) := \left\{ \varphi \in \mathrm{PSH}(X, \omega) \;\middle|\; (\omega + dd^c \varphi) \wedge \omega^{n-1}\big(\{\varphi = -\infty\}\big) = 0 \right\}.$$

- **Theorem 2 (Complete Resolution of `[CGZ08]` §5.2 & the $\varphi_\alpha$ Problem on $\mathbb{P}^2$).** Let $\varphi \in \mathrm{PSH}(\mathbb{P}^2, \omega)$ have Lelong number $\nu(\varphi, p) = 1$ at $p = [1:0:0]$, decomposed as in $(1)$ with $u \in \mathrm{PSH}(\mathbb{P}^1, \omega')$. Then the following are equivalent:
  1. $\varphi \in \mathrm{DMA}(\mathbb{P}^2, \omega)$;
  2. $u \in \mathcal{E}(\mathbb{P}^1, \omega')$ (i.e., $(\omega' + dd^c u)(\{u = -\infty\}) = 0$);
  3. $\varphi \in \mathcal{E}(\omega, \omega)$.

  When these hold, $(\omega + dd^c \varphi)^2 = \delta_p$ for **every** decreasing sequence $\psi_j \in \mathrm{PSH}(\mathbb{P}^2, \omega) \cap L^\infty(\mathbb{P}^2)$ converging to $\varphi$ (with no symmetry or toricity assumption on $(\psi_j)$). In particular:
  - **For every $\alpha \in (0, 1)$** (including the entire half-open range $\alpha \in [1/2, 1)$), $\varphi_\alpha \in \mathrm{DMA}(\mathbb{P}^2, \omega)$ with $(\omega + dd^c \varphi_\alpha)^2 = \delta_p$, yielding an explicit continuum of functions in $\mathrm{DMA}(\mathbb{P}^2, \omega) \setminus \big(\mathcal{E}(\mathbb{P}^2, \omega) \cup \mathrm{DMA}_{\mathrm{loc}}(\mathbb{P}^2, \omega)\big)$; at the endpoint $\alpha = 1$, $u_1 = g - 1$ satisfies $\omega' + dd^c u_1 = \delta_{[0:1]}$, so $u_1 \notin \mathcal{E}(\mathbb{P}^1, \omega')$ and $\varphi_1 \notin \mathrm{DMA}(\mathbb{P}^2, \omega)$ (by `[CGZ08]`, Prop. 5.2), completely settling the closed range $\alpha \in [1/2, 1]$.
  - Across the entire cone $\mathcal{C}_p := \{\varphi \in \mathrm{PSH}(\mathbb{P}^2, \omega) : \nu(\varphi, p) = 1\}$, $\mathrm{DMA}(\mathbb{P}^2, \omega) \cap \mathcal{C}_p = \mathcal{E}(\omega, \omega) \cap \mathcal{C}_p$ is **convex** and **stable under $\varphi \mapsto \max(\varphi, \psi)$** for every $\psi \in \mathrm{PSH}(\mathbb{P}^2, \omega)$ with $\nu(\psi, p) = 1$ (answering Question 6 affirmatively on $\mathcal{C}_p$).

- **Theorem 3 (Complete Toric Characterization on $\mathbb{P}^2$).** Let $\varphi \in \mathrm{PSH}(\mathbb{P}^2, \omega)$ be toric (invariant under $(S^1)^2$), with convex potential $U : \mathbb{R}^2 \to \mathbb{R}$ and Legendre transform $U^* : \Delta \to (-\infty, +\infty]$ on the moment $2$-simplex $\Delta = \{(\xi, \eta) : \xi \ge 0,\, \eta \ge 0,\, \xi + \eta \le 1\}$, and let $D := \{U^* < +\infty\}$. Then $\varphi \in \mathcal{E}(\omega, \omega)$ if and only if $\overline{D}$ meets all three edges of $\Delta$, which holds if and only if every decreasing sequence of bounded toric $\omega$-psh functions $\psi_j \downarrow \varphi$ converges weakly to the same Radon measure $\mu(\varphi) + \sum_{k=0}^{2} |C_k|\,\delta_{p_k}$, where $\mu(\varphi) := \lim_{j \to \infty} \mathbf{1}_{\{\varphi > -j\}}(\omega + dd^c \max(\varphi, -j))^2$ is the non-pluripolar Monge–Ampère measure of $\varphi$ (equivalently, the pushforward of $2\,\mathrm{Leb}|_{D^\circ}$ under $\nabla U^*$), $C_0, C_1, C_2$ are the (possibly empty) corner components of $\Delta \setminus \overline{D}$ adjacent to the three torus-fixed points $p_0, p_1, p_2 \in \mathbb{P}^2$, and $|C_k| = 2\,\mathrm{Area}(C_k)$.

### Separation of Prior Results, New Results, and Remaining Open Frontier

| Component | Status | Attribution |
|---|---|---|
| $\mathrm{DMA}_{\mathrm{loc}}(X, \omega) = W^{1,2}(X) \cap \mathrm{PSH}(X, \omega)$ ($n=2$); $\mathcal{E}(X, \omega) \subset \mathrm{DMA}(X, \omega)$ | Known | Błocki (2004, 2006); Guedj–Zeriahi (2007); `[CGZ08]` |
| Direct sums $\varphi(z, w) = u(z) + v(w)$ on $\mathbb{P}^1 \times \mathbb{P}^1$: $\varphi \in \mathrm{DMA} \iff \varphi \in \mathcal{E}(\omega, \omega)$ | Known | `[CGZ08]` Proposition 5.1 |
| For $\varphi = v_p + u \circ \pi$ on $\mathbb{P}^2$: $u \notin \mathcal{E}(\mathbb{P}^1, \omega') \implies \varphi \notin \mathrm{DMA}(\mathbb{P}^2, \omega)$; $\varphi_\alpha \in \mathrm{DMA}_{\mathrm{loc}} \iff \alpha < 1/2$ | Known | `[CGZ08]` Proposition 5.2 & §5.2 |
| $\mathrm{DMA}(X, \omega) \cap \mathcal{G}(X, \omega) \subset \mathcal{E}(\omega, \omega)$ on compact Kähler surfaces via competing sequences and the "kyrka" limit formula on $\mathcal{G}(X, \omega)$ | Known | Andersson–Witt Nyström–Wulcan `[AWNW22]` (Thm. 6.8); Liu `[Liu25]` (Prop. 3.1) |
| **Exact Limiting Difference Formula & $\mathrm{DMA}(X, \omega) \subset \mathcal{E}(\omega, \omega)$ for ALL compact Kähler surfaces (dropping $\mathcal{G}$, essential since $\varphi_\alpha \notin \mathcal{G}$ for $\alpha \ge 1/2$), plus $\mathrm{DMA}_2 \subset \mathcal{E}(\omega^{n-1}, \omega)$ for all $n \ge 2$** | **NEW (Extends `[Liu25]` Prop. 3.1 / `[AWNW22]` Thm. 6.8 from $\mathrm{DMA} \cap \mathcal{G}$ to all of $\mathrm{DMA}$)** | **Theorem 1 (this work)** |
| **Complete equivalence $\varphi = v_p + u \circ \pi \in \mathrm{DMA}(\mathbb{P}^2, \omega) \iff u \in \mathcal{E}(\mathbb{P}^1, \omega')$ for ALL $u$ and ALL (non-toric) approximations; $\varphi_\alpha \in \mathrm{DMA}(\mathbb{P}^2, \omega)$ for ALL $\alpha \in (0, 1)$** | **NEW (Unconditionally Proved)** | **Theorem 2 (this work)** |
| **Complete toric characterization on $\mathbb{P}^2$ via moment-simplex Legendre duality** | **NEW (Unconditionally Proved)** | **Theorem 3 (this work)** |
| Whether $\mathcal{E}(\omega, \omega) \subset \mathrm{DMA}(X, \omega)$ holds for arbitrary non-conical $\varphi$ on general compact Kähler surfaces $(X, \omega)$ | Still Open | `[CGZ08]` §5.3 (reverse direction) |

---

## 3. Mandatory 7-Layer Prior-Art Clearance Audit

| Layer | Source / Query | Result |
|---|---|---|
| **1. Local git branches** | `git branch -a` in `D:\conjectures_tmp\unsolved-science-fork` and `C:\Users\s6lem\.t3\projects\conjectures` | **CLEAR** — zero branches touching `ARXM-30009`, pluripotential theory, or Coman–Guedj–Zeriahi. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | `gh api search/issues` for `ARXM-30009`, `pluripotential`, `Coman`, `Guedj`, `DMA` | **CLEAR** — only spec-audit PRs (`#1719`, `#3087`, `#3107`, `#3496`); zero solution PRs for `ARXM-30009` or any Coman–Guedj–Zeriahi problem. |
| **3. Verbatim primary sources** | Fetched TeX sources directly from `https://arxiv.org/e-print/1511.00705` and `https://arxiv.org/e-print/0705.4529` | **VERIFIED** — exact definitions, normalizations, and verbatim problem statements extracted directly from LaTeX sources. |
| **4. Literature search (2000–2026)** | Web search + arXiv API for `DMA(X, omega)`, `E(omega, omega)`, `varphi_alpha`, `Coman Guedj Zeriahi`, `Lelong number 1`, and competing-sequence Monge–Ampère limits | **PARTIAL PRIOR ART CREDITED** — Andersson–Witt Nyström–Wulcan (`arXiv:2106.10883`, *Crelle* 792, 2022, Thm. 6.8) and Liu (`arXiv:2412.03445v3`, 2025, Prop. 3.1) prove $\mathrm{DMA}(X, \omega) \cap \mathcal{G}(X, \omega) \subset \mathcal{E}(\omega, \omega)$ via competing sequences; Theorem 1 drops the $\mathcal{G}$ assumption (needed here since $\varphi_\alpha \notin \mathcal{G}$ for $\alpha \ge 1/2$). No prior work addresses `[CGZ08]` §5.2 ($\varphi_\alpha \in \mathrm{DMA}$ for $\alpha \in [1/2, 1)$ and full equivalence on $\mathcal{C}_p$) or the toric characterization (Theorem 3). Other problems in `1511.00705` resolved elsewhere include Q7 (Li–Xia 2023), Q29 (Chiose 2016), Q30 (Guedj–Lu 2022), Q39 (Dinew–Śleczka). |
| **5. DataCite Zenodo API** | `https://api.datacite.org/dois?prefix=10.5281&query=...` for `ARXM-30009`, `Dinew Guedj Zeriahi pluripotential`, `Coman Guedj Zeriahi DMA`, `Monge-Ampere domain of definition compact Kahler` | **CLEAR** — `total = 0` for all four queries. |
| **6. Credit & separation** | Explicit table in §2 separating Błocki, Guedj–Zeriahi, and `[CGZ08]` from Theorems 1–3 | **VERIFIED**. |
| **7. Self-audit & computation** | Line-by-line check of every integration by parts, Portmanteau direction, plurifine locality step, Green bound, Stokes identity, and mollification limit, backed by `verify.py` | **VERIFIED** — `python -O -W error verify.py` exits `0` and prints `ALL CHECKS PASSED`. |

---

## 4. Proof of Theorem 1 ($\mathrm{DMA}(X, \omega) \subset \mathcal{E}(\omega, \omega)$)

### Lemma 1 ($\widehat{\mathrm{DMA}}_1$ Continuity and Plurifine Locality for $1$-Fold Currents)

Let $(X, \omega)$ be a compact Kähler manifold of complex dimension $n \ge 2$, and let $\eta = \eta^{(1)} \wedge \dots \wedge \eta^{(n-1)}$ be a wedge product of smooth Kähler $(1,1)$-forms on $X$ (in particular, when $n = 2$, any smooth Kähler $(1,1)$-form). Let $\varphi \in \mathrm{PSH}(X, \omega)$ satisfy $\varphi \le 0$.

1. For every decreasing sequence $\phi_k \in \mathrm{PSH}(X, \omega) \cap L^\infty(X)$ with $\phi_k \downarrow \varphi$ ($\phi_k \le 0$) and every nonnegative $u \in \mathrm{PSH}(X, \omega) \cap L^\infty(X)$, we have $\varphi \in L^1(\omega_u \wedge \eta)$ and
   $$\lim_{k \to \infty} \int_X u\,\omega_{\phi_k} \wedge \eta = \int_X u\,\omega_\varphi \wedge \eta. \tag{2}$$
2. Let $v \in C^\infty(X) \cap \mathrm{PSH}(X, \omega)$ with $v \le 0$, and set $\psi_j := \max(\varphi, v - j)$ and $W_j := \{\varphi > v - j\}$. Then as positive Radon measures on $X$,
   $$\mathbf{1}_{W_j}\,\omega_{\psi_j} \wedge \eta = \mathbf{1}_{W_j}\,\omega_\varphi \wedge \eta. \tag{3}$$

#### Proof of Lemma 1

**Part 1.** Since $u \in \mathrm{PSH}(X, \omega) \cap L^\infty(X)$ is bounded and upper semicontinuous (USC), and $\omega_{\phi_k} \wedge \eta \xrightarrow{w^*} \omega_\varphi \wedge \eta$ weakly as Radon measures, the Portmanteau theorem for bounded USC functions gives the upper bound
$$\limsup_{k \to \infty} \int_X u\,\omega_{\phi_k} \wedge \eta \le \int_X u\,\omega_\varphi \wedge \eta. \tag{4}$$

For the lower bound, let $u^{(m)} \in C^\infty(X) \cap \mathrm{PSH}(X, \omega)$ be a decreasing sequence of smooth $\omega$-psh functions with $u^{(m)} \downarrow u$ (which exists by Błocki–Kołodziej 2007; since $u \ge 0$, we have $0 \le u \le u^{(m)} \le \|u\|_\infty + 1$). For any fixed $k$ and $m$, since $\phi_k$ is bounded, we may approximate $\phi_k$ by smooth $\omega$-psh functions decreasing to $\phi_k$ and apply Stokes' theorem together with $d\eta = 0$ and Bedford–Taylor convergence to obtain
$$\int_X u^{(m)}\,\omega_{\phi_k} \wedge \eta = \int_X u^{(m)}\,\omega \wedge \eta + \int_X \phi_k\,dd^c u^{(m)} \wedge \eta = \int_X u^{(m)}\,\omega \wedge \eta - \int_X \phi_k\,\omega \wedge \eta + \int_X \phi_k\,\omega_{u^{(m)}} \wedge \eta. \tag{5}$$
Holding $m$ fixed and letting $k \to \infty$: the left-hand side converges to $\int_X u^{(m)}\,\omega_\varphi \wedge \eta$ (since $u^{(m)}$ is smooth); on the right-hand side, $\phi_k \le 0$ decreases monotonically to $\varphi$, so the Monotone Convergence Theorem gives
$$\int_X u^{(m)}\,\omega_\varphi \wedge \eta = \int_X u^{(m)}\,\omega \wedge \eta - \int_X \varphi\,\omega \wedge \eta + \int_X \varphi\,\omega_{u^{(m)}} \wedge \eta. \tag{6}$$
(Note that $\varphi \in L^1(\omega \wedge \eta)$, and the nonnegativity of the left-hand side guarantees $\int_X (-\varphi)\,\omega_{u^{(m)}} \wedge \eta < +\infty$.) Now let $m \to \infty$ in $(6)$:
- Since $u^{(m)} \downarrow u \ge 0$, the Monotone Convergence Theorem yields $\int_X u^{(m)}\,\omega_\varphi \wedge \eta \downarrow \int_X u\,\omega_\varphi \wedge \eta$ and $\int_X u^{(m)}\,\omega \wedge \eta \downarrow \int_X u\,\omega \wedge \eta$.
- Since $-\varphi \ge 0$ is lower semicontinuous (LSC) and $\omega_{u^{(m)}} \wedge \eta \xrightarrow{w^*} \omega_u \wedge \eta$ weakly, the Portmanteau theorem for nonnegative LSC functions gives
  $$\liminf_{m \to \infty} \int_X (-\varphi)\,\omega_{u^{(m)}} \wedge \eta \ge \int_X (-\varphi)\,\omega_u \wedge \eta, \quad \text{i.e.,} \quad \limsup_{m \to \infty} \int_X \varphi\,\omega_{u^{(m)}} \wedge \eta \le \int_X \varphi\,\omega_u \wedge \eta.$$
  In particular $\int_X (-\varphi)\,\omega_u \wedge \eta < +\infty$, so $\varphi \in L^1(\omega_u \wedge \eta)$.

Passing to the limit $m \to \infty$ in $(6)$ therefore yields
$$\int_X u\,\omega_\varphi \wedge \eta \le \int_X u\,\omega \wedge \eta - \int_X \varphi\,\omega \wedge \eta + \int_X \varphi\,\omega_u \wedge \eta. \tag{7}$$
On the other hand, holding $k$ fixed in $(5)$ and letting $m \to \infty$ (using Bedford–Taylor convergence for the bounded $\omega$-psh functions $u^{(m)} \downarrow u$ and $\phi_k \in L^\infty(X)$) gives
$$\int_X u\,\omega_{\phi_k} \wedge \eta = \int_X u\,\omega \wedge \eta - \int_X \phi_k\,\omega \wedge \eta + \int_X \phi_k\,\omega_u \wedge \eta.$$
Letting $k \to \infty$ via the Monotone Convergence Theorem (since $\phi_k \downarrow \varphi \le 0$ and $\varphi \in L^1(\omega \wedge \eta) \cap L^1(\omega_u \wedge \eta)$), the right-hand side converges to the right-hand side of $(7)$, so
$$\lim_{k \to \infty} \int_X u\,\omega_{\phi_k} \wedge \eta = \int_X u\,\omega \wedge \eta - \int_X \varphi\,\omega \wedge \eta + \int_X \varphi\,\omega_u \wedge \eta \ge \int_X u\,\omega_\varphi \wedge \eta. \tag{8}$$
Combining $(4)$ and $(8)$ establishes $(2)$.

**Part 2.** Set $\phi_k := \max(\varphi, -k)$ for $k \in \mathbb{N}$. For each $k$, the bounded $\omega$-psh functions $\phi_k$ and $\phi_{k+1}$ coincide on the plurifine open set $\{\varphi > -k\}$. By Bedford–Taylor's plurifine locality theorem (Bedford–Taylor 1987, Theorem 4.1), the measures $\mu_k := \mathbf{1}_{\{\varphi > -k\}}\,\omega_{\phi_k} \wedge \eta$ form an increasing sequence of positive Radon measures: $\mu_k \le \mu_{k+1}$ and $\mathbf{1}_{\{\varphi > -k\}}\,\mu_m = \mu_k$ for all $m \ge k$. Let $\mu_\infty := \lim_{k \to \infty} \mu_k$.

For any integer $s \ge 1$, set $u_s := \max(\varphi/s + 1, 0) \in \mathrm{PSH}(X, \omega) \cap L^\infty(X)$ (since $\varphi \le 0$ and $s \ge 1$, $\omega + dd^c(\varphi/s) = (1 - 1/s)\omega + \frac{1}{s}\omega_\varphi \ge 0$). Because $\{u_s > 0\} = \{\varphi > -s\}$, for every $k > s$ we have $u_s\,\omega_{\phi_k} \wedge \eta = u_s\,\mu_k$. For every nonnegative $f \in C^0(X)$, $f u_s$ is bounded and USC, so Portmanteau gives
$$\int_X f u_s\,d\mu_\infty = \lim_{k \to \infty} \int_X f u_s\,d\mu_k = \lim_{k \to \infty} \int_X f u_s\,\omega_{\phi_k} \wedge \eta \le \int_X f u_s\,\omega_\varphi \wedge \eta,$$
hence $u_s\,\mu_\infty \le u_s\,\omega_\varphi \wedge \eta$ as positive Radon measures. On the other hand, applying Part 1 with $u = u_s$ yields equality of total masses:
$$\int_X u_s\,d\mu_\infty = \lim_{k \to \infty} \int_X u_s\,\omega_{\phi_k} \wedge \eta = \int_X u_s\,\omega_\varphi \wedge \eta.$$
Consequently, $u_s\,\mu_\infty = u_s\,\omega_\varphi \wedge \eta$ as measures for every $s \ge 1$. Letting $s \to \infty$ (as $u_s \uparrow \mathbf{1}_{\{\varphi > -\infty\}}$) gives
$$\mu_\infty = \mathbf{1}_{\{\varphi > -\infty\}}\,\omega_\varphi \wedge \eta. \tag{9}$$

Finally, fix $j \in \mathbb{N}$ and choose $k > j + \|v\|_\infty$. On the plurifine open set $W_j = \{\varphi > v - j\}$, we have $\varphi > v - j \ge -\|v\|_\infty - j > -k$, so the two bounded $\omega$-psh functions $\psi_j = \max(\varphi, v - j)$ and $\phi_k = \max(\varphi, -k)$ coincide on $W_j$. By plurifine locality,
$$\mathbf{1}_{W_j}\,\omega_{\psi_j} \wedge \eta = \mathbf{1}_{W_j}\,\omega_{\phi_k} \wedge \eta = \mathbf{1}_{W_j}\,\mu_k = \mathbf{1}_{W_j}\,\mu_\infty = \mathbf{1}_{W_j}\,\omega_\varphi \wedge \eta,$$
where the third equality holds because $W_j \subset \{\varphi > -k\}$ implies $\mathbf{1}_{W_j}\,\mu_m = \mathbf{1}_{W_j}\,\mu_k$ for all $m \ge k$. This proves $(3)$. $\square$

---

### Proof of Theorem 1

Let $(X, \omega)$ be a compact Kähler manifold of dimension $n \ge 2$, and set $\Theta := \omega^{n-2}$ (when $n = 2$, $\Theta = 1$). Let $\varphi \in \mathrm{PSH}(X, \omega)$ with $\varphi \le 0$, $v \in C^\infty(X) \cap \mathrm{PSH}(X, \omega)$ with $v \le 0$, and $\chi \in C^\infty(X)$. Put
$$\varphi_j := \max(\varphi, -j), \qquad \psi_j := \max(\varphi, v - j), \qquad g_j := \varphi_j - \psi_j.$$
Notice that for every $x \in X$:
$$g_j(x) = \min\big(-v(x),\, \max(0, -j - \varphi(x))\big) \in [0, \|v\|_\infty],$$
with $g_j(x) = 0$ on $\{\varphi \ge -j\}$ and $g_j(x) = -v(x)$ on $\{\varphi \le v - j\}$.

**Step 1 (Integration by parts).** Since $\varphi_j, \psi_j \in \mathrm{PSH}(X, \omega) \cap L^\infty(X)$ and $d\Theta = 0$, approximating $\varphi_j, \psi_j$ by decreasing sequences of smooth $\omega$-psh functions (Błocki–Kołodziej 2007), applying Stokes' theorem, and passing to the limit via Bedford–Taylor convergence gives
$$\int_X \chi \big(\omega_{\varphi_j}^2 - \omega_{\psi_j}^2\big) \wedge \Theta = \int_X \chi\,dd^c(\varphi_j - \psi_j) \wedge (\omega_{\varphi_j} + \omega_{\psi_j}) \wedge \Theta = \int_X g_j\,dd^c \chi \wedge (\omega_{\varphi_j} + \omega_{\psi_j}) \wedge \Theta. \tag{10}$$
Choose $C > 0$ large enough that $C\omega + dd^c \chi$ is a smooth Kähler $(1,1)$-form on $X$, so that $\eta_1 := (C\omega + dd^c \chi) \wedge \Theta$ and $\eta_2 := C\omega \wedge \Theta$ are both wedge products of smooth Kähler $(1,1)$-forms on $X$. Then $dd^c \chi \wedge \Theta = \eta_1 - \eta_2$, so it suffices to evaluate, for any wedge product $\eta$ of $n-1$ smooth Kähler $(1,1)$-forms,
$$A_j(\eta) := \int_X g_j\,\omega_{\varphi_j} \wedge \eta, \qquad B_j(\eta) := \int_X g_j\,\omega_{\psi_j} \wedge \eta.$$

**Step 2 (Limit of $A_j(\eta)$).** Since $\varphi$ is USC, the set $U_j := \{\varphi < -j\}$ is open in $X$. On $X \setminus U_j = \{\varphi \ge -j\}$, $g_j \equiv 0$. On the open set $U_j$, $\varphi_j = \max(\varphi, -j) \equiv -j$ is constant, so the distribution $dd^c \varphi_j$ vanishes identically on $U_j$ and therefore $\omega_{\varphi_j}|_{U_j} = \omega|_{U_j}$. Hence
$$A_j(\eta) = \int_{U_j} g_j\,\omega \wedge \eta.$$
Because $0 \le g_j \le \|v\|_\infty$, $\omega \wedge \eta$ is a smooth volume form, and $U_j \downarrow \{\varphi = -\infty\}$ (which has Lebesgue measure zero since $\varphi \in L^1(X)$), the Dominated Convergence Theorem yields
$$\lim_{j \to \infty} A_j(\eta) = 0. \tag{11}$$

**Step 3 (Limit of $B_j(\eta)$).** Partition $X$ into three disjoint Borel sets:
$$E_1 := \{\varphi \ge -j\}, \qquad E_2 := \{v - j < \varphi < -j\}, \qquad E_3 := \{\varphi \le v - j\} = X \setminus W_j.$$
- On $E_1$: $g_j \equiv 0$, so $\int_{E_1} g_j\,\omega_{\psi_j} \wedge \eta = 0$.
- On $E_2 \subset W_j$: by Lemma 1(2), $\mathbf{1}_{E_2}\,\omega_{\psi_j} \wedge \eta = \mathbf{1}_{E_2}\,\omega_\varphi \wedge \eta$. Since $E_2 \subset \{-j - \|v\|_\infty < \varphi < -j\}$,
  $$0 \le \int_{E_2} g_j\,\omega_{\psi_j} \wedge \eta \le \|v\|_\infty \int_{\{-j - \|v\|_\infty < \varphi < -j\}} \omega_\varphi \wedge \eta \xrightarrow{j \to \infty} 0$$
  by the Dominated Convergence Theorem for the finite positive Radon measure $\omega_\varphi \wedge \eta$ (as $\mathbf{1}_{\{-j-\|v\|_\infty < \varphi < -j\}} \to 0$ pointwise everywhere on $X$).
- On $E_3 = X \setminus W_j$: $g_j \equiv -v$. Using Lemma 1(2) on $W_j$,
  $$\int_{E_3} g_j\,\omega_{\psi_j} \wedge \eta = \int_X (-v)\,\omega_{\psi_j} \wedge \eta - \int_{W_j} (-v)\,\omega_\varphi \wedge \eta.$$
  As $j \to \infty$: the first term converges to $\int_X (-v)\,\omega_\varphi \wedge \eta$ because $(-v)\,\eta$ is smooth and $\omega_{\psi_j} \xrightarrow{w^*} \omega_\varphi$ weakly; the second term increases to $\int_{\{\varphi > -\infty\}} (-v)\,\omega_\varphi \wedge \eta$ by the Monotone Convergence Theorem (since $W_j \uparrow \{\varphi > -\infty\}$ and $-v \ge 0$). Subtracting gives
  $$\lim_{j \to \infty} B_j(\eta) = \int_X (-v)\,\omega_\varphi \wedge \eta - \int_{\{\varphi > -\infty\}} (-v)\,\omega_\varphi \wedge \eta = \int_{\{\varphi = -\infty\}} (-v)\,\omega_\varphi \wedge \eta. \tag{12}$$

Combining $(10)$, $(11)$, and $(12)$ with $dd^c \chi \wedge \Theta = \eta_1 - \eta_2$ proves the Exact Limiting Difference Formula:
$$\lim_{j \to \infty} \int_X \chi \big(\omega_{\varphi_j}^2 - \omega_{\psi_j}^2\big) \wedge \omega^{n-2} = \int_{\{\varphi = -\infty\}} (-v)\,dd^c \chi \wedge \omega_\varphi \wedge \omega^{n-2}. \tag{13}$$

**Step 4 (Deduction of $\mathrm{DMA}_2(X, \omega) \subset \mathcal{E}(\omega^{n-1}, \omega)$).** Assume $\varphi \in \mathrm{DMA}_2(X, \omega)$ (when $n = 2$, $\mathrm{DMA}_2(X, \omega) = \mathrm{DMA}(X, \omega)$). Since both $\varphi_j \downarrow \varphi$ and $\psi_j \downarrow \varphi$ are decreasing sequences of bounded $\omega$-psh functions, $\omega_{\varphi_j}^2 \wedge \omega^{n-2}$ and $\omega_{\psi_j}^2 \wedge \omega^{n-2}$ have the same weak limit, so the left-hand side of $(13)$ vanishes for every $v \in C^\infty(X) \cap \mathrm{PSH}(X, \omega)$ with $v \le 0$ and every $\chi \in C^\infty(X)$.

Now let $f \in C^\infty(X)$ be arbitrary. Choose $\varepsilon > 0$ small enough that $\omega + \varepsilon dd^c f > 0$ on $X$, and choose $M > 0$ large enough that $v_1 := \varepsilon f - M \le 0$ and $v_2 := -M \le 0$. Both $v_1, v_2$ belong to $C^\infty(X) \cap \mathrm{PSH}(X, \omega)$ with $v_1, v_2 \le 0$, and $(-v_2) - (-v_1) = \varepsilon f$. Subtracting $(13)$ for $v_1$ from $(13)$ for $v_2$ yields
$$\int_{\{\varphi = -\infty\}} f\,dd^c \chi \wedge \omega_\varphi \wedge \omega^{n-2} = 0 \qquad \forall f, \chi \in C^\infty(X). \tag{14}$$
For any $x_0 \in X$, take a holomorphic coordinate ball $B(x_0, 2r) \subset X$, a function $\chi \in C^\infty(X)$ equal to $|z - x_0|^2$ on $B(x_0, r)$ (so $dd^c \chi \ge c_0 \omega$ on $B(x_0, r)$ for a constant $c_0 > 0$), and a cutoff $f \in C^\infty_c(B(x_0, r))$ with $0 \le f \le 1$ and $f \equiv 1$ on $B(x_0, r/2)$. Substituting $(f, \chi)$ into $(14)$ gives
$$0 = \int_{\{\varphi = -\infty\}} f\,dd^c \chi \wedge \omega_\varphi \wedge \omega^{n-2} \ge c_0 \int_{B(x_0, r/2) \cap \{\varphi = -\infty\}} \omega_\varphi \wedge \omega^{n-1} \ge 0.$$
Covering the compact manifold $X$ by finitely many such balls $B(x_0, r/2)$ yields $\int_{\{\varphi = -\infty\}} \omega_\varphi \wedge \omega^{n-1} = 0$, i.e., $\varphi \in \mathcal{E}(\omega^{n-1}, \omega)$ (and when $n = 2$, $\varphi \in \mathcal{E}(\omega, \omega)$). $\square$

---

## 5. Proof of Theorem 2 (Complete Resolution of `[CGZ08]` §5.2 on $\mathbb{P}^2$)

We first assemble two self-contained technical lemmas.

### Lemma 2 (Polar-Non-Charging Measures and Quasicontinuity Covers on $\mathbb{P}^1$)

Let $u \in \mathcal{E}(\mathbb{P}^1, \omega')$, so $\nu := \omega' + dd^c u$ is a probability measure on $\mathbb{P}^1$ satisfying $\nu(\{u = -\infty\}) = 0$.
1. $\nu(P) = 0$ for every polar set $P \subset \mathbb{P}^1$.
2. In the affine chart $\mathbb{C} \subset \mathbb{P}^1$, let $\Phi(z) := \frac{1}{2}\log(1 + |z|^2) + u([z:1]) \in \mathrm{SH}(\mathbb{C})$ (so $dd^c \Phi = \nu|_{\mathbb{C}}$). For any disk $\mathbb{D}(z_0, r) \subset \mathbb{C}$, there exists a decreasing sequence of open sets $O_1 \supset O_2 \supset \cdots$ in $\mathbb{C}$ such that $\lim_{m \to \infty} \nu(O_m) = 0$ and $\Phi|_{K_m}$ is continuous (hence bounded below by some $-L_m > -\infty$) on the compact set $K_m := \overline{\mathbb{D}(z_0, r)} \setminus O_m$.

#### Proof of Lemma 2

**Part 1.** Suppose for contradiction that $\nu(P) > 0$ for a polar Borel set $P \subset \mathbb{P}^1$. By inner regularity of $\nu$ and rotating $\mathbb{P}^1$, there exists a compact polar set $K \subset P \cap \{u > -\infty\} \cap \mathbb{D}(0, R_1)$ with $\nu(K) > 0$. By inner regularity again, there exists $M > 0$ and a compact subset $K' \subset K$ with $\nu(K') > 0$ such that $\Phi(z) \ge -M$ for all $z \in K'$. Writing the Riesz representation $\Phi(z) = h(z) + \int_{\mathbb{D}(0, 2R_1)} \log|z - \zeta|\,d\nu(\zeta)$ on $\mathbb{D}(0, 2R_1)$ (with $h$ harmonic, hence bounded on $K'$), let $\nu' := \mathbf{1}_{K'}\nu$. Since $\log|z - \zeta| \le \log(4R_1)$ on $K' \times \mathbb{D}(0, 2R_1)$, for every $z \in K'$ we have
$$\int_{K'} \log|z - \zeta|\,d\nu'(\zeta) \ge \Phi(z) - h(z) - \log(4R_1)\,\nu(\mathbb{D}(0, 2R_1) \setminus K') \ge -M - C_0 > -\infty.$$
Integrating over $z \in K'$ against $\nu'$ yields $\iint_{K' \times K'} \log|z - \zeta|\,d\nu'(z)\,d\nu'(\zeta) > -\infty$, so $K'$ has finite logarithmic energy and therefore positive logarithmic capacity, contradicting that $K' \subset P$ is polar.

**Part 2.** By Cartan's theorem / Bedford–Taylor quasicontinuity (Bedford–Taylor 1982, Theorem 3.5), for each $k \ge 1$ there exists an open set $V_k \subset \mathbb{C}$ with Bedford–Taylor capacity $\mathrm{cap}_{\mathrm{BT}}(V_k, \mathbb{D}(z_0, 2r)) < 2^{-k}$ such that $\Phi|_{\overline{\mathbb{D}(z_0, r)} \setminus V_k}$ is continuous. Set $O_m := \bigcup_{k \ge m} V_k$. Then $(O_m)$ is a decreasing sequence of open sets, $\Phi|_{K_m}$ is continuous on $K_m = \overline{\mathbb{D}(z_0, r)} \setminus O_m$, and by countable subadditivity $\mathrm{cap}_{\mathrm{BT}}(\bigcap_{m=1}^\infty O_m, \mathbb{D}(z_0, 2r)) = 0$. Hence $P := \bigcap_{m=1}^\infty O_m$ is polar, so by Part 1 we obtain $\lim_{m \to \infty} \nu(O_m) = \nu(P) = 0$. $\square$

---

### Lemma 3 (Green Annulus Bound, $C^3$ Convex Smoothing, and Exact Stokes Identity)

1. For any disk $\mathbb{D}(z_0, r) \subset \mathbb{C}$, any $0 < \delta < r/4$, any $z \in \overline{\mathbb{D}(z_0, r/2)}$, and any $\zeta \in \mathbb{D}(z_0, r) \setminus \mathbb{D}(z_0, r - \delta)$, the Green function $g_{\mathbb{D}(z_0, r)}(z, \zeta) := \log\left|\frac{r^2 - \overline{(\zeta - z_0)}(z - z_0)}{r(z - \zeta)}\right|$ satisfies
   $$0 \le g_{\mathbb{D}(z_0, r)}(z, \zeta) \le \frac{16\delta}{r}. \tag{15}$$
2. Let $\rho_1(u) := \frac{15}{16}(1 - u^2)^2 \mathbf{1}_{[-1, 1]}(u)$ and define, for $\tau > 0$,
   $$\theta_\tau(s) := \int_{-1}^{1} \max(0, s - \tau u)\,\rho_1(u)\,du.$$
   Then $\theta_\tau \in C^3(\mathbb{R})$ is convex and nondecreasing, satisfies $0 \le \theta_\tau' \le 1$, $\theta_\tau'' \ge 0$, $\theta_\tau(s) = 0$ for $s \le -\tau$, $\theta_\tau(s) = s$ for $s \ge \tau$, $\int_{-\infty}^\infty \theta_\tau''(s)(1 - \theta_\tau'(s))\,ds = \frac{1}{2}$, and $\theta_\tau(s) \downarrow \max(0, s)$ monotonically as $\tau \downarrow 0$.
3. For any $f \in C^\infty(\overline{\mathbb{D}(z_0, r)})$ and any $s_0 < \min_{\partial \mathbb{D}(z_0, r)} f - \tau$,
   $$\int_{\mathbb{D}(z_0, r)} \theta_\tau''(s_0 - f)\,df \wedge d^c f = \int_{\mathbb{D}(z_0, r)} \theta_\tau'(s_0 - f)\,dd^c f. \tag{16}$$

#### Proof of Lemma 3

**Part 1.** Translating $z_0 = 0$ and rescaling by $r$, set $\tilde{z} = z/r$ ($|\tilde{z}| \le 1/2$), $\tilde{\zeta} = \zeta/r$ ($1 - \tilde{\delta} \le |\tilde{\zeta}| < 1$, where $\tilde{\delta} = \delta/r < 1/4$). By the exact identity $|1 - \overline{\tilde{\zeta}}\tilde{z}|^2 - |\tilde{z} - \tilde{\zeta}|^2 = (1 - |\tilde{z}|^2)(1 - |\tilde{\zeta}|^2)$ and $|\tilde{z} - \tilde{\zeta}| \ge |\tilde{\zeta}| - |\tilde{z}| \ge \frac{3}{4} - \frac{1}{2} = \frac{1}{4}$,
$$g_{\mathbb{D}(z_0, r)}(z, \zeta) = \frac{1}{2}\log\left(1 + \frac{(1 - |\tilde{z}|^2)(1 - |\tilde{\zeta}|^2)}{|\tilde{z} - \tilde{\zeta}|^2}\right) \le \frac{1}{2}\cdot\frac{1 \cdot 2\tilde{\delta}}{1/16} = \frac{16\delta}{r}.$$

**Part 2.** Direct differentiation yields $\theta_\tau'(s) = \int_{-1}^{\min(1, \max(-1, s/\tau))} \rho_1(u)\,du \in [0, 1]$ and $\theta_\tau''(s) = \tau^{-1}\rho_1(s/\tau) \ge 0$, which is $C^1$ on $\mathbb{R}$ since $\rho_1(\pm 1) = \rho_1'(\pm 1) = 0$; hence $\theta_\tau \in C^3(\mathbb{R})$. Also $\int_{-\infty}^\infty \theta_\tau''(s)(1 - \theta_\tau'(s))\,ds = \left[-\frac{1}{2}(1 - \theta_\tau'(s))^2\right]_{-\infty}^{\infty} = \frac{1}{2}$. For monotonicity in $\tau > 0$: for any $s \in \mathbb{R}$, $\frac{\partial}{\partial \tau}\theta_\tau(s) = \int_{-1}^{\min(1, \max(-1, s/\tau))} (-u)\rho_1(u)\,du$. Since $\rho_1$ is even and nonnegative, for every $a \in [-1, 1]$, $\int_{-1}^{a} (-u)\rho_1(u)\,du = \int_{|a|}^{1} u\rho_1(u)\,du \ge 0$, so $\tau \mapsto \theta_\tau(s)$ is nondecreasing and $\theta_\tau(s) \downarrow \max(0, s)$ as $\tau \downarrow 0$.

**Part 3.** With $d^c = \frac{i}{2\pi}(\bar{\partial} - \partial)$, we have $dS \wedge d^c S = \frac{i}{\pi}\partial S \wedge \bar{\partial} S$, so
$$dd^c\big(\theta_\tau(s_0 - f)\big) = -\theta_\tau'(s_0 - f)\,dd^c f + \theta_\tau''(s_0 - f)\,df \wedge d^c f.$$
Since $s_0 - f(z) < -\tau$ in a neighborhood of $\partial \mathbb{D}(z_0, r)$, $\theta_\tau(s_0 - f)$ vanishes identically near $\partial \mathbb{D}(z_0, r)$. Integrating over $\mathbb{D}(z_0, r)$ and applying Stokes' theorem yields $\int_{\mathbb{D}(z_0, r)} dd^c(\theta_\tau(s_0 - f)) = 0$, giving $(16)$. $\square$

---

### Proof of Theorem 2

The equivalence $(2) \iff (3)$ is immediate from $\omega + dd^c \varphi = \pi^*(\omega' + dd^c u)$ on $\mathbb{P}^2 \setminus \{p\}$ (where $\pi([t:z:w]) = [z:w]$) and $\{\varphi = -\infty\} = \{p\} \cup \pi^{-1}(\{u = -\infty\})$, since a single point $\{p\}$ carries zero mass for the $(2,2)$-measure $(\omega + dd^c \varphi) \wedge \omega$. The implication $(1) \implies (3)$ is Theorem 1 (and $(1) \implies (2)$ is also `[CGZ08]` Proposition 5.2).

It remains to prove **$(2) \implies (1)$**: assume $u \in \mathcal{E}(\mathbb{P}^1, \omega')$ (without loss of generality $u \le 0$), and let $\psi_j \in \mathrm{PSH}(\mathbb{P}^2, \omega) \cap L^\infty(\mathbb{P}^2)$ be **any** decreasing sequence converging pointwise to $\varphi$ on $\mathbb{P}^2$. Let $C_0 := \max(0, \sup_{\mathbb{P}^2} \psi_1)$ so $\psi_j \le C_0$ for all $j$, and for each $j$ let $m_j > 0$ satisfy $\psi_j \ge -m_j$ on $\mathbb{P}^2$.

Let $\mu$ be any weak cluster point of the sequence of probability measures $(\omega + dd^c \psi_j)^2$ on $\mathbb{P}^2$. Passing to a subsequence, we assume $(\omega + dd^c \psi_j)^2 \xrightarrow{w^*} \mu$. We will show $\mu(\mathbb{P}^2 \setminus \{p\}) = 0$, whence $\mu = \delta_p$ independently of $(\psi_j)$.

Every point of $\mathbb{P}^2 \setminus \{p\}$ lies in one of the two affine charts $U_w = \{w = 1\}$ or $U_z = \{z = 1\}$. By symmetry between $z$ and $w$, it suffices to fix an arbitrary point $z_0 \in \mathbb{C}$, radius $r > 0$, and radius $R \ge 1$, and prove that in the chart $U_w = \{[t:z:1] : (z, t) \in \mathbb{C}^2\}$,
$$\mu\big(\mathbb{D}(z_0, r/2) \times \mathbb{D}_R\big) = 0. \tag{17}$$

**Step 1 (Setup in $U_w$ and global degree-1 growth).** Define on $\mathbb{C}^2$:
$$\tilde{\psi}_j(z, t) := \psi_j([t:z:1]) + \frac{1}{2}\log(1 + |t|^2 + |z|^2) \in \mathrm{PSH}(\mathbb{C}^2),$$
$$\Phi(z) := \varphi([t:z:1]) + \frac{1}{2}\log(1 + |t|^2 + |z|^2) = \frac{1}{2}\log(1 + |z|^2) + u([z:1]) \in \mathrm{SH}(\mathbb{C}).$$
Notice that $\Phi$ is independent of $t$, $(dd^c \tilde{\psi}_j)^2 = (\omega + dd^c \psi_j)^2|_{U_w}$, $\tilde{\psi}_j \downarrow \Phi$ pointwise on $\mathbb{C}^2$, and $\tilde{\psi}_j \ge -m_j$ everywhere on $\mathbb{C}^2$. Moreover, setting $M_z := \max_{z \in \overline{\mathbb{D}(z_0, r)}} |z|$, for all $z \in \overline{\mathbb{D}(z_0, r)}$ and all $|t| \ge \max(2, M_z)$,
$$1 + |t|^2 + |z|^2 \le (2 + M_z^2)|t|^2 \implies \tilde{\psi}_j(z, t) \le \log|t| + C_1, \tag{18}$$
where $C_1 := C_0 + \frac{1}{2}\log(2 + M_z^2)$ is independent of $j$ and $t$.

**Step 2 (Parameter selection and Hadamard three-circles estimates).** Fix any $\varepsilon \in (0, 1/16)$ and any integer $m \ge 1$. Let $(O_m, K_m, L_m)$ be given by Lemma 2(2) on $\overline{\mathbb{D}(z_0, r)}$, so $\Phi|_{K_m}$ is continuous with $\Phi \ge -L_m$ on $K_m = \overline{\mathbb{D}(z_0, r)} \setminus O_m$, and $\nu(O_m) \to 0$ as $m \to \infty$.

Let $u_k \in C^\infty(\mathbb{P}^1) \cap \mathrm{PSH}(\mathbb{P}^1, \omega')$ decrease to $u$ on $\mathbb{P}^1$, and set $\Phi_k(z) := \frac{1}{2}\log(1 + |z|^2) + u_k([z:1]) \in C^\infty(\mathbb{C})$, so $\Phi_k \downarrow \Phi$. Since $\Phi \in L^1(\partial \mathbb{D}(z_0, r))$, the Dominated Convergence Theorem yields $\int_0^{2\pi} (\Phi_k - \Phi)(z_0 + r e^{i\theta})\,\frac{d\theta}{2\pi} \to 0$ as $k \to \infty$. Because the Poisson kernel on $\mathbb{D}(z_0, r)$ is bounded by $3$ on $\overline{\mathbb{D}(z_0, r/2)}$, we can fix $k$ large enough that
$$\sup_{z \in \overline{\mathbb{D}(z_0, r/2)}} P_{\mathbb{D}(z_0, r)}(\Phi_k - \Phi)(z) \le \frac{\varepsilon}{4}. \tag{19}$$
Next, by Lemma 3(1), choose $\delta \in (0, r/4)$ small enough that
$$\frac{16\delta}{r}\,\nu\big(\mathbb{D}(z_0, r)\big) \le \frac{\varepsilon}{4}. \tag{20}$$
Set $R_0 := e R$ (so $\log(R_0/R) = 1$). Consider the two compact sets
$$E_{\partial} := \partial \mathbb{D}(z_0, r) \times \overline{\mathbb{D}_{R_0}}, \qquad E_m := K_m \times \overline{\mathbb{D}_{R_0}}.$$
On $E_\partial$, $\tilde{\psi}_j - \Phi_k$ is USC and decreases to $\Phi - \Phi_k \le 0$. On $E_m$, $\tilde{\psi}_j - \Phi$ is USC (because $\Phi|_{K_m}$ is continuous!) and decreases to $0$. By Dini's lemma for USC functions on compact sets, there exists $j_0 = j_0(z_0, r, R, \varepsilon, m, k)$ such that for all $j \ge j_0$:
$$\tilde{\psi}_j(z, t) \le \Phi_k(z) + \varepsilon \quad \forall (z, t) \in E_\partial, \qquad \text{and} \qquad \tilde{\psi}_j(z, t) \le \Phi(z) + \varepsilon \quad \forall (z, t) \in E_m. \tag{21}$$

Now fix any $j \ge j_0$. Set $L_m' := \max\big(L_m, \max_{\partial \mathbb{D}(z_0, r)} (-\Phi_k)\big) + 1$. Choose $R_j > \max(R_0, M_z, e^2)$ arbitrarily large; specifically, require:
$$\lambda_j^* := \frac{\log R_j + C_1 + L_m'}{\log R_j - \log R_0} \le \frac{5}{4}, \qquad \log R_j > m_j + 2\log R + C_1 + 3, \qquad \Lambda_j := \log R_j - C_1 - 1 - 2\log R_0 > L_m' + 10. \tag{22}$$
(Note that for fixed $j \ge j_0$, $R_j$ may be sent to $+\infty$ independently of $j, m, k, \delta, \varepsilon$.)

For each fixed $z \in \partial \mathbb{D}(z_0, r)$ (respectively, each fixed $z \in K_m$), the subharmonic function $t \mapsto \tilde{\psi}_j(z, t)$ on the annulus $\{R_0 \le |t| \le R_j\}$ satisfies $\tilde{\psi}_j(z, t) \le \Phi_k(z) + \varepsilon$ (resp., $\Phi(z) + \varepsilon$) on $|t| = R_0$ by $(21)$, and $\tilde{\psi}_j(z, t) \le \log R_j + C_1$ on $|t| = R_j$ by $(18)$. By the maximum principle applied to the harmonic majorant in $\log|t|$ on $\{R_0 < |t| < R_j\}$ (Hadamard's three-circles theorem), and the definition of $\lambda_j^*$:
$$\tilde{\psi}_j(z, t) \le \Phi_k(z) + \varepsilon + \lambda_j^* \max\!\left(0, \log\frac{|t|}{R_0}\right) \qquad \forall z \in \partial \mathbb{D}(z_0, r),\; |t| \le R_j, \tag{23}$$
$$\tilde{\psi}_j(z, t) \le \Phi(z) + \varepsilon + \lambda_j^* \max\!\left(0, \log\frac{|t|}{R_0}\right) \qquad \forall z \in K_m,\; |t| \le R_j. \tag{24}$$

**Step 3 (Construction of the local-global degree-2 barrier $B_j$).** On the polydisk $Q_j := \mathbb{D}(z_0, r) \times \mathbb{D}_{R_j}$, define
$$f_m(z) := P_{\mathbb{D}(z_0, r)}(\Phi_k)(z) - \int_{\mathbb{D}(z_0, r - \delta)} g_{\mathbb{D}(z_0, r)}(z, \zeta)\,dd^c \Phi(\zeta) + \frac{4\varepsilon}{r^2}\!\left(|z - z_0|^2 - \frac{r^2}{2}\right),$$
$$a_j(t) := 4\varepsilon \max\!\left(0, \log\frac{|t|}{R}\right) + \lambda_j^* \max\!\left(0, \log\frac{|t|}{R_0}\right),$$
$$G_j(t) := (C_1 + 1 - \log R_j) + 2\max(\log|t|, \log R),$$
$$F_j(z, t) := f_m(z) + a_j(t), \qquad B_j(z, t) := \max\big(F_j(z, t),\, G_j(t)\big).$$
Let us verify all structural properties of $B_j$:
1. **Boundedness and plurisubharmonicity:** By the Riesz decomposition $\Phi(z) = P_{\mathbb{D}(z_0, r)}(\Phi)(z) - \int_{\mathbb{D}(z_0, r)} g_{\mathbb{D}(z_0, r)}(z, \zeta)\,dd^c \Phi(\zeta)$, we have
   $$f_m(z) - \Phi(z) = P_{\mathbb{D}(z_0, r)}(\Phi_k - \Phi)(z) + \int_{\mathbb{D}(z_0, r) \setminus \mathbb{D}(z_0, r - \delta)} g_{\mathbb{D}(z_0, r)}(z, \zeta)\,dd^c \Phi(\zeta) + \frac{4\varepsilon}{r^2}\!\left(|z - z_0|^2 - \frac{r^2}{2}\right). \tag{25}$$
   Also $dd^c f_m = \mathbf{1}_{\mathbb{D}(z_0, r-\delta)} dd^c \Phi + \frac{4\varepsilon}{r^2} dd^c |z - z_0|^2 \ge 0$ on $\mathbb{D}(z_0, r)$, and since $\mathbf{1}_{\mathbb{D}(z_0, r-\delta)} dd^c \Phi$ has compact support in $\mathbb{D}(z_0, r)$, $f_m$ is smooth near $\partial \mathbb{D}(z_0, r)$ with boundary value $f_m(z) = \Phi_k(z) + 2\varepsilon$ on $\partial \mathbb{D}(z_0, r)$. Both $a_j$ and $G_j$ are continuous, bounded, radial subharmonic functions on $\overline{\mathbb{D}_{R_j}}$. Setting $N_j := \log R_j - C_1 - 1 - 2\log R = \Lambda_j + 2$, we have $G_j(t) \ge -N_j$ on $\mathbb{D}_{R_j}$, so $B_j \in \mathrm{PSH}(Q_j) \cap L^\infty(Q_j)$ and $B_j$ is unchanged if $f_m$ is replaced by the bounded subharmonic function $f_m^{(N_j)} := \max(f_m, -N_j - 10)$.
2. **Strict boundary dominance on $\partial Q_j$:**
   - On $\partial \mathbb{D}(z_0, r) \times \overline{\mathbb{D}_{R_j}}$: $f_m(z) = \Phi_k(z) + 2\varepsilon$ and $a_j(t) \ge \lambda_j^* \max(0, \log(|t|/R_0))$, so by $(23)$,
     $$B_j(z, t) \ge F_j(z, t) \ge \Phi_k(z) + 2\varepsilon + \lambda_j^* \max\!\left(0, \log\frac{|t|}{R_0}\right) \ge \tilde{\psi}_j(z, t) + \varepsilon.$$
   - On $\overline{\mathbb{D}(z_0, r)} \times \partial \mathbb{D}_{R_j}$: by $(18)$,
     $$B_j(z, t) \ge G_j(t) = \log R_j + C_1 + 1 \ge \tilde{\psi}_j(z, t) + 1.$$
   Near the lateral boundary $\partial \mathbb{D}(z_0, r) \times \overline{\mathbb{D}_{R_j}}$, $B_j \ge F_j$, where $F_j = f_m + a_j$ is continuous on a neighborhood of $\partial \mathbb{D}(z_0, r) \times \overline{\mathbb{D}_{R_j}}$; near the top boundary $\overline{\mathbb{D}(z_0, r)} \times \partial \mathbb{D}_{R_j}$, $B_j \ge G_j$, where $G_j$ is continuous on $\overline{\mathbb{D}(z_0, r)} \times \overline{\mathbb{D}_{R_j}}$. Since $\tilde{\psi}_j$ is upper semicontinuous, $F_j - \tilde{\psi}_j$ is lower semicontinuous and $\ge \varepsilon$ on the lateral boundary, while $G_j - \tilde{\psi}_j$ is lower semicontinuous and $\ge 1$ on the top boundary; hence $B_j > \tilde{\psi}_j$ on a neighborhood of $\partial Q_j$, so $W := \{(z, t) \in Q_j : B_j(z, t) < \tilde{\psi}_j(z, t)\}$ is **relatively compact** in $Q_j$ ($W \Subset Q_j$).
3. **Strict interior reversal on $\mathbb{D}(z_0, r/2) \times \mathbb{D}_R$:** For $(z, t) \in \mathbb{D}(z_0, r/2) \times \mathbb{D}_R$, $a_j(t) = 0$; by $(19)$, $(20)$, and $(25)$,
   $$F_j(z, t) = f_m(z) \le \Phi(z) + \frac{\varepsilon}{4} + \frac{\varepsilon}{4} - \varepsilon = \Phi(z) - \frac{\varepsilon}{2} < \tilde{\psi}_j(z, t),$$
   and by $(22)$, $G_j(t) = C_1 + 1 - \log R_j + 2\log R < -m_j - 2 < \tilde{\psi}_j(z, t)$. Hence $\mathbb{D}(z_0, r/2) \times \mathbb{D}_R \subset W$.
4. **Exclusion of $K_m \times \{R_0 \le |t| < R_j\}$ from $W$:** For every $z \in K_m$ and $R_0 \le |t| < R_j$, the first two terms of $(25)$ are nonnegative, $\frac{4\varepsilon}{r^2}(|z - z_0|^2 - r^2/2) \ge -2\varepsilon$, and $a_j(t) \ge 4\varepsilon + \lambda_j^* \log(|t|/R_0)$ (since $\log(R_0/R) = 1$). Thus by $(24)$,
   $$B_j(z, t) \ge F_j(z, t) \ge \Phi(z) - 2\varepsilon + 4\varepsilon + \lambda_j^* \log\frac{|t|}{R_0} = \Phi(z) + 2\varepsilon + \lambda_j^* \log\frac{|t|}{R_0} \ge \tilde{\psi}_j(z, t) + \varepsilon.$$
   Therefore $W$ is contained in the **open** subset of $Q_j$:
   $$U_m := \big(\mathbb{D}(z_0, r) \times \mathbb{D}_{R_0}\big) \;\cup\; \big(O_m \times \mathbb{D}_{R_j}\big). \tag{26}$$

**Step 4 (Bedford–Taylor comparison and exact 3-term Monge–Ampère estimate).** Since $B_j, \tilde{\psi}_j \in \mathrm{PSH}(Q_j) \cap L^\infty(Q_j)$ and $W = \{B_j < \tilde{\psi}_j\} \Subset Q_j$, Bedford–Taylor's comparison principle (Bedford–Taylor 1982, Theorem 4.1) gives
$$\int_{\mathbb{D}(z_0, r/2) \times \mathbb{D}_R} (dd^c \tilde{\psi}_j)^2 \le \int_W (dd^c \tilde{\psi}_j)^2 \le \int_W (dd^c B_j)^2 \le \int_{U_m} (dd^c B_j)^2. \tag{27}$$

To bound $\int_{U_m} (dd^c B_j)^2$, fix any compact $K \Subset U_m$. Then $L_K := \pi_z(K \cap \{|t| \ge R_0\}) \Subset O_m$ is compact, and there exists $\rho_K < R_0$ such that $K \setminus (O_m \times \mathbb{D}_{R_j}) \subset \mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}$. On the collar $\mathbb{D}(z_0, r) \setminus \overline{\mathbb{D}(z_0, r - \delta)}$, $f_m^{(N_j)} = f_m$ is smooth with strictly positive Laplacian $dd^c f_m = \frac{4\varepsilon}{r^2}\,dd^c |z - z_0|^2 > 0$, so $f_m^{(N_j)}$ admits a $C^2$ subharmonic extension across $\partial \mathbb{D}(z_0, r)$ to a slightly larger disk $\mathbb{D}(z_0, r + \rho_0)$. For $\sigma \in (0, \min(1/4, \rho_0/2))$ and $\tau \in (0, 1/4)$ sufficiently small, smooth this extension by radial mollification $f_\sigma := f_m^{(N_j)} * \chi_\sigma \downarrow f_m^{(N_j)}$ on $\overline{\mathbb{D}(z_0, r)}$; smooth $a_j, G_j$ using Lemma 3(2) as
$$a_\sigma(t) := 4\varepsilon\,\theta_\sigma\!\left(\log\frac{|t|}{R}\right) + \lambda_j^*\,\theta_\sigma\!\left(\log\frac{|t|}{R_0}\right), \qquad G_\sigma(t) := (C_1 + 1 - \log R_j) + 2\log R + 2\,\theta_\sigma\!\left(\log\frac{|t|}{R}\right);$$
and define
$$B_{\sigma, \tau}(z, t) := f_\sigma(z) + a_\sigma(t) + \theta_\tau\!\big(S_\sigma(z, t)\big), \qquad S_\sigma(z, t) := s_\sigma(t) - f_\sigma(z),\quad s_\sigma(t) := G_\sigma(t) - a_\sigma(t).$$
By Lemma 3(2), $B_{\sigma, \tau} \in C^3(\overline{Q_j}) \cap \mathrm{PSH}(Q_j)$ decreases monotonically to $B_j$ as $\sigma, \tau \downarrow 0$, so $(dd^c B_{\sigma, \tau})^2 \xrightarrow{w^*} (dd^c B_j)^2$ weakly on $Q_j$.

Writing $s_\sigma(t) = \hat{s}_\sigma(\log|t|)$ and $x = \log|t|$, we check the slope of $\hat{s}_\sigma$:
$$\hat{s}_\sigma'(x) = (2 - 4\varepsilon)\theta_\sigma'(x - \log R) - \lambda_j^* \theta_\sigma'(x - \log R_0).$$
Since $\log R_0 - \log R = 1$, $\sigma < 1/4$, $\varepsilon < 1/16$, and $\lambda_j^* \le 5/4$:
- for $x \le \log R_0 - \sigma$, $\theta_\sigma'(x - \log R_0) = 0$, so $\hat{s}_\sigma'(x) \in [0, 2 - 4\varepsilon] \subset [0, 2]$;
- for $x \ge \log R_0 - \sigma$, $\theta_\sigma'(x - \log R) = 1$, so $\hat{s}_\sigma'(x) \in [2 - 4\varepsilon - \lambda_j^*, 2 - 4\varepsilon] \subset [1/2, 2]$.

Hence $0 \le \hat{s}_\sigma'(x) \le 2$ everywhere on $\mathbb{R}$. Expanding $(dd^c B_{\sigma, \tau})^2$ directly (using $(dd^c_z f_\sigma)^2 = (dd^c_t a_\sigma)^2 = (dd^c_t G_\sigma)^2 = dd^c_t a_\sigma \wedge dd^c_t G_\sigma = (dS_\sigma \wedge d^c S_\sigma)^2 = 0$) gives the exact nonnegative three-term decomposition:
$$(dd^c B_{\sigma, \tau})^2 = \underbrace{2(1 - \theta_\tau'(S_\sigma))\,dd^c_z f_\sigma \wedge \big[(1 - \theta_\tau'(S_\sigma))\,dd^c_t a_\sigma + \theta_\tau'(S_\sigma)\,dd^c_t G_\sigma\big]}_{\mathrm{I}} + \underbrace{2\theta_\tau''(S_\sigma)\big[(1 - \theta_\tau'(S_\sigma))\,dd^c_t a_\sigma + \theta_\tau'(S_\sigma)\,dd^c_t G_\sigma\big] \wedge d_z f_\sigma \wedge d^c_z f_\sigma}_{\mathrm{II}} + \underbrace{2\theta_\tau''(S_\sigma)(1 - \theta_\tau'(S_\sigma))\,dd^c_z f_\sigma \wedge d_t s_\sigma \wedge d^c_t s_\sigma}_{\mathrm{III}}. \tag{28}$$
Choose an open set $O_m' \Subset O_m$ and $\rho_K \in (R, R_0)$ such that $K \subset (\mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}) \cup (O_m' \times \mathbb{D}_{R_j})$. For all $\sigma > 0$ small enough that $\mathrm{dist}(O_m', \partial O_m) > 2\sigma$ and $\rho_K < R_0 e^{-\sigma}$, and all $\tau \in (0, 1/4)$, we bound each term:
- **On $\mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}$** (where $|t| < R_0 e^{-\sigma}$, so the $\lambda_j^*$-term of $dd^c_t a_\sigma$ vanishes identically):
  - In **Term I**, $\int_{\mathbb{D}_{\rho_K}} dd^c_t a_\sigma = 4\varepsilon$, and on $\mathrm{supp}(dd^c_t G_\sigma) \subset \{R e^{-\sigma} \le |t| \le R e^{\sigma}\}$ we have $s_\sigma(t) \le -\Lambda_j + 1$, so $\theta_\tau'(S_\sigma)$ is supported on $\{f_\sigma \le -\Lambda_j + 2\}$. Hence
    $$\int_{\mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}} \mathrm{I} \le 8\varepsilon \int_{\mathbb{D}(z_0, r)} dd^c f_\sigma + 4 \int_{\{f_\sigma \le -\Lambda_j + 2\}} dd^c f_\sigma.$$
  - In **Term II**, for every $t \in \mathbb{D}_{\rho_K}$, $s_\sigma(t) \le -\Lambda_j + 1 < \min_{\partial \mathbb{D}(z_0, r)} f_\sigma - \tau$ (by $(22)$). Applying Lemma 3(3) (the exact Stokes identity $(16)$) at each fixed $t \in \mathbb{D}_{\rho_K}$ gives
    $$\int_{\mathbb{D}(z_0, r)} \theta_\tau''(s_\sigma(t) - f_\sigma)\,d_z f_\sigma \wedge d^c_z f_\sigma = \int_{\mathbb{D}(z_0, r)} \theta_\tau'(s_\sigma(t) - f_\sigma)\,dd^c_z f_\sigma \le \int_{\{f_\sigma \le -\Lambda_j + 2\}} dd^c f_\sigma.$$
    Integrating against $dd^c_t a_\sigma + dd^c_t G_\sigma$ (total mass $4\varepsilon + 2 \le 3$) yields $\int_{\mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}} \mathrm{II} \le 6 \int_{\{f_\sigma \le -\Lambda_j + 2\}} dd^c f_\sigma$.
  - In **Term III**, since $s_\sigma(t) \le -\Lambda_j + 1$ for all $t \in \mathbb{D}_{\rho_K}$, $\theta_\tau''(S_\sigma)$ vanishes unless $f_\sigma(z) \le -\Lambda_j + 2$. For each fixed $z$, integrating in polar coordinates $t = e^x e^{i\phi}$ (where $\int_0^{2\pi} d_t s_\sigma \wedge d^c_t s_\sigma = (\hat{s}_\sigma'(x))^2\,dx$) and using $0 \le \hat{s}_\sigma'(x) \le 2$ gives
    $$\int_{\mathbb{D}_{\rho_K}} 2\theta_\tau''(\hat{s}_\sigma(x) - f_\sigma)(1 - \theta_\tau'(\hat{s}_\sigma(x) - f_\sigma))(\hat{s}_\sigma'(x))^2\,dx \le 4 \int_{-\infty}^\infty \theta_\tau''(u)(1 - \theta_\tau'(u))\,du = 2.$$
    Hence $\int_{\mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}} \mathrm{III} \le 2 \int_{\{f_\sigma \le -\Lambda_j + 2\}} dd^c f_\sigma$.
- **On $O_m' \times \mathbb{D}_{R_j}$**:
  - In **Term I**, $\int_{\mathbb{D}_{R_j}} (dd^c_t a_\sigma + dd^c_t G_\sigma) = 4\varepsilon + \lambda_j^* + 2 \le 4$, so $\int_{O_m' \times \mathbb{D}_{R_j}} \mathrm{I} \le 8 \int_{O_m'} dd^c f_\sigma$.
  - In **Term II**, $\mathrm{supp}(dd^c_t a_\sigma + dd^c_t G_\sigma) \subset \{|t| \le R_0 e^\sigma\}$, where $s_\sigma(t) \le -\Lambda_j + 2 < \min_{\partial \mathbb{D}(z_0, r)} f_\sigma - \tau$; applying Lemma 3(3) over $\mathbb{D}(z_0, r)$ gives $\int_{O_m' \times \mathbb{D}_{R_j}} \mathrm{II} \le 8 \int_{\{f_\sigma \le -\Lambda_j + 3\}} dd^c f_\sigma$.
  - In **Term III**, the same $t$-integral bound $\le 2$ gives $\int_{O_m' \times \mathbb{D}_{R_j}} \mathrm{III} \le 2 \int_{O_m'} dd^c f_\sigma$.

Because $f_m^{(N_j)} = \max(f_m, -N_j - 10)$ coincides with $f_m$ on a neighborhood of $\partial \mathbb{D}(z_0, r)$ and on the fine open set $\{f_m > -N_j - 10\} \supset \{f_m > -\Lambda_j + 4\}$, Stokes' theorem and fine locality yield
$$\int_{\mathbb{D}(z_0, r)} dd^c f_m^{(N_j)} = \int_{\mathbb{D}(z_0, r)} dd^c f_m \le \nu(\mathbb{D}(z_0, r)) + 8\varepsilon, \qquad \int_{\{f_m^{(N_j)} \le -\Lambda_j + 4\}} dd^c f_m^{(N_j)} = \int_{\{f_m \le -\Lambda_j + 4\}} dd^c f_m.$$
To pass the sublevel masses $\int_{\{f_\sigma \le -\Lambda_j + c\}} dd^c f_\sigma$ ($c \in \{2, 3\}$) to the limit $\sigma \downarrow 0$, define $A(s) := \max(s, -\Lambda_j + 4)$ and $B(s) := \max(s, -\Lambda_j + 3)$. Then $A(f_\sigma)$ and $B(f_\sigma)$ are bounded subharmonic functions decreasing to $A(f_m^{(N_j)})$ and $B(f_m^{(N_j)})$ as $\sigma \downarrow 0$, and $0 \le A(f_\sigma) - B(f_\sigma) \le 1$ equals $1$ on $\{f_\sigma \le -\Lambda_j + 3\}$ and vanishes on a fixed collar neighborhood of $\partial \mathbb{D}(z_0, r)$ (where $f_\sigma \ge f_m > -\Lambda_j + 5$ by $(22)$). Picking a cutoff $\chi_0 \in C^\infty_c(\mathbb{D}(z_0, r))$ equal to $1$ on the support of $A(f_\sigma) - B(f_\sigma)$ and applying Bedford–Taylor convergence (`[BT82]`, Corollary 2.3) gives
$$\limsup_{\sigma \downarrow 0} \int_{\{f_\sigma \le -\Lambda_j + 3\}} dd^c f_\sigma \le \lim_{\sigma \downarrow 0} \int_{\mathbb{D}(z_0, r)} \chi_0\big(A(f_\sigma) - B(f_\sigma)\big)\,dd^c f_\sigma = \int_{\mathbb{D}(z_0, r)} \chi_0\big(A(f_m^{(N_j)}) - B(f_m^{(N_j)})\big)\,dd^c f_m^{(N_j)} \le \int_{\{f_m \le -\Lambda_j + 4\}} dd^c f_m.$$
Furthermore, since $\mathrm{dist}(O_m', \partial O_m) > 2\sigma$,
$$\int_{O_m'} dd^c f_\sigma \le \int_{O_m} dd^c f_m^{(N_j)} \le \int_{O_m} dd^c f_m + \int_{\{f_m^{(N_j)} \le -N_j - 10\}} dd^c f_m^{(N_j)} \le \nu(O_m) + 8\varepsilon + \int_{\{f_m \le -\Lambda_j + 4\}} dd^c f_m,$$
and since $f_\sigma$ is smooth on the collar near $\partial \mathbb{D}(z_0, r)$, $\lim_{\sigma \downarrow 0} \int_{\mathbb{D}(z_0, r)} dd^c f_\sigma = \int_{\mathbb{D}(z_0, r)} dd^c f_m^{(N_j)} \le \nu(\mathbb{D}(z_0, r)) + 8\varepsilon$. Letting $V := (\mathbb{D}(z_0, r) \times \mathbb{D}_{\rho_K}) \cup (O_m' \times \mathbb{D}_{R_j})$ (an open set containing $K$), the Portmanteau theorem on the open set $V$ gives $\int_K (dd^c B_j)^2 \le \int_V (dd^c B_j)^2 \le \liminf_{\sigma, \tau \downarrow 0} \int_V (dd^c B_{\sigma, \tau})^2$. Taking the supremum over all compact $K \Subset U_m$, we obtain
$$\int_{\mathbb{D}(z_0, r/2) \times \mathbb{D}_R} (dd^c \tilde{\psi}_j)^2 \le \int_{U_m} (dd^c B_j)^2 \le 8\varepsilon\big(\nu(\mathbb{D}(z_0, r)) + 8\varepsilon\big) + 10\big(\nu(O_m) + 8\varepsilon\big) + 30 \int_{\{f_m \le -\Lambda_j + 4\}} dd^c f_m. \tag{29}$$

**Step 5 (Passing to the limits).** First hold $j \ge j_0$ fixed and send $R_j \to +\infty$, so $\Lambda_j \to +\infty$: since $dd^c f_m = \mathbf{1}_{\mathbb{D}(z_0, r-\delta)} dd^c \Phi + \frac{4\varepsilon}{r^2} dd^c |z - z_0|^2$ puts zero mass on $\{f_m = -\infty\} \subset \{u = -\infty\}$ (Lemma 2(1)), the final term in $(29)$ vanishes as $R_j \to +\infty$:
$$\int_{\mathbb{D}(z_0, r/2) \times \mathbb{D}_R} (dd^c \tilde{\psi}_j)^2 \le 8\varepsilon\big(\nu(\mathbb{D}(z_0, r)) + 8\varepsilon\big) + 10\big(\nu(O_m) + 8\varepsilon\big) \qquad \forall j \ge j_0.$$
Now let $j \to \infty$ (using Portmanteau on the open set $\mathbb{D}(z_0, r/2) \times \mathbb{D}_R$):
$$\mu\big(\mathbb{D}(z_0, r/2) \times \mathbb{D}_R\big) \le \liminf_{j \to \infty} \int_{\mathbb{D}(z_0, r/2) \times \mathbb{D}_R} (dd^c \tilde{\psi}_j)^2 \le 8\varepsilon\big(\nu(\mathbb{D}(z_0, r)) + 8\varepsilon\big) + 10\big(\nu(O_m) + 8\varepsilon\big).$$
Finally, let $\varepsilon \to 0^+$ and then $m \to \infty$ (using $\nu(O_m) \to 0$ from Lemma 2(2)) to obtain $\mu(\mathbb{D}(z_0, r/2) \times \mathbb{D}_R) = 0$. This proves $(17)$, hence $\mu = \delta_p$, and therefore $\varphi \in \mathrm{DMA}(\mathbb{P}^2, \omega)$ with $(\omega + dd^c \varphi)^2 = \delta_p$.

**Specialization to $\varphi_\alpha$ ($0 < \alpha < 1$):** For $g([z:w]) = \log\frac{|z|}{\sqrt{|z|^2 + |w|^2}} \le 0$ and $u_\alpha = -(1 - g)^\alpha$, we have $\omega' + dd^c u_\alpha = \big(1 - \alpha(1-g)^{\alpha-1}\big)\omega' + \alpha(1-\alpha)(1-g)^{\alpha-2} dg \wedge d^c g \ge (1 - \alpha)\omega' > 0$ on $\mathbb{P}^1 \setminus \{[0:1]\}$, and the atomic mass at $[0:1]$ is $\lim_{t \to +\infty} \alpha (1 + t)^{\alpha - 1} = 0$. Thus $u_\alpha \in \mathcal{E}(\mathbb{P}^1, \omega')$ for all $\alpha \in (0, 1)$, so Theorem 2 yields $\varphi_\alpha \in \mathrm{DMA}(\mathbb{P}^2, \omega)$ with $(\omega + dd^c \varphi_\alpha)^2 = \delta_p$ for **every** $\alpha \in (0, 1)$ (even though for $\alpha \in [1/2, 1)$, $\int_{\mathbb{P}^1} |\nabla u_\alpha|^2 = +\infty$ and $\varphi_\alpha \notin \mathcal{E}(\mathbb{P}^2, \omega) \cup \mathrm{DMA}_{\mathrm{loc}}(\mathbb{P}^2, \omega)$). At the endpoint $\alpha = 1$, $u_1 = g - 1$ satisfies $\omega' + dd^c u_1 = \delta_{[0:1]}$, so $u_1 \notin \mathcal{E}(\mathbb{P}^1, \omega')$ and hence $\varphi_1 \notin \mathrm{DMA}(\mathbb{P}^2, \omega)$ by `[CGZ08]`, Proposition 5.2 (and Theorem 2), completing the full closed range $\alpha \in [1/2, 1]$.)

**Convexity and max-stability on $\mathcal{C}_p$:** If $\varphi^{(1)} = v_p + u_1 \circ \pi$ and $\varphi^{(2)} = v_p + u_2 \circ \pi$ lie in $\mathrm{DMA}(\mathbb{P}^2, \omega) \cap \mathcal{C}_p$, then $u_1, u_2 \in \mathcal{E}(\mathbb{P}^1, \omega')$. For any $t \in [0, 1]$, $(1-t)\varphi^{(1)} + t\varphi^{(2)} = v_p + ((1-t)u_1 + t u_2) \circ \pi$, and for any $\psi = v_p + w \circ \pi \in \mathcal{C}_p$, $\max(\varphi^{(1)}, \psi) = v_p + \max(u_1, w) \circ \pi$. Since $\mathcal{E}(\mathbb{P}^1, \omega')$ is convex and stable under $\max(\cdot, w)$, Theorem 2 implies both $(1-t)\varphi^{(1)} + t\varphi^{(2)}$ and $\max(\varphi^{(1)}, \psi)$ belong to $\mathrm{DMA}(\mathbb{P}^2, \omega) \cap \mathcal{C}_p$. $\square$

---

## 6. Proof of Theorem 3 (Complete Toric Characterization on $\mathbb{P}^2$)

Let $\varphi \in \mathrm{PSH}(\mathbb{P}^2, \omega)$ be $(S^1)^2$-invariant, with $\varphi \le 0$. In the chart $z_0 = 1$, $x = \log|z_1|$, $y = \log|z_2|$, the function $U(x, y) := \varphi([1:e^x:e^y]) + \frac{1}{2}\log(1 + e^{2x} + e^{2y})$ is convex on $\mathbb{R}^2$ and satisfies $U(x, y) \le \max(0, x, y) + \frac{1}{2}\log 3$. Its Legendre transform $U^*(\xi, \eta) := \sup_{(x,y) \in \mathbb{R}^2}(\xi x + \eta y - U(x, y))$ is convex, lower semicontinuous, and bounded below on $\Delta = \{\xi \ge 0,\, \eta \ge 0,\, \xi + \eta \le 1\}$ (and $= +\infty$ outside $\Delta$). Let $D := \{(\xi, \eta) \in \Delta : U^*(\xi, \eta) < +\infty\}$.

**Step 1 (Characterization of $\mathcal{E}(\omega, \omega)$).** Since $U$ is finite on $\mathbb{R}^2$, $\{\varphi = -\infty\} \subset L_0 \cup L_1 \cup L_2$ where $L_k = \{z_k = 0\}$. By Kiselman's formula for generic Lelong numbers of toric functions, the generic Lelong numbers along the three coordinate lines are
$$\nu(\varphi, L_1) = \inf_{(\xi, \eta) \in D} \xi, \qquad \nu(\varphi, L_2) = \inf_{(\xi, \eta) \in D} \eta, \qquad \nu(\varphi, L_0) = \inf_{(\xi, \eta) \in D} (1 - \xi - \eta).$$
Since $\omega_\varphi$ is $(S^1)^2$-invariant, $\omega_\varphi \wedge \omega(L_k) = \nu(\varphi, L_k)$ for $k = 0, 1, 2$ (as any point intersection $L_i \cap L_j$ carries zero $\omega_\varphi \wedge \omega$-mass). Hence $\varphi \in \mathcal{E}(\omega, \omega)$ if and only if $\nu(\varphi, L_0) = \nu(\varphi, L_1) = \nu(\varphi, L_2) = 0$, i.e., if and only if the compact convex set $\overline{D} \subset \Delta$ meets all three edges of $\Delta$.

**Step 2 (Necessity).** Assume $\varphi \notin \mathcal{E}(\omega, \omega)$, so $\nu(\varphi, L_k) > 0$ for some $k \in \{0, 1, 2\}$. Choose an index $i \neq k$ and set the smooth toric functions $\chi([z_0:z_1:z_2]) := |z_i|^2 / \|z\|^2$ and $v := -\varepsilon \chi$ with $0 < \varepsilon < 1/2$ (so $v \le 0$ and $v \in C^\infty(\mathbb{P}^2) \cap \mathrm{PSH}(\mathbb{P}^2, \omega)$). Since $\{\varphi = -\infty\} \subset L_0 \cup L_1 \cup L_2$, Siu's decomposition gives $\mathbf{1}_{\{\varphi = -\infty\}} \omega_\varphi = \sum_{m=0}^2 \nu(\varphi, L_m)\,[L_m]$. Applying Theorem 1 to the two decreasing **toric** bounded sequences $\varphi_j = \max(\varphi, -j)$ and $\psi_j = \max(\varphi, v - j)$ yields, via integration by parts on each $L_m \cong \mathbb{P}^1$,
$$\lim_{j \to \infty} \int_{\mathbb{P}^2} \chi\big(\omega_{\varphi_j}^2 - \omega_{\psi_j}^2\big) = \varepsilon \sum_{m=0}^2 \nu(\varphi, L_m) \int_{L_m} \chi\,dd^c \chi = -\varepsilon \sum_{m=0}^2 \nu(\varphi, L_m) \int_{L_m} d\chi \wedge d^c \chi < 0,$$
since every summand is $\le 0$ (so no cancellation can occur) and for $m = k \neq i$, $\chi|_{L_k}$ is non-constant on $L_k \cong \mathbb{P}^1$ so $\int_{L_k} d\chi \wedge d^c \chi > 0$. Thus $\omega_{\varphi_j}^2$ and $\omega_{\psi_j}^2$ have distinct weak limits.

**Step 3 (Sufficiency via Legendre duality).** Assume $\overline{D}$ meets all three edges of $\Delta$. Because $D$ is convex and $\overline{D}$ touches all three edges of the triangle $\Delta$, any open connected component of $\Delta \setminus \overline{D}$ can contain at most one of the three vertices $V_0 = (0, 0)$, $V_1 = (1, 0)$, $V_2 = (0, 1)$ (corresponding to $p_0 = [1:0:0]$, $p_1 = [0:1:0]$, $p_2 = [0:0:1]$). Denote by $C_k$ the component of $\Delta \setminus \overline{D}$ adjacent to $V_k$ ($k = 0, 1, 2$, possibly empty).

Let $\psi_j \in \mathrm{PSH}(\mathbb{P}^2, \omega) \cap L^\infty(\mathbb{P}^2)$ be any decreasing sequence of bounded toric $\omega$-psh functions with $\psi_j \downarrow \varphi$. Their Legendre transforms $v_j := \Psi_j^*$ are finite convex functions on $\Delta$ increasing pointwise to $U^*$ on $\Delta^\circ$ (by duality of monotone convergence: $\Psi_j \downarrow U \implies \Psi_j^* \uparrow U^*$ pointwise on $\Delta^\circ$). Under the toric Monge–Ampère representation, for every continuous $f \in C^0(\mathbb{P}^2)$ with torus-average $\bar{f}([1:e^x:e^y])$,
$$\int_{\mathbb{P}^2} f\,(\omega + dd^c \psi_j)^2 = 2 \int_{\Delta^\circ} \bar{f}\big([1 : e^{\partial_\xi v_j(\xi, \eta)} : e^{\partial_\eta v_j(\xi, \eta)}]\big)\,d\xi\,d\eta. \tag{30}$$
We determine the pointwise a.e. limit of the integrand on $\Delta^\circ$:
1. **On $D^\circ$:** Since $v_j \uparrow U^* < +\infty$ are convex on $D^\circ$, $\nabla v_j \to \nabla U^*$ at every point of differentiability of $U^*$ (hence a.e. on $D^\circ$). Thus the integral over $D^\circ$ converges to $\int_{\mathbb{P}^2} f\,d\mu(\varphi)$.
2. **On $\partial D \cap \Delta^\circ$:** The boundary of a convex set in $\mathbb{R}^2$ has Lebesgue measure zero.
3. **On each corner component $C_k$ (say $C_1$ adjacent to $V_1 = (1, 0)$, by symmetry):** Fix any point $q = (\xi_0, \eta_0) \in C_1 \cap \Delta^\circ$ at which all $v_j$ are differentiable (which holds for Lebesgue-a.e. $q \in C_1 \cap \Delta^\circ$), and write $(x_j, y_j) := \nabla v_j(q)$. Because $q \notin \overline{D}$, $v_j(q) \uparrow +\infty$, while $v_j(w) \le U^*(w) < +\infty$ for every $w \in D$. By convexity of $v_j$,
   $$x_j (\xi_0 - \xi_w) + y_j (\eta_0 - \eta_w) = \nabla v_j(q) \cdot (q - w) \ge v_j(q) - U^*(w) \;\xrightarrow{j \to \infty}\; +\infty \qquad \forall w = (\xi_w, \eta_w) \in D. \tag{31}$$
   In particular, $\|(x_j, y_j)\| \to +\infty$. Let $(a, b) \in S^1$ be any cluster point of the unit vectors $(x_j, y_j) / \|(x_j, y_j)\|$, and set $L(\xi, \eta) := a\xi + b\eta$. Dividing $(31)$ by $\|(x_j, y_j)\|$ and taking closure yields
   $$L(w) \le L(q) \qquad \forall w \in \overline{D}. \tag{32}$$
   Note that $L(V_0) = 0$, $L(V_1) = a$, $L(V_2) = b$, and since $q = (1 - \xi_0 - \eta_0)V_0 + \xi_0 V_1 + \eta_0 V_2 \in \Delta^\circ$, we have $\xi_0 > 0$, $\eta_0 > 0$, and $1 - \xi_0 - \eta_0 > 0$:
   - If $a \le 0$ and $b \le 0$, then $L(q) = a\xi_0 + b\eta_0 < 0 = L(V_0)$ (since $(a, b) \neq (0, 0)$). By $(32)$, the convex set $\{L > L(q)\} \cap \Delta$ is disjoint from $\overline{D}$ and contains both $V_0$ and points arbitrarily close to $q$ along the segment $q V_0$; hence $q$ and $V_0$ lie in the same connected component of $\Delta \setminus \overline{D}$, contradicting $q \in C_1$ and $C_0 \cap C_1 = \emptyset$.
   - If $b \ge 0$ and $a \le b$, then $L(q) = a\xi_0 + b\eta_0 \le b(\xi_0 + \eta_0) < b = L(V_2)$ (if $b = 0$ then $a < 0$, so $L(q) = a\xi_0 < 0 = L(V_2)$). Again $\{L > L(q)\} \cap \Delta$ is disjoint from $\overline{D}$ and connects $q$ to $V_2$, contradicting $q \in C_1$ and $C_1 \cap C_2 = \emptyset$.

   Therefore every cluster point $(a, b) \in S^1$ satisfies $a > 0$ and $a - b > 0$. By compactness of $S^1$, there exists $\delta_q > 0$ such that for all sufficiently large $j$,
   $$x_j \ge \delta_q \|(x_j, y_j)\| \to +\infty \qquad \text{and} \qquad x_j - y_j \ge \delta_q \|(x_j, y_j)\| \to +\infty.$$
   Hence $[1 : e^{x_j} : e^{y_j}] = [e^{-x_j} : 1 : e^{y_j - x_j}] \longrightarrow [0 : 1 : 0] = p_1$ for a.e. $q \in C_1$. By symmetry, a.e. $q \in C_k$ maps to $p_k$ for each $k = 0, 1, 2$.

By the Dominated Convergence Theorem applied to $(30)$,
$$\lim_{j \to \infty} \int_{\mathbb{P}^2} f\,(\omega + dd^c \psi_j)^2 = \int_{\mathbb{P}^2} f\,d\mu(\varphi) + \sum_{k=0}^{2} 2\,\mathrm{Area}(C_k)\,f(p_k),$$
independent of the toric approximating sequence $(\psi_j)$. $\square$

---

## 7. Computational Verification Summary

The standalone verifier [`verify.py`](verify.py) (100% Python standard library, zero `assert` statements) passes `python -O -W error verify.py` with exit code `0` and verifies:
1. Closed-form $C^3$ convex smoothing $\theta_\tau(s)$: exact derivative checks, monotonicity in $\tau$, and $\int \theta_\tau'' = 1$, $\int \theta_\tau''(1 - \theta_\tau') = 1/2$ to $< 10^{-10}$.
2. **Theorem 1 Exact Limiting Difference Formula:** Direct 2D Monge–Ampère quadrature on $\mathbb{P}^2$ for $\varphi = c\log(|z_1|/\|z\|)$ ($c \in \{0.3, 0.5, 0.7\}$) with smooth non-constant $v, \chi \in C^\infty(\mathbb{P}^2)$, matching the analytical limit $-c\varepsilon_v / 3$ to $< 10^{-3}$ (and $< 3 \times 10^{-6}$ on refined grids).
3. **CGZ's $\varphi_\alpha$ family ($\alpha \in \{0.25, 0.5, 0.75, 0.9\}$):** Strict positivity of $\omega' + dd^c u_\alpha$, full mass ($u_\alpha \in \mathcal{E}(\mathbb{P}^1, \omega')$), and exact $W^{1,2}$ Dirichlet energy phase transition at $\alpha = 1/2$ (convergent for $\alpha = 0.25$, logarithmic divergence $\frac{1}{4}\log 10$ per decade at $\alpha = 0.5$, power-law divergence $10^{2\alpha - 1}$ per decade for $\alpha = 0.75, 0.9$).
4. **Theorem 2 Degree-2 Barrier & Identities:** Exact algebraic Green's function identity and annulus upper bound $g_{\mathbb{D}_r}(z, \zeta) \le 16\delta/r$; exact Stokes identity $(16)$ verified to $< 10^{-11}$; slope bounds $0 \le \hat{s}_\sigma'(x) \le 2$; boundary dominance and interior reversal; exact 3-term Monge–Ampère expansion $(28)$ verified to $< 10^{-13}$; and full 2D barrier Monge–Ampère integral verified strictly below the analytical bound.
5. **Theorem 3 Toric Legendre Duality:** Asymptotics of $h^*(0, \eta) \sim (1-\alpha)\alpha^{\alpha/(1-\alpha)}\eta^{-\alpha/(1-\alpha)}$ verified to $< 10^{-4}$; convexity lower bounds forcing $[1:e^{x_j}:e^{y_j}] \to [1:0:0]$ for $\alpha = 0.75$; and exact mass-splitting dichotomy ($c$ at $q$ vs $1 - c$ at $p$) for non-$\mathcal{E}(\omega, \omega)$ toric potentials.

---

## 8. References

- `[AWNW22]` M. Andersson, D. Witt Nyström, and E. Wulcan, *Non-pluripolar energy and the complex Monge–Ampère operator*, J. Reine Angew. Math. **792** (2022), 205–238 (`arXiv:2106.10883`).
- `[BT82]` E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Math. **149** (1982), 1–40.
- `[BT87]` E. Bedford and B. A. Taylor, *Fine topology, Šilov boundary, and $(dd^c)^n$*, J. Funct. Anal. **72** (1987), 225–251.
- `[Blo04]` Z. Błocki, *On the definition of the Monge–Ampère operator in $\mathbb{C}^2$*, Math. Ann. **328** (2004), 415–423.
- `[Blo06]` Z. Błocki, *The domain of definition of the complex Monge–Ampère operator*, Amer. J. Math. **128** (2006), 519–530.
- `[BK07]` Z. Błocki and S. Kołodziej, *On regularization of plurisubharmonic functions on manifolds*, Proc. Amer. Math. Soc. **135** (2007), 2089–2093.
- `[CGZ08]` D. Coman, V. Guedj, and A. Zeriahi, *Domains of definition of Monge–Ampère operators on compact Kähler manifolds*, Math. Z. **259** (2008), 393–418 (`arXiv:0705.4529`).
- `[DGZ16]` S. Dinew, V. Guedj, and A. Zeriahi, *Open problems in pluripotential theory*, Complex Var. Elliptic Equ. **61** (2016), no. 7, 902–930 (`arXiv:1511.00705`, catalog ID `ARXM-30009`).
- `[GZ07]` V. Guedj and A. Zeriahi, *The weighted Monge–Ampère energy of quasiplurisubharmonic functions*, J. Funct. Anal. **250** (2007), 442–482.
- `[Liu25]` S. Liu, *On the domain of definition of the complex Monge–Ampère operator*, `arXiv:2412.03445v3` (2025).
