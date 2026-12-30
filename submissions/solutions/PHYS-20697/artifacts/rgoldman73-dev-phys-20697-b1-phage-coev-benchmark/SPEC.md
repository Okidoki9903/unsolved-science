# PHYS-20697-B1: E. coli / T-even Phage Coevolutionary Chemostat & Serial-Transfer Benchmark

**Problem ID:** `PHYS-20697` (*Grand Challenges in Phage Biology*)  
**Benchmark ID:** `PHYS-20697-B1`  
**Tier / Adapter:** `tier2_simulation` (`docker_benchmark`)  
**Scope:** Classical experimental evolution, microbial ecology, and applied mathematics — *Escherichia coli* and T-even bacteriophages (`T2`, `T4`, `T6`) in resource-explicit chemostat and serial-transfer microcosms.

---

## 1. Anti-Loophole Audit of `PHYS-20697`

### 1.1 Identified Loopholes in the Catalog Entry
The catalog statement for `PHYS-20697` is boilerplate:
> *"Peer-reviewed open frontier (2021, 9 citations) in Environmental Science › Ecology & Ecosystem Science. Ready for anti-loophole formalization, benchmarking, or verifiable breakthroughs."*

with `spec_audit: community_audit_needed` and an unimplemented verifier (`verifiers/pending/phys-20697`). Under this wording, any of the following would reward-hack a "solution":
1. **Phenomenological / Unstructured Curve-Fitting**: Fitting a 2-variable Lotka-Volterra ODE or spline/ARIMA to bulk host and phage counts without explicit resource limitation, latent-period delay, or strain turnover.
2. **In-Sample / Data-Leakage Fitting**: Optimizing parameters on the full time series (or tuning regime classifiers on test seeds) and reporting in-sample fit as "forecasting."
3. **Conservation-Violating Surrogates**: Producing negative densities ($B < 0, P < 0, R < 0$) or violating nutrient mass/yield balance ($R + \sum_i B_i / Y_i > R_{\text{in}}$).
4. **Zero-Cost Resistance**: Modeling phage-resistant bacterial mutants without a receptor-mutation growth fitness cost ($c_i > 0$), which trivially yields phage extinction without coevolutionary coexistence.
5. **Single-Regime / Single-Seed Cherry-Picking**: Reporting results on a single lucky seed or only one ecological regime (e.g., chemostat ARD only) rather than across both chemostat and serial-transfer systems and both Arms-Race Dynamics (ARD) and Fluctuating Selection Dynamics (FSD).

### 1.2 Explicit Non-Passes
A submission to `PHYS-20697-B1` **automatically fails** if it exhibits any of:
- Any negative concentration or density ($R < 0$, $B_i < 0$, $I_{i,j}^{(m)} < 0$, or $P_j < 0$).
- Resource/biomass conservation violation exceeding numerical tolerance ($\epsilon_{\text{tol}} = 10^{-6}\ \mu\text{g/mL}$).
- Use of held-out late-passage observations ($t > 96\ \text{h}$) or ground-truth regime/parameter labels during model fitting or hyperparameter selection.
- Non-deterministic outputs across repeated runs with identical fixed seeds.
- Failure to outperform the public unstructured Lotka-Volterra baseline on held-out late-passage forecasting.

---

## 2. Mechanistic Ground-Truth Model

### 2.1 State Variables
For bacterial strains $i \in \{0, \dots, N_B - 1\}$, phage strains $j \in \{0, \dots, N_P - 1\}$, and Erlang-distributed latent-period compartments $m \in \{1, \dots, M\}$ ($M = 4$):
- $R(t) \ge 0$: limiting nutrient (glucose) concentration ($\mu\text{g/mL}$).
- $B_i(t) \ge 0$: uninfected susceptible/resistant *E. coli* density of strain $i$ ($\text{cells/mL}$).
- $I_{i,j}^{(m)}(t) \ge 0$: density of host $i$ infected by phage $j$ in latent stage $m$ ($\text{cells/mL}$).
- $P_j(t) \ge 0$: free T-even phage density of strain $j$ ($\text{PFU/mL}$).

Total host and phage observables:
$$B_{\text{tot}}(t) = \sum_{i=0}^{N_B-1} B_i(t) + \sum_{i,j,m} I_{i,j}^{(m)}(t), \qquad P_{\text{tot}}(t) = \sum_{j=0}^{N_P-1} P_j(t).$$

### 2.2 Governing Equations (Chemostat & Intra-Passage Serial Transfer)
Within continuous time (chemostat with dilution rate $D > 0$, or intra-passage serial transfer with $D = 0$):

$$\frac{dR}{dt} = D(R_{\text{in}} - R) - \sum_{i=0}^{N_B-1} \frac{\mu_i(R)}{Y_0} B_i$$

$$\frac{dB_i}{dt} = (\mu_i(R) - D) B_i - B_i \sum_{j=0}^{N_P-1} \phi_{ij} P_j$$

$$\frac{dI_{i,j}^{(1)}}{dt} = \phi_{ij} B_i P_j - (k_{L,j} + D) I_{i,j}^{(1)}$$

$$\frac{dI_{i,j}^{(m)}}{dt} = k_{L,j} I_{i,j}^{(m-1)} - (k_{L,j} + D) I_{i,j}^{(m)}, \quad m = 2, \dots, M$$

$$\frac{dP_j}{dt} = \sum_{i=0}^{N_B-1} \beta_j k_{L,j} I_{i,j}^{(M)} - P_j \sum_{i=0}^{N_B-1} \phi_{ij} B_i - (D + \delta_P) P_j$$

where:
- **Monod growth with receptor-mutation fitness cost $c_i \in [0, 1)$**:
  $$\mu_i(R) = \mu_{\max, 0} (1 - c_i) \frac{R}{K_R + R}$$
- **Latent-period transition rate** (mean latent period $\tau_j$, Erlang shape $M=4$):
  $$k_{L,j} = \frac{M}{\tau_j}$$
- **Effective adsorption rate**: $\phi_{ij} = \phi_j \cdot \alpha_{ij}$ ($\text{mL} \cdot \text{cell}^{-1} \cdot \text{h}^{-1}$), neglecting superinfection of already-infected cells.

### 2.3 Serial-Transfer Boundary Conditions
For serial-transfer mode with passage duration $T_{\text{pass}} = 24\ \text{h}$ and dilution factor $d_{\text{xfer}} = 0.01$ ($1:100$ transfer into fresh medium of concentration $R_0 = R_{\text{in}}$) in effective culture volume $V = 10\ \text{mL}$:
At each passage boundary $t_p = (p + 1) T_{\text{pass}}$ ($p = 0, \dots, 9$):
- $R(t_p^+) = (1 - d_{\text{xfer}}) R_0 + d_{\text{xfer}} R(t_p^-)$
- For each compartment $X \in \{B_i, I_{i,j}^{(m)}, P_j\}$:
  $$X(t_p^+) = \frac{\text{Poisson}(d_{\text{xfer}} \cdot V \cdot X(t_p^-))}{V}$$
  (using the fixed RNG stream, naturally capturing demographic bottleneck extinction when $d_{\text{xfer}} V X < 1$).

### 2.4 Coevolutionary Regimes: ARD vs. FSD
Let $N_B = N_P = L = 5$ genotypes ($g \in \{0, 1, 2, 3, 4\}$), initialized with wild-type host $B_0(0) = 10^6\ \text{cells/mL}$ and ancestral phage $P_0(0) = 10^5\ \text{PFU/mL}$ (all mutant strains $g \ge 1$ initially $0$):

1. **Arms-Race Dynamics (ARD — Nested / Gene-for-Gene)**:
   - Infection matrix: $\alpha_{ij} = 1$ if $j \ge i$, else $0$.
   - Escalating bacterial receptor-loss fitness cost: $c_i = 1 - (1 - c_{\text{step}})^i$ with $c_{\text{step}} = 0.08$.
   - Phage host-range trade-off on burst size: $\beta_j = \beta_0 (1 - \kappa_P j)$ with $\kappa_P = 0.10$.
   - Allowed mutations: $i \to i+1$ (host resistance gain) and $j \to j+1$ (phage host-range expansion).

2. **Fluctuating Selection Dynamics (FSD — Matching-Alleles / Specialist)**:
   - Infection matrix: $\alpha_{ij} = 1$ if $j = i$, else $\epsilon_{\text{leak}} = 0.02$.
   - Strain-specific receptor fitness costs: $c_i \in \{0.00, 0.04, 0.06, 0.05, 0.07\}$ (moderate, non-monotonic).
   - Specialist burst sizes: $\beta_j = \beta_0 (1 - 0.03 \cdot j)$.
   - Allowed mutations: bidirectional / cyclic among all $L$ receptor alleles ($i \to i' \ne i$, $j \to j' \ne j$).

### 2.5 Stochastic Strain Turnover
At discrete checkpoints $\Delta t_{\text{mut}} = 1.0\ \text{h}$ in culture volume $V = 10\ \text{mL}$:
- **Bacterial mutation** from strain $i$ to eligible neighbor $i'$:
  $$\lambda_{B, i \to i'} = \nu_B \cdot \mu_i(R) B_i(t) \cdot V \cdot \Delta t_{\text{mut}}, \qquad n_{\text{mut}} \sim \text{Poisson}(\lambda_{B, i \to i'})$$
  Add $n_{\text{mut}} / V$ to $B_{i'}(t)$.
- **Phage mutation** from strain $j$ to eligible neighbor $j'$:
  $$\lambda_{P, j \to j'} = \nu_P \cdot \left(\sum_i \beta_j k_{L,j} I_{i,j}^{(M)}(t)\right) \cdot V \cdot \Delta t_{\text{mut}}, \qquad n_{\text{mut}} \sim \text{Poisson}(\lambda_{P, j \to j'})$$
  Add $n_{\text{mut}} / V$ to $P_{j'}(t)$.

### 2.6 Reference *E. coli* / T-even Phage Parameters
| Parameter | Symbol | Value | Units | Biological Basis |
| :--- | :--- | :--- | :--- | :--- |
| Max growth rate (WT) | $\mu_{\max, 0}$ | $0.80$ | $\text{h}^{-1}$ | *E. coli* in minimal glucose at $37^\circ\text{C}$ |
| Monod half-saturation | $K_R$ | $4.0$ | $\mu\text{g/mL}$ | Glucose uptake affinity |
| Biomass yield | $Y_0$ | $5.0 \times 10^5$ | $\text{cells}/\mu\text{g}$ | $R_{\text{in}}=100 \implies K_{\text{carry}} \approx 5\times 10^7\ \text{cells/mL}$ |
| Inflow / fresh nutrient | $R_{\text{in}}, R_0$ | $100.0$ | $\mu\text{g/mL}$ | Standard minimal-medium chemostat |
| Chemostat dilution | $D$ | $0.20$ | $\text{h}^{-1}$ | Residence time $5\ \text{h}$ |
| Serial transfer | $T_{\text{pass}}, d_{\text{xfer}}$ | $24.0\ \text{h},\ 0.01$ | $\text{h},\ -$ | $1:100$ daily passage |
| Adsorption rate (WT) | $\phi_0$ | $2.0 \times 10^{-8}$ | $\text{mL} \cdot \text{cell}^{-1} \cdot \text{h}^{-1}$ | T2/T4/T6 adsorption kinetics |
| Latent period | $\tau_0$ | $0.45$ | $\text{h}$ | $27\ \text{min}$ eclipse+rise, $M=4$ Erlang stages |
| Burst size (WT) | $\beta_0$ | $100.0$ | $\text{PFU/cell}$ | T-even phage burst |
| Free-phage decay | $\delta_P$ | $0.02$ | $\text{h}^{-1}$ | Natural virion inactivation |
| Mutation rates | $\nu_B, \nu_P$ | $2.0 \times 10^{-7},\ 2.0 \times 10^{-7}$ | $\text{per event}$ | Phenotypic receptor / tail-fiber turnover |
| Culture volume | $V$ | $10.0$ | $\text{mL}$ | Microcosm volume |

### 2.7 Mass & Resource Conservation Invariant
Define total nutrient-equivalent mass:
$$C_{\text{tot}}(t) = R(t) + \frac{1}{Y_0}\left(\sum_{i} B_i(t) + \sum_{i,j,m} I_{i,j}^{(m)}(t)\right).$$
Because lysis releases phage/debris rather than recycling glucose, $\frac{dC_{\text{tot}}}{dt} \le D(R_{\text{in}} - C_{\text{tot}})$ in chemostat ($D > 0$) and $\frac{dC_{\text{tot}}}{dt} \le 0$ within each serial-transfer passage ($D = 0$). Therefore, $C_{\text{tot}}(0) \le R_{\text{in}} \implies 0 \le C_{\text{tot}}(t) \le R_{\text{in}} + \epsilon_{\text{tol}}$ for all $t \ge 0$.

---

## 3. Benchmark Protocol, Holdout Rules, & Acceptance Metrics

### 3.1 Evaluation Suite
- **4 experimental configurations**: `(chemostat, ARD)`, `(chemostat, FSD)`, `(serial_transfer, ARD)`, `(serial_transfer, FSD)`.
- **4 fixed seeds per configuration** (`seeds = [101, 202, 303, 404]`): **16 total trajectories**, each simulated for $T_{\text{total}} = 240\ \text{h}$ ($10$ days), sampled every $\Delta t_{\text{obs}} = 2.0\ \text{h}$ ($121$ timepoints).

### 3.2 Strict Holdout & Anti-Leakage Rules
- **Observed Fitting Window**: $t \in [0, 96\ \text{h}]$ (Passages $0\text{--}3$, $49$ timepoints). Models receive only $(t, B_{\text{tot}}(t), P_{\text{tot}}(t), R(t))$ on $t \le 96\ \text{h}$ (plus known experimental mode `chemostat` vs. `serial_transfer` and dilution parameters $D$ or $T_{\text{pass}}, d_{\text{xfer}}$).
- **Held-Out Forecast Window**: $t \in (96\ \text{h}, 240\ \text{h}]$ (Passages $4\text{--}9$, $72$ timepoints).
- **Zero-Leakage Guarantee**: No model may read ground-truth trajectories for $t > 96\ \text{h}$, future mutation events, or ground-truth `ARD`/`FSD` labels during fitting or inference.

### 3.3 Quantitative Metrics & Pass Criteria
1. **Held-Out Joint Log-Density RMSE** (on $t \in (96, 240]\ \text{h}$):
   $$\text{RMSE}_{\log B} = \sqrt{\frac{1}{|T_{\text{test}}|} \sum_{t \in T_{\text{test}}} \left(\log_{10}(\hat{B}_{\text{tot}}(t) + 1) - \log_{10}(B_{\text{tot}}(t) + 1)\right)^2}$$
   $$\text{RMSE}_{\log P} = \sqrt{\frac{1}{|T_{\text{test}}|} \sum_{t \in T_{\text{test}}} \left(\log_{10}(\hat{P}_{\text{tot}}(t) + 1) - \log_{10}(P_{\text{tot}}(t) + 1)\right)^2}$$
   $$\text{RMSE}_{\log \text{joint}} = \frac{1}{2}\left(\text{RMSE}_{\log B} + \text{RMSE}_{\log P}\right)$$
2. **Persistence Classification Accuracy** at $t = 240\ \text{h}$ (host & phage survival above $10^2\ \text{mL}^{-1}$).
3. **ARD vs. FSD Regime Classification** (Accuracy and Macro-F1 across the 16 trajectories, using leave-one-seed-out or unsupervised/mechanistic model-selection criteria without label leakage).
4. **Public Baseline**: Naive 2-state unstructured Lotka-Volterra ODE fit to $(B_{\text{tot}}, P_{\text{tot}})$ on $t \in [0, 96\ \text{h}]$.

**Acceptance Thresholds (all must hold simultaneously):**
- Mean $\text{RMSE}_{\log \text{joint}} \le 0.75$ AND $\ge 25\%$ relative reduction vs. the naive Lotka-Volterra baseline.
- ARD vs. FSD regime classification Accuracy $\ge 0.85$ and Macro-F1 $\ge 0.85$.
- Persistence prediction Accuracy $\ge 0.90$ at $t = 240\ \text{h}$.
- 100% pass on non-negativity, mass/resource balance ($C_{\text{tot}} \le R_{\text{in}} + 10^{-6}$), and deterministic seed reproducibility.
