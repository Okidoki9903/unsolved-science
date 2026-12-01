# ORB-PHYS-76: Deletion–Contraction Recurrences for Local Flows and Tensions on Non-Orientable Surfaces

**Status:** `SOLVED_COMPLETE` (OpenProblemBench `ORB-PHYS-76` in `ARXC-30110`, [`arXiv:2610.11118v1`](https://arxiv.org/abs/2610.11118v1))

## 1. Executive Summary

We resolve **ORB-PHYS-76** completely for **all finite groups $`\Gamma`$** (both abelian and non-abelian) and **all cellularly embedded graphs on orientable and non-orientable surfaces** (including twisted/non-orientable loops, untwisted loops, bridges, multiple edges, disconnected components, and isolated vertices):

1. **Obstruction on Thompson's Euler-Genus Packaged Domain (`thompson_obstruction`):** Contracting an untwisted loop in two 2-edge bouquets (`torusBouquet` vs `kleinBouquet`) yields two packaged graphs `PA'` and `PB'` with **identical** Euler-genus packaged invariants (`edges = [1]`, single vertex block of weight `blockW = 1` with `blockNo = false` and `compGamma = 2`, single face block of weight `blockW = 0` with `blockNo = false` and `compGamma = 0`, and `M.vCount = 2`, `M.bCount = 1`), yet distinct local $`\mathbb{Z}_3`$-flow counts ($`q_{\mathbb{Z}_3}(PA') = 2 \neq 0 = q_{\mathbb{Z}_3}(PB')`$). Hence no universal deletion–contraction recurrence computing $`q_\Gamma`$ or $`p_\Gamma`$ can exist on the Euler-genus packaged domain alone.
2. **Orientability-Aware Packaging (`OriPackaged`) and Signed-Genus Packaged Surface Tutte Polynomial $`T_\pm`$:** Augmenting vertex and face blocks with corner-orientation gauges (`ePlus : Nat → Bool`) and non-orientable block flags (`blockNo : Nat → Bool`), we define `OriPackaged` and the ring-generic signed-genus packaged surface Tutte polynomial `T_pm`, proving:
   - **Universal deletion–contraction (`T_pm_dc`):** For every valid `P : OriPackaged` and every edge `e ∈ P.edges` (ordinary edge, bridge, untwisted loop, or twisted loop),
     $$T_\pm(P) = x_{\mathrm{global}}^{2 - \eta(e)}\, T_\pm(P \setminus e) + y_{\mathrm{global}}^{2 - \mu(e)}\, T_\pm(P / e).$$
   - **Edgeless base case (`T_pm_edgeless`)** and **exact topological duality (`T_pm_duality`)**.
3. **Universal Flow & Tension Recurrences and GLRV Agreement:** Specializing `T_pm` at `qVal G` and `pVal G` for any finite group `G : GroupSpec` (order $`|\Gamma|`$ and irreducible representation spectrum `(dim, fs)` with Frobenius–Schur indicator $`\nu_2(\chi) \in \{-1, 0, 1\}`$) proves:
   - **Flow recurrence (`q_Gamma_dc`) & edgeless base case (`q_Gamma_edgeless`):**
     $$q_\Gamma(P) = |\Gamma|^{2 - \mu(e)}\, q_\Gamma(P / e) - q_\Gamma(P \setminus e).$$
   - **Tension recurrence (`p_Gamma_dc`) & edgeless base case (`p_Gamma_edgeless`):**
     $$p_\Gamma(P) = |\Gamma|^{2 - \eta(e)}\, p_\Gamma(P \setminus e) - p_\Gamma(P / e).$$
   - **Exact Duality (`p_Gamma_eq_q_Gamma_dual`):** $`p_\Gamma(P) = q_\Gamma(P^*)`$.
   - **Agreement with Goodall–Litjens–Regts–Vena (`glrv_agreement_q`, `glrv_agreement_p`):** On every valid embedded map `M : Premap`, $`q_\Gamma(\mathrm{OriPackaged.ofPremap}\,M) = q_{\mathrm{GLRV}}(M, \Gamma)`$ and $`p_\Gamma(\mathrm{OriPackaged.ofPremap}\,M) = p_{\mathrm{GLRV}}(M, \Gamma)`$.

---

## 2. Structural Overview

### 2.1 Combinatorial Premaps (`Premap`) & Orientability-Aware Packaging (`OriPackaged`)

- A cellularly embedded graph is represented as `M : Premap` on cross indices $`4e, 4e+1, 4e+2, 4e+3`$ with vertex permutation `tau` (`tauInv`), edge/cross involutions `theta0`, `sigma0`, face permutation `phi := tau ∘ theta0 ∘ sigma0`, and isolated vertex count `emptyV`.
- `OriPackagedV` tracks `blockOf`, `blockIds`, `isoBlocks`, `blockW` (genus weight), `blockNo` (non-orientable contraction flag), and corner orientation gauge `ePlus` (marking one `tau`-orbit per orientable block, flipped under `sigma`).
- `OriPackaged` pairs primal `vPack` with dual `fPack` (`fPack.M = vPack.M.dual`). Deletion and contraction swap primal/dual operations (`P.delete e := ⟨P.vPack.delete e, P.fPack.contract e⟩`, `P.contract e := ⟨P.vPack.contract e, P.fPack.delete e⟩`), with `P.mu e ∈ {1, 2}` and `P.eta e := P.fPack.mu e ∈ {1, 2}`.
- `isCompOrientableB` decides component orientability (compatible global vertex-sign gauge `col : Nat → Bool` against all `edgeSignB e` and `blockNo b = false`), while `compGamma` tracks component Euler genus. Both satisfy exact invariance laws under contraction (`contract_compGamma_eq`, `contract_isCompOrientable_iff`, `contract_nullity`).

### 2.2 Specialization to Nowhere-Identity Flows $`q_\Gamma`$ & Tensions $`p_\Gamma`$

Using the Frobenius–Schur factor ($`1`$ when orientable; else $`0, 1, (-1)^\gamma`$ according to $`\nu_2(\chi) = 0, +1, -1`$), `charSum G ori gamma` evaluates $`\sum_\chi \nu_{\mathrm{eff}}(\chi)\, d_\chi^{2 - \gamma}`$. Specializing `T_pm P` at `qVal G` (rescaled by $`(-1)^{|E| + |V_{\mathrm{blocks}}|}`$) yields `q_Gamma P G`, while evaluating at `pVal G` (`dualSwap`, rescaled by $`(-1)^{|E| + |F_{\mathrm{blocks}}|}`$) yields `p_Gamma P G`, agreeing identically with GLRV state sums (`glrv_agreement_q`, `glrv_agreement_p`).

---

## 3. Formal & Adversarial Verification Summary

- **Pure Lean 4 (`v4.36.0` core):** `NonOrientableFlows.lean` (10,932 lines, zero external imports, zero `sorry`, zero `native_decide`, `leanchecker` inert-export recheck & axiom audit passed across **1,360 declarations** using `[propext, Classical.choice, Quot.sound]` only).
- **Pure-Stdlib Python Verification Suite (zero third-party deps):**
  - `explore_flows.py`: exact GLRV vs `q_Gamma`/`p_Gamma` across 15 embedded maps and 7 finite groups (abelian and non-abelian).
  - `test_full_polynomial.py`: `T_pm` state-sum vs deletion–contraction (forward and reverse edge orders) across 15 maps + nontrivial already-packaged child graphs.
  - `stress_test.py`: exhaustive 24/24/6 edge elimination orders across 8 finite groups including $`S_4`$ + 20 random block-flip and mixed deletion/contraction trajectories.

### Reproduction

```bash
python tools/lean_check.py submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-76-flows/NonOrientableFlows.lean
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-76-flows/explore_flows.py
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-76-flows/test_full_polynomial.py
python submissions/solutions/ARXC-30110/artifacts/sntnthb-orb-phys-76-flows/stress_test.py
```
