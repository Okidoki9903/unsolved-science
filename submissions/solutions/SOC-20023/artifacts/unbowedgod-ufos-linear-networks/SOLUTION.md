# UFOS attains HGI performance in heavy traffic on linear networks (SOC-20023)

Source: J. M. Harrison, C. Mandayam, D. Shah, Y. Yang, "Resource sharing networks: overview and an open problem", Stochastic Systems 4 (2014), no. 2, 524-555, DOI 10.1214/13-SSY130. Text used: the author copy at https://devavrat.mit.edu/files/2025/05/Resource-sharing-networks-overview-and-open-problem.pdf (read in full as extracted text; the Project Euclid page showed a bot challenge and was not used).

## The question, verbatim

Section 12, page 547:

> We conjecture that, for both the 2LLN and 3LLN, the UFOS allocation scheme described above will approach HGI performance asymptotically in the heavy traffic limit, by which we mean that the percentage difference between HGI performance and E(Tot) under UFOS will vanish as ρ → 1. That conjecture is reasonably well supported by the simulation results reported in Table 4, where the percentage differences fall between 2% and 4% for all three values of ρ considered.

The main open problem of the paper is different and broader. Section 14, page 550: "develop a corresponding sequence of dynamic allocation schemes such that the percentage difference between the E(Tot) values they achieve and HGI performance vanishes", for a general resource sharing network, followed by two stronger versions: "A more stringent version of the problem would require that the dynamic allocation logic not depend on arrival rates", and "the broader heavy traffic regime where ρi → 1 for some resources i but not necessarily for all of them, or where the load factors for different resources approach 1 at different rates".

**This submission proves the Section 12 conjecture. It does not solve the Section 14 problem, so it is filed as a reduction.** For the class of linear networks (any number of links, unit capacities, mean-one exponential sizes, arbitrary arrival rates) the theorem below covers all three Section 14 versions at once, as long as the local arrival rates stay bounded away from 1.

## Result in plain words

Linear network: links 1, ..., I, one job type that uses every link (arrival rate λ₀) and one local type per link (rates λᵢ). Load factors ρᵢ = λ₀ + λᵢ < 1. Let a < 1 bound all λᵢ.

1. (`ufos_gap`) For the stationary job counts under UFOS,

       HGI ≤ E(Tot) ≤ HGI + (I - 1) a / (1 - a),   and   HGI ≥ ρᵢ / (1 - ρᵢ) for every link i.

   The absolute gap stays bounded while HGI tends to infinity.
2. (`ufos_symmetric`) With every arrival rate equal to ρ/2, as in Figures 1 and 2, the stationary distribution exists, is unique, and 0 ≤ (E(Tot) - HGI)/HGI ≤ (I - 1)(1 - ρ)/(2 - ρ).
3. (`conjecture_2LLN_3LLN`) The relative difference vanishes as ρ → 1 for I = 2 and I = 3. This is the conjecture.
4. (`ufos_HGI_heavy_traffic`) The same for any family of arrival-rate vectors with all load factors below 1, local rates bounded by some a < 1, and the load factor of at least one link tending to 1. The other links may become critical at any speed or stay subcritical, and UFOS does not use the rates. `heavy_traffic_nonvacuous` gives an instance with ρ₁ → 1 and ρ₂ = 1/2.

Main Lean statements:

```lean
theorem conjecture_2LLN_3LLN (I : ℕ) (hI : I = 2 ∨ I = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ ρ : ℝ≥0, ρ₀ < ρ → ρ < 1 →
      (∃! π : State (Fin I) → ℝ≥0∞, IsStationary ufos (sym ρ) π) ∧
      ∀ π : State (Fin I) → ℝ≥0∞, IsStationary ufos (sym ρ) π → |relGap (sym ρ) π| ≤ ε

theorem ufos_gap {lam : Option ι → ℝ≥0} (hL : Lam lam ≠ 0) (hr : ∀ i, rho lam i < 1) {a : ℝ≥0}
    (ha : ∀ i, lam (some i) ≤ a) (ha1 : a < 1) {π : State ι → ℝ≥0∞}
    (hπ : IsStationary ufos lam π) :
    ETot π ≠ ⊤ ∧ HGI lam ≤ ETot π ∧
    (ETot π).toReal ≤ (HGI lam).toReal + (Fintype.card ι - 1) * (a / (1 - a)) ∧
    ∀ i, (rho lam i : ℝ) / (1 - rho lam i) ≤ (HGI lam).toReal
```

## Why it is true

With n₀ all-link jobs and nᵢ local jobs, every job present has an independent mean-one exponential remaining size, so the workload is wᵢ = S₀ + Sᵢ with S₀, Sᵢ sums of n₀, nᵢ such sizes. The linear program (8.1) gives f(w) = Σ wᵢ - (I - 1) minᵢ wᵢ = S₀ + Σ Sᵢ - (I - 1) minᵢ Sᵢ. Taking means, E(Tot) = E f(w) + (I - 1) E minᵢ Sᵢ. UFOS keeps every link with work busy, so w has the law of the minimum workload w*(∞) and E f(w) = HGI. Finally E minᵢ Sᵢ ≤ E minᵢ nᵢ, and minᵢ nᵢ goes up at rate at most a and, when positive, goes down at rate at least 1, so E minᵢ nᵢ ≤ a/(1 - a).

The work in Lean is the identity in law (no continuous-time Markov chain library exists there). From the balance equations and an exponential-clock identity (`star`) the workload law is shown invariant under the workload recursion seen at arrivals (`nu_inv`); a backward iteration and the strong law of large numbers then identify it with the law of the supremum of the netflow (`nu_eq`).

## Definitions against the paper

| Lean | Paper |
|---|---|
| `State ι = Option ι → ℕ` | job count vector n(t); `none` is the type using all links (type 3 of the 2LLN, type 4 of the 3LLN), `some i` is local traffic at link i |
| `A i j` | capacity consumption matrix A of Section 3 (entries 0/1), capacities C = 1, M = identity (mean sizes 1, as in Section 3) |
| `ufos` | Section 12: serve all local types if all are present; otherwise the all-link type if present; otherwise local types alone. For I = 2 and I = 3 this is the rule written there. `ufos_capacity`, `ufos_adm`: it satisfies (2.1) |
| `IsStationary x lam π` | π is a probability vector satisfying the global balance equations of the chain of Section 4 (up at rate λⱼ, down at rate μⱼxⱼ(n), μⱼ = 1). `exists_stationary` and `stationary_unique`: it exists and is unique |
| `ETot` | E(Tot), (4.2) |
| `rho` | load factor (2.2) |
| `markLaw`, `Pr` | independent Poisson arrival streams and exponential sizes, written as the superposed stream: exponential gaps with rate Λ = Σλⱼ, types independent with probabilities λⱼ/Λ, sizes exponential(1) |
| `netflow ω i t` | ζᵢ(t) = (capacity of link i needed by arrivals in [0, t]) - t, (7.3) |
| `wstar ω i` | supremum of ζᵢ over all t ≥ 0. By (7.6) and the paragraph after it, w*(∞) has the law of this vector (the limit of M(t)) |
| `fcost w` | f(w), the value of the linear program (8.1), defined as an infimum; `fcost_eq` proves the closed form |
| `HGI` | (11.1), E f(w*(∞)) |
| `relGap` | (E(Tot) - HGI)/HGI. `ufos_gap` shows both numbers are finite and HGI > 0 |
| `sym ρ` | arrival rates of Figures 1 and 2, all equal to ρ/2 |

## Checks

- `tools/lean_check.py`: pass, only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.
- `simulate.py` runs UFOS with real job sizes. It confirms w = w* at every event and 0 ≤ E(Tot) - HGI ≤ (I - 1)a/(1 - a) in the tested cases.
- The gaps in Table 4 agree with the bound: 2LLN 0.16, 0.51, 0.52 against ρ/(2 - ρ) = 0.67, 0.82, 0.90; 3LLN 0.14, 0.75, 1.01 against 1.33, 1.64, 1.81.

## Prior art

- **Main problem (Section 14, first version).** A. Budhiraja and D. Johnson, arXiv:1710.09042 (Math. Oper. Res. 45 (2020)), state that they construct threshold policies that attain HGI in heavy traffic under a ranking condition, which they say holds for the 2LLN, 3LLN and C3LN. Their arXiv:2312.14982 removes that condition and says it gives "a fairly complete solution to the open problem formulated there". The policy of the second paper adjusts the nominal flow rates, using thresholds determined from system parameters, and its heavy traffic condition (Condition 2) makes every resource critical at the same rate. Neither paper mentions UFOS (full-text search). I did not check their proofs.
- **2LLN.** Verloop and Núñez-Queija (Perf. Eval. 66 (2009), reference [24] of the paper; also Proposition 4.3.8 of Verloop's thesis, https://ir.cwi.nl/pub/14577) state that this priority rule stochastically minimizes the number of jobs for two nodes when the mean sizes are equal (I did not check the proof). Together with the Budhiraja-Johnson policy for the 2LLN and the lower bound of Budhiraja, Conroy and Johnson (arXiv:2312.14411), that would already give the I = 2 half of the conjecture as a limit along their scaling. I know of no place where this is written down. The explicit bound, the arbitrary rates and the case I = 3 (where UFOS is not known to be optimal) do not follow from it.
- **Linear networks with size-based policies.** Section 6.3.2 of Verloop's thesis has bounded-mean results for small jobs under related policies. The HGI benchmark does not appear there (it was introduced in 2014).
- **Searches on 2026-12-01.** "UFOS utilization first output second HGI heavy traffic linear network conjecture"; "bandwidth sharing linear network heavy traffic asymptotically optimal total number of jobs UFOS"; "Budhiraja Conroy Resource Sharing Networks and Brownian Control Problems UFOS"; "Yang Yang Stanford thesis resource sharing networks UFOS". Citing papers listed by Semantic Scholar for DOI 10.1287/13-SSY130 (18 papers): the seven with an arXiv version (1411.4841, 1412.4390, 1710.02548, 1710.09042, 1902.01100, 2012.13708, 2312.14411), and 2312.14982, contain no occurrence of "UFOS" (text search of the PDFs). Subscription-only citing papers were not read. No proof of the conjecture was found. OpenAlex was unavailable (daily limit).

## What stays open

- The Section 14 problem for general networks in its rate-free and partially critical versions.
- Other capacities, mean sizes, or non-exponential sizes, and the C3LN (for which the paper makes no conjecture).
- Families with λᵢ → 1 for some local type (that is, λ₀ → 0), where the bound (I - 1)a/(1 - a) is not uniform.

A side remark, by simulation only and not used above: Tables 3 and 4 print HGI = 8.80 for the C3LN at ρ = 0.80, the same number as for the 3LLN. `simulate.py` (and a longer run, 6 × 400000 arrivals) gives 7.33 ± 0.04 there, while at ρ = 0.90 and 0.95 it gives 15.98 ± 0.21 and 33.6 ± 0.7, in line with the printed 16.00 and 33.29. So 8.80 looks like a misprint, and the statement on page 548 that UFOS is "actually 8% below HGI performance" at ρ = 0.80 seems to rest on it.
