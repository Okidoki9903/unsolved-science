# FORM-20500: Formal Resolution of Open Problems in Operator Theory

This repository contains complete, loophole-free, machine-checked Lean 4 (`v4.36.0`, `Init`-only) resolutions of **three named open problems** (Questions 7, 8, and 11) from:

- **Source paper**: T. Bermúdez, M. González, and J. Pello, *"Several Open Problems in Operator Theory"*, *Extracta Mathematicae*, Vol. 28, No. 2 (2013), pp. 149–156 (OpenAlex `W2403455819`; Diamond Open Access via University of Extremadura `https://dehesa.unex.es/bitstream/10662/10273/4/2605-5686_28_2_149.pdf`).

## Resolved Open Problems

| Problem | Author (Section) | Resolution | Lean 4 File | Main Formalized Theorems |
| :--- | :--- | :--- | :--- | :--- |
| **Question 7** | Robin Harte (Sec. 3) | **NO** ($\pi'(T\sb Y) \subseteq \pi(T\sb Y) = \pi(T)$ always, strict in general) | `HarteSpectralProblems.lean` (1,587 lines) | `harte_q7_pi_eq_pi_restriction`, `harte_q7_pi'_restriction_subset_pi`, `LInf.harte_q7_answer_no` |
| **Question 8** | Robin Harte (Sec. 3) | **YES** ($\pi(T'\sb Y) = \emptyset$ always) | `HarteSpectralProblems.lean` (1,587 lines) | `harte_q8_pi_quotient_empty` |
| **Question 11** | Vladimír Müller (Sec. 5) | **NO** for all $m \ge 2$ on any Hilbert space $K$; **NO** for $m = 1$ on any separable $K$ | `MullerUniversalMIsometry.lean` (2,616 lines) | `muller_q11_no_universal_ge_3`, `WeightedL2.shift_two_isometry`, `WeightedL2.muller_q11_no_universal_ge_2`, `muller_q11_no_separable_universal_1` |

## Verification

All Lean 4 proofs are **pure standalone Lean 4 `v4.36.0`** (`Init`-only, zero external imports, zero custom axioms, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).

```bash
elan run leanprover/lean4:v4.36.0 lean HarteSpectralProblems.lean
elan run leanprover/lean4:v4.36.0 lean MullerUniversalMIsometry.lean
python verify_all.py
```

See [REPORT.md](./REPORT.md) for the verbatim problem statements, full December 2026 literature audit of all 13 questions in the paper, complete mathematical proofs, and `#print axioms` records.
