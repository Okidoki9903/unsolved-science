# FORM-20564: Exact Initial Bits of the Halting Probability $\Omega\sb U$ (Open Problem 4 of Calude & Calude, 2013)

This directory contains a self-contained Lean 4 (`v4.36.0`, `Init`-only) formalization and independent Python verification resolving **Open Problem 4 (Dinneen [16])** of:

- Cristian S. Calude and Elena Calude, *"Algorithmic Complexity of Mathematical Problems: An Overview of Results and Open Problems"*, CDMTCS Research Report 410 (Nov. 2011 / Nov. 2012); *International Journal of Unconventional Computing* **9** (3–4), 327–343 (2013). OpenAlex: `W2396918430`.

## Main Results

For the minimal universal prefix-free binary register machine $U$ of Calude & Calude (2010, Complex Systems 18-4, 387–401 / CDMTCS-369; CDMTCS-410 §§4–5):

1. **Prefix-Free Halting Domain (`OmegaCaludeU.domU_prefix_free`)**: Formal proof that `code1`, `code2`, `encodeInstr`, `encodeProg`, and the halting domain $\mathrm{dom}(U)$ (with over-read, under-read, and illegal-branch error semantics) are strictly prefix-free.
2. **Exact Syntactic Kraft Measure (`OmegaCaludeU.omega_le_one_fifth`)**: Every finite halting set of $U$ has Kraft sum at most $\frac{1}{5}$ (and the exact syntactic Kraft sum of all programs with $k$ conditional-jump instructions `=` is $W(k) = 6^{-(k+1)}$, with $\sum\sb {k=0}^{\infty} 6^{-(k+1)} = \frac{1}{5}$ and all $k=0$ programs halting with total weight $\frac{1}{6}$).
3. **Lean-Certified First 6 Exact Bits (`OmegaCaludeU.exact_initial_6_bits`)**:
   

$$
\frac{11}{64} = 0.171875 \;\le\; \Omega\sb U \;\le\; \frac{122547}{655360} \approx 0.186992 \;<\; \frac{12}{64} = 0.1875,
$$

   uniquely certifying the first **6 binary bits** of $\Omega\sb U$ as **`0.001011...`**.
4. **Extended Exact-Rational 8-Bit Certification (`verify_all.py`)**:
   

$$
\frac{46}{256} = 0.1796875 \;\le\; 0.1796968 \;\le\; \Omega\sb U \;\le\; 0.1831002 \;<\; \frac{47}{256} = 0.18359375,
$$

   uniquely certifying the first **8 binary bits** of $\Omega\sb U$ as **`0.00101110...`** (consistent with Monte Carlo estimate $\Omega\sb U \approx 0.18069 \pm 0.00014$).
5. **Structural Comparison with the 40 Bits of [12, 11]**: Exact generating-function analysis proves that naive length-bounded enumeration (used in [12, 11] for an 8-bit register machine) suffers $\Theta(2^{-0.10 N})$ tail decay on $U$ (tail $> 2^{-8.81}$ even at $N = 60$ bits / $1.82 \times 10^{14}$ programs), whereas our jump-count decomposition $W(k) = 6^{-(k+1)}$ evaluates infinite families of unbounded bit-length in closed rational form.

## Verification

```powershell
# 1. Pure Lean 4 v4.36.0 kernel verification (zero imports, zero custom axioms)
elan run leanprover/lean4:v4.36.0 lean attacks/form-20564-algorithmic-complexity-math/OmegaCaludeU.lean

# 2. Independent stdlib-only Python verification
python attacks/form-20564-algorithmic-complexity-math/verify_all.py
```

## Files

- `OmegaCaludeU.lean` — 3,112-line standalone `Init`-only Lean 4 formalization (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).
- `verify_all.py` — Portable stdlib-only independent verification of encodings, generating-function tail decay, Lean 6-bit bounds, extended 8-bit bounds, and Lean source hygiene.
- `REPORT.md` — Complete technical report with verbatim problem statements, December 2026 literature audit, mathematical proofs, and `#print axioms` record.
