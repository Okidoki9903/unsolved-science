# FORM-20970: Machine-Checked Resolution of the Shortest Single Axiom Problem for Positive Implicational Logic (Lean 4)

## Problem Context

Fitelson and Peltier (*"Applying Saturation-Based Theorem Proving to Open Problems in Positive Implicational Logic"*, *Journal of Automated Reasoning* 70, Article 5, 2026, DOI `10.1007/s10817-026-09752-1`) investigated Dolph Ulrich's four remaining 15-symbol candidate single axioms for Positive Implicational Logic (PIL, axiomatized by $`K = p \to (q \to p)`$ and $`S = (p \to (q \to r)) \to ((p \to q) \to (p \to r))`$). Saturation-based proving (Vampire) refuted three candidates (`u1`, `u2`, `u3`) while leaving the fourth candidate **`u4 = CCCpqrCCrCrsCqs`** ($`((p \to q) \to r) \to ((r \to (r \to s)) \to (q \to s))`$) open; Fitelson's subsequent 2026 follow-up characterized the condensed-detachment closure of `u4` as an infinite linear sequence failing to derive $`p \to p`$, confirming C. A. Meredith's 17-symbol single axioms are minimal.

*(Note: A non-Lean `source_check.py` submission PR `#1841` exists as open on the repository; this submission supplies an independent exhaustive length-15 enumeration from first principles together with a full pure Lean 4.36.0 machine-checked formalization strengthening non-axiomatizability from Condensed Detachment to arbitrary Substitution + Modus Ponens.)*

---

## Main Results Verified in Pure Lean 4 (`PILSingleAxiom.lean`)

Zero external imports (Lean `v4.36.0` core), zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only (0 axioms for `u4_is_pil_theorem`):

1. **`u4_is_pil_theorem`:** Explicit Hilbert `K, S` derivation proving $`\mathsf{DerivablePIL}\ u_4`$ (valid theorem of Positive Implicational Logic).
2. **`u4_derivable_characterization`:** Complete classification of every formula derivable from $`u_4`$ under **arbitrary Substitution + Modus Ponens** (`Derivable`, and hence also `CDDerivable` via `cd_to_derivable`):
   $$\forall \varphi,\ \mathsf{Derivable}\ u_4\ \varphi \implies \exists n\ \sigma,\ \varphi = \mathsf{subst}\ \sigma\ (\mathsf{u4Seq}\ n),$$
   where $`\mathsf{u4Seq}\ 0 = u_4`$ and $`\mathsf{u4Seq}\ (n+1) = D(u_4, \mathsf{u4Seq}\ n)`$ with symbol lengths $`15, 25, 23, 37, 35, 49, 47, \dots`$.
   - Major premise $`\mathsf{u4Seq}\ 0 = u_4`$ (`mp_zero_step`) always outputs a substitution instance of $`\mathsf{u4Seq}\ (i+1)`$.
   - Any major premise $`\mathsf{u4Seq}\ j`$ with $`j \ge 1`$ (`mp_ge_one_impossible`) forces $`\mathsf{subst}\ \sigma\ (\mathsf{u4Ant}\ i) = \mathsf{subst}\ \sigma\ (\mathsf{u4ConL}\ i)`$ under a common substitution $`\sigma`$, refuted for every $`i \ge 0`$ (`u4Ant_ne_u4ConL`) by strict `Nat` symbol-size bounds (`no_subst_var_eq_imp`).
3. **`u4_derivable_size_ge_15` & `u4_not_single_axiom_for_PIL`:** Every formula derivable from $`u_4`$ has symbol size $`\ge 15`$; consequently `u4` cannot derive $`K`$ (size 5), $`S`$ (size 13), or $`I = p \to p`$ (size 3) under either `Derivable` or `CDDerivable`.

---

## Independent Exhaustive Python Verification (`verify_u4.py`)

In addition to `PILSingleAxiom.lean`, our standalone enumeration (`enum_15.py` / `filter_fast.py` / `filter_size4.py`) filtered all $`C_7 \times 3{,}263`$ canonical length-15 formulas down to $`409{,}543`$ classical tautologies, $`391{,}379`$ PIL theorems (via Dyckhoff `LJT`), and the exact 4 surviving candidates `u1..u4` (`u1..u3` separated by saturation/countermodels; `u4` completely closed above). `verify_u4.py` cross-checks all four length-15 candidates and `u4Seq(n)` / `f71Seq(n)` up to $`n = 30`$.

```bash
python tools/lean_check.py submissions/solutions/FORM-20970/artifacts/sntnthb-pil-u4-lean4/PILSingleAxiom.lean
python submissions/solutions/FORM-20970/artifacts/sntnthb-pil-u4-lean4/verify_u4.py
```
