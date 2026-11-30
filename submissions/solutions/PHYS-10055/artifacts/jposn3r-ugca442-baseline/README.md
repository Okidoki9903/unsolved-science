# UGCA 442: a small, reproducible rotation-curve baseline

This is a **specification audit with a reproduction of known results** for PHYS-10055. It is not a solution to the galaxy rotation problem. The artifact numerically reconstructs the rotation-curve portion of Lelli, McGaugh & Schombert (2016), Figure 5 lower-right, at the eight radii in their printed Table 2. It does not reproduce their photometric panel, radius annotations, grey Vflat selection band, black mean-Vflat line, zero-valued bulge curve, or full paper analysis. Lines simply connect the eight tabulated samples.

## Why this target

The catalog calls for exact verification with zero approximation but names no observational dataset, physical comparison, uncertainty treatment, or executable verifier. A small baseline can make that gap concrete. UGCA 442 is unusually tractable because the main paper prints all eight measurements and the corresponding figure, permitting an independent source transcription instead of testing our code against its own output. No new scientific result is claimed.

The catalog at repository commit `0d2b05e803c8c118b9fabdcbc3caa938364e4f08` labels PHYS-10055 open and community_audit_needed. The target has no registered verifier and `verifiers/pending/phys-10055` does not exist. Before work, no merged submission or graveyard entry for this ID was present; all-state PR searches for PHYS-10055 and UGCA442 returned no matches. The broad catalog issue #23 and existing generic catalog-lint artifacts were also inspected. Those cover catalog hygiene/provenance; this artifact supplies a specific empirical baseline and acceptance protocol. Search is best effort and must be refreshed before publication.

## Source and conventions

- Primary paper: [Lelli et al. 2016, AJ 152:157](https://doi.org/10.3847/0004-6256/152/6/157), [author-hosted PDF](https://astroweb.case.edu/ssm/papers/AJv152n157.pdf), Eq. 2 on p6, Table 2 on p6, Figure 5 on p10.
- Public data: [SPARC](https://astroweb.case.edu/SPARC/), `UGCA442_rotmod.dat` inside [Rotmod_LTG.zip](https://astroweb.case.edu/SPARC/Rotmod_LTG.zip), and [Table 1](https://astroweb.case.edu/SPARC/SPARC_Lelli2016c.mrt).
- SPARC Table 1 credits the original rotation curve to Cote, Carignan & Freeman (2000), AJ 120:3027, [ADS record](https://ui.adsabs.harvard.edu/abs/2000AJ....120.3027C/abstract). We reproduce the SPARC reduction, not an independent reduction of their telescope observations.
- Radii: kpc; all velocities: km/s. Adopted distance is 4.35 +/- 0.22 Mpc, inclination 64 +/- 7 degrees, quality flag 1. The tabulated speeds are already inclination corrected; no second sine correction is made.
- Eq. 2: `Vbar = sqrt(Vgas*abs(Vgas) + 0.5*Vdisk*abs(Vdisk) + 0.7*Vbul*abs(Vbul))`. The disk/bulge data are normalized to mass-to-light ratio 1. Gas already includes the authors' helium correction; no extra factor 1.33 is applied. Signed-square terms handle outward gas force, though UGCA 442 has no negative components. The bulge column is zero for this galaxy.
- Public availability is verified; an explicit SPARC redistribution license was not found. Whole source archives and PDF are downloaded into a local cache, not proposed for upstream distribution. The reference JSON contains a small attributed transcription of factual table values. No license is invented for the source. Maintainers should confirm their preferred licensing for the newly authored code.

## Rerun

The scientific environment is **CPython 3.9.13** and exact packages in `requirements.txt`, headed by matplotlib 3.9.4. Both versions are checked by the script. No randomness is used. Source bytes must match the SHA-256 values in `repro.json` and `reproduce.py`; changed source files fail closed.

With that environment active, one command downloads the two public inputs if absent, verifies their hashes, computes all checks, and writes the figure/CSV/JSON:

```text
python reproduce.py
```

For the prepared isolated Windows workspace, the exact offline rerun from the `science` folder is:

```powershell
.\.venv\Scripts\python.exe repo/submissions/solutions/PHYS-10055/artifacts/jposn3r-ugca442-baseline/reproduce.py --cache source-cache --offline
```

Fresh environment setup (using an already installed CPython 3.9.13) is `python -m venv .venv`, then `.venv/Scripts/python -m pip install -r requirements.txt` on Windows (or `.venv/bin/python` on Unix). Installing dependencies is separate from rerunning the calculation. Requirements include the resolved transitive versions; they are not system-wide installs. Package installation on another OS was not tested.

Upstream validation needs a newer Python because the repository evaluates a `Path | None` alias at runtime. We ran its unmodified checker with project-local **CPython 3.11.9** from the official Windows embeddable archive, SHA-256 `009d6bf7e3b2ddca3d784fa09f90fe54336d5b60f0e0f305c37f400bf83cfd3b`. That interpreter validates the manifest and schema; it did not generate the scientific output.

## Acceptance and actual result

The reference values were transcribed from the primary paper before the first numerical run. The tolerance is based on printed precision, not selected to hide a discrepancy. The machine-readable files have two decimal places for velocity components while Table 2 prints one.

| Comparison | Allowed absolute difference | Observed maximum |
|---|---:|---:|
| Radius vs printed Table 2 | 0.0051 kpc | 0 |
| Observed speed vs printed Table 2 | 0.051 km/s | 0 |
| Speed uncertainty vs printed Table 2 | 0.051 km/s | 0.0500 |
| Gas speed vs printed Table 2 | 0.051 km/s | 0.0500 |
| Disk speed at M/L=1 vs Table 2 | 0.051 km/s | 0.0400 |
| Bulge speed vs printed Table 2 | 0.051 km/s | 0 |
| Eq. 2 Vbar from full data vs rounded Table 2 | 0.1 km/s | 0.051408513 |

All seven comparisons pass across all eight radii. Vbar peaks at **24.487327335 km/s** among the tabulated samples (radius **3.79 kpc**). At **6.33 kpc**, Vobs is **56.5 km/s**, Vbar is **18.356325885 km/s**, and the residual is **38.143674115 km/s**. These derived diagnostics are not separately published source statistics or fresh discoveries. They agree with the source's qualitative baryonic shortfall. The plot was visually inspected; no claim of pixel-level agreement is made.

## What the passing checks do and do not establish

The raw-table comparison checks source reading, units, precision, and baseline reconstruction. It is not an independent astronomical observation or full scientific replication. The plotted error bars are the published velocity uncertainties; numerical tolerances are distinct from them. Distance, inclination, mass-to-light ratio, correlated measurements, and model uncertainty are held fixed. No dark-halo or modified-gravity fit, p-value, or physical model selection is performed. The parent question stays open.

The repository's `spec_audit` checks validate schema and catalog linkage; `sci_check.py` validates this manifest's hashes and pinned requirements **without executing the script**. A human maintainer must decide whether the proposed acceptance protocol is useful. A separate AI reviewer reran the code and checked the primary table/formula; this is disclosed AI review, not human peer review.

## AI disclosure

Codex authored the script, source transcription, audit, and documentation with a separate AI review agent. The exact runtime model identifier was unavailable and has not been guessed. A human selected the task, imposed the scope, and retains approval over any publication. Human domain judgment is still needed on sample selection, uncertainty modeling, scientific interpretation, and maintainer acceptance.
