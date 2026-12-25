# NetMHCIIpan 4.3 cross-check — HLTH-20149 peptide shortlist

**Date:** 2026-12-02, job submitted 18:01:41 UTC, results fetched ~18:02 UTC
**Tool:** NetMHCIIpan 4.3k (DTU Health Tech web service), EL prediction mode
**Job ID:** `6B105D05000BBEC3C677ED5E` — results page: `https://services.healthtech.dtu.dk/cgi-bin/webface2.cgi?jobid=6B105D05000BBEC3C677ED5E&wait=20`
**Raw files:** `netmhciipan_raw_job_6B105D05000BBEC3C677ED5E.html` (results page, preview only), `netmhciipan_out.xls` (full results, tab-separated text despite the .xls name), `netmhciipan_parsed.csv` (per-peptide %Rank_EL table)
**First-predictor results being checked:** MixMHC2pred 2.1-beta1, `parsed_Gal_d_2.csv` / `combined_all.csv`

## What was checked

The 4 shortlisted 15-mers (all Gal d 2 / ovalbumin, mature coordinates) against the same 10 alleles as the screen (7 DR + 3 DQ):

| # | Peptide | Positions (mature) |
|---|---|---|
| A1 | `FDVFKELKVHHANEN` | 12–26 |
| B1 | `AEAGVDAASVSEEFR` | 345–359 |
| B2 | `EKYNLTSVLMAMGIT` | 289–303 |
| B3 | `INKVVRFDKLPGFGD` | 53–67 |

Alleles submitted: `DRB1_0101, DRB1_0301, DRB1_0401, DRB1_0701, DRB1_1101, DRB1_1301, DRB1_1501, HLA-DQA10501-DQB10201, HLA-DQA10301-DQB10302, HLA-DQA10102-DQB10602`.

## Thresholds used for the verdicts

- **MixMHC2pred "strong"** (as defined in the screen): %Rank ≤ 2.0.
- **NetMHCIIpan SB (strong binder):** %Rank_EL ≤ 1.0 (the tool's own threshold). **WB (weak binder):** ≤ 5.0.
- A MixMHC2pred strong call is **confirmed** if NetMHCIIpan %Rank_EL ≤ 2.0 on the same allele (directly comparable cut), and **confirmed at SB** if ≤ 1.0.
- Verdicts: **confirmed** = every MixMHC2pred strong call confirmed at ≤ 2.0; **demoted** = some but not all confirmed, candidate still binds on ≥1 allele by both predictors; **killed** = no MixMHC2pred strong call confirmed and no allele ≤ 5.0 by NetMHCIIpan.

## Side-by-side results (%Rank; bold = strong by that tool's rule)

### A1 — `FDVFKELKVHHANEN` (12–26)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | **0.131** | **0.582** | FKELKVHHA | confirmed (SB) |
| DRB1*03:01 | **1.48** | 13.055 | VFKELKVHH | NOT confirmed |
| DRB1*04:01 | 4.50 | 2.222 | FKELKVHHA | weak (WB) |
| DRB1*07:01 | 3.80 | 6.846 | FKELKVHHA | no |
| DRB1*11:01 | **0.119** | **0.911** | FKELKVHHA | confirmed (SB) |
| DRB1*13:01 | **0.793** | 9.915 | FKELKVHHA | NOT confirmed |
| DRB1*15:01 | 3.95 | 7.973 | FKELKVHHA | no |
| DQ6.2 | 4.83 | 5.199 | FKELKVHHA | no |
| DQ8 | 6.97 | 40.280 | FKELKVHHA | no |
| DQ2.5 | 8.47 | 30.964 | FKELKVHHA | no |

**Verdict: DEMOTED (not killed).** 2 of 4 DR strong calls confirmed (01:01, 11:01, both at SB level, same 9-mer core FKELKVHHA on both predictors). DRB1*03:01 and *13:01 do not confirm (13.1, 9.9). Tier A (≥4 DR alleles) no longer holds — A1 is now a **2-DR binder** (+ weak *04:01). Still the only DR-led candidate, but its breadth is halved.

### B1 — `AEAGVDAASVSEEFR` (345–359)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | 13.7 | 59.301 | VDAASVSEE | no |
| DRB1*03:01 | 6.34 | 39.537 | AGVDAASVS | no |
| DRB1*04:01 | 6.39 | 31.158 | VDAASVSEE | no |
| DRB1*07:01 | 15.9 | 23.148 | DAASVSEEF | no |
| DRB1*11:01 | 13.9 | 78.091 | VDAASVSEE | no |
| DRB1*13:01 | 10.4 | 78.447 | VDAASVSEE | no |
| DRB1*15:01 | 18.7 | 80.847 | VDAASVSEE | no |
| DQ6.2 | **1.46** | 4.955 | VDAASVSEE | weak (WB), not confirmed at ≤2 |
| DQ8 | **0.0208** | **0.310** | VDAASVSEE | confirmed (SB) |
| DQ2.5 | **1.23** | 1.655 | VDAASVSEE | confirmed (≤2) |

**Verdict: CONFIRMED (DQ-only).** Best allele DQ8 strongly confirmed by both predictors (0.0208 vs 0.310, same core VDAASVSEE). DQ2.5 confirmed at ≤2. DQ6.2 drops from strong to weak (4.96). Zero DR confirmed by both — consistent with MixMHC2pred. Status unchanged in kind (DQ-only complement), breadth slightly narrower.

### B2 — `EKYNLTSVLMAMGIT` (289–303)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | 12.3 | 30.387 | YNLTSVLMA | no |
| DRB1*03:01 | 30.8 | 84.629 | YNLTSVLMA | no |
| DRB1*04:01 | **1.72** | 11.934 | YNLTSVLMA | NOT confirmed |
| DRB1*07:01 | 4.33 | 15.137 | YNLTSVLMA | no |
| DRB1*11:01 | 5.43 | 23.921 | YNLTSVLMA | no |
| DRB1*13:01 | 23.8 | 84.743 | YNLTSVLMA | no |
| DRB1*15:01 | 28.1 | 79.628 | YNLTSVLMA | no |
| DQ6.2 | **0.378** | 12.748 | NLTSVLMAM | NOT confirmed |
| DQ8 | 16.3 | 64.086 | YNLTSVLMA | no |
| DQ2.5 | 20.1 | 56.394 | YNLTSVLMA | no |

**Verdict: KILLED — removed from the shortlist.** Both MixMHC2pred strong calls contradicted (DRB1*04:01: 1.72 → 11.93; DQ6.2: 0.378 → 12.75). No allele ≤ 5.0 by NetMHCIIpan on any of the 10 alleles (NB = 0). Its 22-residue IgE clearance is irrelevant if it does not bind.

### B3 — `INKVVRFDKLPGFGD` (53–67)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | 50.6 | 24.271 | FDKLPGFGD | no |
| DRB1*03:01 | 3.31 | **0.662** | VRFDKLPGF | NEW strong (SB) — MixMHC2pred missed it |
| DRB1*04:01 | 12.1 | 14.192 | VRFDKLPGF | no |
| DRB1*07:01 | 59.9 | 28.354 | VRFDKLPGF | no |
| DRB1*11:01 | **1.45** | **0.442** | VVRFDKLPG | confirmed (SB) |
| DRB1*13:01 | **0.483** | **0.095** | VVRFDKLPG | confirmed (SB) |
| DRB1*15:01 | 10.8 | 3.628 | VVRFDKLPG | weak (WB) |
| DQ6.2 | 35.4 | 56.538 | VRFDKLPGF | no |
| DQ8 | 67.3 | 29.686 | VRFDKLPGF | no |
| DQ2.5 | 3.63 | 1.060 | VRFDKLPGF | weak (WB) |

**Verdict: CONFIRMED and STRENGTHENED.** Both MixMHC2pred strong calls confirmed at SB level (*11:01, *13:01), plus a new SB allele NetMHCIIpan finds that MixMHC2pred missed (*03:01, 0.662), plus two weak calls (*15:01, DQ2.5). B3 is now the strongest cross-validated binder in the shortlist (3 SB alleles). **Caveat unchanged:** its IgE clearance is exactly 3 residues — the thinnest margin in the shortlist. The best cross-validated binder is also the most fragile on IgE avoidance.

## Agreement summary

- MixMHC2pred strong calls (≤2.0) across the 4 peptides: **11** (A1: 4, B1: 3, B2: 2, B3: 2).
- Confirmed by NetMHCIIpan at ≤2.0: **6/11**. Confirmed at SB (≤1.0): **5/11**.
- New SB allele found only by NetMHCIIpan: **1** (B3 / DRB1*03:01).
- Per-candidate: A1 2/4 confirmed, B1 2/3, B2 0/2, B3 2/2 (+1 new).
- NetMHCIIpan NB counts (alleles ≤5.0): A1 = 3, B1 = 3, B2 = 0, B3 = 5.

## Revised shortlist: 3 of 4 survive

| # | Peptide | Status after cross-check |
|---|---|---|
| A1 | `FDVFKELKVHHANEN` | **Demoted** — still viable, now a 2-DR binder (01:01, 11:01) + weak 04:01. No longer Tier A. |
| B1 | `AEAGVDAASVSEEFR` | **Confirmed** — DQ-only, best allele DQ8 strongly confirmed by both. |
| B2 | `EKYNLTSVLMAMGIT` | **KILLED** — removed. |
| B3 | `INKVVRFDKLPGFGD` | **Confirmed, strengthened** — 3 SB alleles; now the strongest cross-validated binder. IgE-margin caveat stands. |

The headline changes: the shortlist is 3 peptides, not 4, and the lead is no longer clear-cut — A1 has the widest IgE clearance (11 residues) but narrowed DR breadth; B3 has the best cross-validated binding but the thinnest IgE clearance (exactly 3). The negative results for Bos d 9, Bos d 5, and Gal d 1 are unaffected by this cross-check (they were never shortlisted, and no second predictor was run on them).

## How the run was done (so it can be repeated)

The earlier NetMHCIIpan web POST timed out at 120 s with 0 bytes and was not retried. This retry succeeded. Three things were different / had to be fixed:

1. **The POST itself is fast.** Submitted 18:01:41 UTC, 302 redirect returned in 1.5 s. The earlier 120 s timeout was a server/network stall, not job size — the job is 4 peptides × 10 alleles.
2. **Do NOT follow the redirect with `curl -L`.** The 302 `Location` is `/cgi-bin/webface2.cgi?jobid=<ID>&wait=20`. Following it with `-L` converts the POST redirect to a GET that drops the jobid (`Configuration error: Jobid not provided`). Capture the `Location` header instead and GET the results URL separately.
3. **DQ allele names need the `HLA-` prefix.** Submitting `DQA10501-DQB10201` fails with `Error. DQA10501-DQB10201 cannot be found in hla_pseudo list`. The valid names (from the page's `allelesValid` map and pre-combined DQ options) are `HLA-DQA10501-DQB10201`, `HLA-DQA10301-DQB10302`, `HLA-DQA10102-DQB10602`. DR alleles take the plain `DRB1_0101` form.

Exact POST (backgrounded, 300 s curl timeout; completed in ~1.5 s):

```
curl -sS -m 300 -A "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36" \
  -X POST https://services.healthtech.dtu.dk/cgi-bin/webface2.fcgi \
  -F configfile=/var/www/services/services/NetMHCIIpan-4.3/webface.cf \
  -F inp=1 \
  -F "PEPPASTE=</tmp/netmhc_peptides.txt" \
  -F allele="DRB1_0101,DRB1_0301,DRB1_0401,DRB1_0701,DRB1_1101,DRB1_1301,DRB1_1501,HLA-DQA10501-DQB10201,HLA-DQA10301-DQB10302,HLA-DQA10102-DQB10602" \
  -F thrs=1 -F thrw=5 -F thrf=10 -F xlsdump=on -F sort=on \
  -D /tmp/netmhc_headers3.txt -o /tmp/netmhc_result3.html
```

Results fetch (after the `wait=20` interval):

```
curl -sS -m 60 -A "Mozilla/5.0 ..." "https://services.healthtech.dtu.dk/cgi-bin/webface2.cgi?jobid=6B105D05000BBEC3C677ED5E&wait=20" -o /tmp/netmhc_job3.html
curl -sS -m 60 "https://services.healthtech.dtu.dk/services/NetMHCIIpan-4.3/tmp/3006389_NetMHCIIpan.xls" -o netmhciipan_out.xls
```

Note: the results page itself shows only the first allele's first row inline; the full table is in the linked `NetMHCIIpan_out.xls` (tab-separated text, not real Excel). The `xlsdump=on` flag is what produces that file. The `NB` column in the output counts alleles with %Rank_EL ≤ 5.0.

Failed attempts on the way (kept for the record): (a) first retry with `-L` followed the redirect and returned `Configuration error: Jobid not provided`; (b) second POST with unprefixed DQ names ran but errored on `DQA10501-DQB10201 cannot be found in hla_pseudo list`. Both are documented in the run log (§8).

## Limits (unchanged from the screen)

- %Rank is a presentation prediction from two predictors, not measured binding, not T-cell activation, not tolerance. Agreement between predictors hardens the shortlist; it does not confirm the mechanism.
- Linear-only IgE avoidance; conformational IgE epitopes are not captured. B3's 3-residue clearance is the thinnest margin and the reason it was lowest priority before — now it is the best cross-validated binder, which is a tension, not a resolution.
- 10-allele panel only; no frequency-weighted population coverage computed.
- The cross-check was run only on the 4 shortlisted peptides, not on the full 876-window screen, so it cannot rescue candidates the first screen rejected, and it says nothing about the milk proteins or ovomucoid beyond what the screen already showed.

---

## Cross-check of the three surviving Gal d 2 clusters — 2026-12-02 (second run)

**Date:** 2026-12-02, job submitted 19:14:32 UTC, results fetched ~19:15 UTC
**Tool:** NetMHCIIpan 4.3k (DTU Health Tech web service), EL prediction mode — same service, same 10 alleles, same POST as the first run; only the peptide file changed (3 peptides).
**Job ID:** `6B106E18000BE03C79939E5F` — results page: `https://services.healthtech.dtu.dk/cgi-bin/webface2.cgi?jobid=6B106E18000BE03C79939E5F&wait=20`
**Raw files:** `netmhciipan_raw_job_6B106E18000BE03C79939E5F.html` (results page), `netmhciipan_clusters_out.xls` (full results, tab-separated text), `netmhciipan_clusters_parsed.csv` (per-peptide %Rank_EL table)
**First-predictor results being checked:** MixMHC2pred 2.1-beta1, `combined_all_rev2.csv` (mask-corrected pass/fail of record)

### Representatives

Best-scoring (lowest best %Rank) pass+strong window in each cluster, from `combined_all_rev2.csv`. The 289–303 cluster was NOT re-checked (B2 already killed in the first run). The 302–316 cluster's representative is the 302–316 window itself; its cluster-mates 303–317 (best 1.82) and 308–322 (best 1.45, n_strong 2, IgE gap 3) were not submitted.

| # | Peptide | Positions (mature) | MixMHC2pred best | IgE gap (rev2) |
|---|---|---|---|---|
| C1 | `IGLFRVASMASEKMK` | 214–228 | 1.57 (DQ8) | 13 |
| C2 | `SNVMEERKIKVYLPR` | 270–284 | 1.23 (DRB1*13:01) | 9 |
| C3 | `ITDVFSSSANLSGIS` | 302–316 | 1.15 (DRB1*04:01) | 9 |

Each representative has exactly one MixMHC2pred strong call (≤2.0), so each verdict turns on that single call. Same thresholds and verdict rules as the first run (confirmed = every strong call confirmed at ≤2.0; demoted = some but not all confirmed; killed = no strong call confirmed and no allele ≤5.0 by NetMHCIIpan).

### C1 — `IGLFRVASMASEKMK` (214–228)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | 3.92 | 8.933 | VASMASEKM | no |
| DRB1*03:01 | 18.8 | 51.967 | VASMASEKM | no |
| DRB1*04:01 | 8.51 | 12.078 | FRVASMASE | no |
| DRB1*07:01 | 20.3 | 12.314 | FRVASMASE | no |
| DRB1*11:01 | 11.2 | 13.585 | FRVASMASE | no |
| DRB1*13:01 | 16.1 | 33.996 | VASMASEKM | no |
| DRB1*15:01 | 5.67 | 8.909 | VASMASEKM | no |
| DQ6.2 | 24.7 | 30.708 | FRVASMASE | no |
| DQ8 | **1.57** | 14.019 | FRVASMASE | NOT confirmed |
| DQ2.5 | 3.47 | 1.462 | VASMASEKM | ≤2.0 by NetMHCIIpan only (weak 3.47 by MixMHC2pred) |

**Verdict: DEMOTED (boundary case — read the caveat).** Its sole MixMHC2pred strong call (DQ8 1.57 → 14.02) is contradicted, so its shortlist basis collapses. It is not a clean kill, though: NetMHCIIpan finds DQ2.5 at 1.462 (NB = 1), the same allele MixMHC2pred ranked second-best (3.47). Strictly it fits neither "demoted" (0 of 1 strong calls confirmed) nor "killed" (NB ≠ 0). What survives is a marginal DQ2.5-only signal, strong on one predictor and weak on the other — too thin to promote. It has the widest IgE clearance of the three (13 residues), which is now irrelevant if the binding does not cross-validate.

### C2 — `SNVMEERKIKVYLPR` (270–284)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | 19.8 | 72.615 | VMEERKIKV | no |
| DRB1*03:01 | 3.52 | 8.322 | VMEERKIKV | no |
| DRB1*04:01 | 22.5 | 92.206 | VMEERKIKV | no |
| DRB1*07:01 | 23.2 | 84.665 | ERKIKVYLP | no |
| DRB1*11:01 | 10.7 | 25.840 | VMEERKIKV | no |
| DRB1*13:01 | **1.23** | 9.862 | MEERKIKVY | NOT confirmed |
| DRB1*15:01 | 24.7 | 59.264 | VMEERKIKV | no |
| DQ6.2 | 23.4 | 54.569 | ERKIKVYLP | no |
| DQ8 | 22.3 | 80.355 | ERKIKVYLP | no |
| DQ2.5 | 26.0 | 96.912 | ERKIKVYLP | no |

**Verdict: KILLED — removed.** Same pattern as B2: the single MixMHC2pred strong call (DRB1*13:01 1.23 → 9.86) is contradicted, and no allele is ≤5.0 by NetMHCIIpan on any of the 10 alleles (NB = 0; best is DRB1*03:01 at 8.32). Its 9-residue IgE clearance is irrelevant if it does not bind.

### C3 — `ITDVFSSSANLSGIS` (302–316)

| Allele | MixMHC2pred | NetMHCIIpan %Rank_EL | Core (NetMHCIIpan) | Call |
|---|---|---|---|---|
| DRB1*01:01 | 11.8 | 10.872 | VFSSSANLS | no |
| DRB1*03:01 | 9.22 | 27.218 | VFSSSANLS | no |
| DRB1*04:01 | **1.15** | **0.831** | FSSSANLSG | confirmed (SB) |
| DRB1*07:01 | 6.33 | 5.982 | VFSSSANLS | no (just above WB) |
| DRB1*11:01 | 10.9 | 14.859 | FSSSANLSG | no |
| DRB1*13:01 | 30.6 | 31.053 | VFSSSANLS | no |
| DRB1*15:01 | 58.2 | 25.136 | VFSSSANLS | no |
| DQ6.2 | 10.8 | 7.577 | VFSSSANLS | no |
| DQ8 | 26.0 | 20.713 | VFSSSANLS | no |
| DQ2.5 | 22.1 | 14.146 | VFSSSANLS | no |

**Verdict: CONFIRMED.** Its single MixMHC2pred strong call confirms at SB level (DRB1*04:01 1.15 → 0.831; core shifts by one residue, FSSSANLSG vs VFSSSANLS, same region). 1/1 confirmed at ≤2.0 and at SB. No added breadth — NB = 1, only the confirmed allele; DRB1*07:01 sits just above the weak-binder cut at 5.98. Single-allele DRB1*04:01 binder, cross-validated at the strongest level, with a 9-residue IgE clearance.

## Agreement summary (second run)

- MixMHC2pred strong calls (≤2.0) across the 3 cluster representatives: **3** (one per peptide).
- Confirmed by NetMHCIIpan at ≤2.0: **1/3**. Confirmed at SB (≤1.0): **1/3**.
- No new SB allele found only by NetMHCIIpan in this run (C1's DQ2.5 at 1.462 is ≤2.0 but not SB).
- NetMHCIIpan NB counts (alleles ≤5.0): C1 = 1, C2 = 0, C3 = 1.

## Revised cluster status: 1 of 3 survives

| # | Peptide | Status after cross-check |
|---|---|---|
| C1 | `IGLFRVASMASEKMK` | **Demoted** — DQ8 basis contradicted; only a marginal DQ2.5 signal remains (NetMHCIIpan 1.46, MixMHC2pred 3.47). Not promotable as a candidate. |
| C2 | `SNVMEERKIKVYLPR` | **KILLED** — removed. Single strong call contradicted, NB = 0. |
| C3 | `ITDVFSSSANLSGIS` | **Confirmed** — single-allele DRB1*04:01 binder, cross-validated at SB (1.15 → 0.831), IgE gap 9. |

Combined across both cross-check runs: 7/14 MixMHC2pred strong calls confirmed at NetMHCIIpan ≤2.0 (6/14 at SB ≤1.0). The effective Gal d 2 shortlist after both runs is now **one window**: C3 (302–316), a single-allele DRB1*04:01 binder — and it is a cluster representative, not a Tier A/B candidate by the screen's own rules (Tier B required ≥2 strong alleles). The 308–322 window in the same cluster (best 1.45, n_strong 2, IgE gap 3) was not submitted and remains untested. The milk side is unaffected (never shortlisted). The clinical prediction in PR #4007 can stand; the egg candidate set is now effectively a single narrow DRB1*04:01 binder plus the Gal d 4 / Bos d 6 replacement hunt.
