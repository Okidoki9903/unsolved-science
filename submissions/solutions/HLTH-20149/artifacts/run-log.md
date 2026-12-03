# Epitope-mapping run log — HLTH-20149 peptide-first screen (Stage 1, in silico)

**Date:** 2026-12-02 (all times UTC; local CST = UTC−6)
**Run directory:** `~/workspace/hlth-20149-simulation/epitope-runs/`
**Hypothesis doc:** `~/workspace/hlth-20149-peptide-first-draft/peptide-first-milk-egg-cure-protocol.md` (read in full first)
**Rule:** research only. No PR filed, no git repo touched, no paid account, no money spent, no personal data submitted anywhere.

## 1. Allergen sequences — UniProt verification (17:18 UTC)

Fetched via REST, one curl per ID:

```
curl -sS -f "https://rest.uniprot.org/uniprotkb/<ID>.fasta" -o "<ID>.fasta"
curl -sS -m 30 "https://rest.uniprot.org/uniprotkb/<ID>.txt" -o "<ID>.txt"
```

| Supposed ID | Verified? | Entry name | Protein | Organism | Length (precursor) | Signal / chain (from .txt FT lines) | Mature length |
|---|---|---|---|---|---|---|---|
| P02662 | ✅ | CASA1_BOVIN | Alpha-S1-casein | Bos taurus OX=9913 | 214 | SIGNAL 1..15, CHAIN 16..214 | 199 |
| P02754 | ✅ | LACB_BOVIN | Beta-lactoglobulin | Bos taurus OX=9913 | 178 | SIGNAL 1..16, CHAIN 17..178 | 162 |
| P01005 | ✅ | IOVO_CHICK | Ovomucoid | Gallus gallus OX=9031 | 210 | SIGNAL 1..24, CHAIN 25..210 | 186 |
| P01012 | ✅ | OVAL_CHICK | Ovalbumin | Gallus gallus OX=9031 | 386 | INIT_MET 1 (removed), CHAIN 2..386; SIGNAL 22..48 "Not cleaved" | 385 |

All four IDs from the hypothesis were correct. No correction needed.
Saved: `P02662.fasta`, `P02754.fasta`, `P01005.fasta`, `P01012.fasta` (+ `.txt` records).
Numbering used downstream is **mature-chain numbering** (1 = first residue of the UniProt CHAIN feature).
UniProt offsets: Bos d 9 mature = UniProt − 15; Bos d 5 = −16; Gal d 1 = −24; Gal d 2 = −1.

## 2. MHC-II binding prediction — IEDB API BLOCKED, MixMHC2pred used instead

### 2a. IEDB tools API — not runnable (three independent failures, ~17:19–17:28 UTC)

1. `browser.open https://tools-api.iedb.org/` → failed: "Page not found … network error (DNS, timeout, or connection refused)". Not retried.
2. `curl -m 30 https://tools-api.iedb.org/` → `curl: (52) Empty reply from server`, HTTP 000.
3. `curl -m 40 -X POST https://tools-api.iedb.org/mhc_II_binding` (method=IEDB_recommended, full Bos d 9 sequence, HLA-DRB1*01:01, length=15) → timed out after 40 s, 0 bytes received, exit 28.
4. `curl -m 30 https://www.iedb.org/` → HTTP 000, empty reply.
5. `curl -m 20 https://query-api.iedb.org/epitope_search?...` → HTTP 000, empty reply.

Conclusion: **the IEDB is unreachable from this environment at every host tried** (tools-api, www, query-api). No HTTP response at all — this is not a missing-key or rate-limit response. The IEDB-recommended method could therefore not be run, and the IEDB B-cell (BepiPred) API could not be run either (same host). Literature IgE maps were used instead (stronger evidence than a B-cell prediction — see §3).

### 2b. DTU NetMHCIIpan-4.3 web service — POST attempt timed out, NOT retried

- `curl https://services.healthtech.dtu.dk/services/NetMHCIIpan-4.3/` → HTTP 200; form inspected (posts multipart/form-data to `/cgi-bin/webface2.fcgi`; allele field takes comma-separated names, max 15; default strong-binder threshold %Rank = 1, weak = 5).
- Allele names confirmed from `alleles_name.txt`: DRB1_0101 etc.; DQ pairs as `DQA10501-DQB10201`.
- `curl -m 120 -X POST https://services.healthtech.dtu.dk/cgi-bin/webface2.fcgi -F inp=0 -F SEQPASTE=<P01005 FASTA> -F length=15 -F allele=DRB1_0101 -F thrs=1 -F thrw=5 -F thrf=10 -F xlsdump=on` → **timed out after 120 s with 0 bytes received**. The exec call also raised a user-confirmation request that timed out unanswered. **Per instructions, this POST was not retried.** No NetMHCIIpan job was submitted; nothing is known to be running server-side.

### 2c. MixMHC2pred 2.1-beta1 — USED (free, local, no registration)

- Download: `curl -L https://github.com/GfellerLab/MixMHC2pred/releases/download/v2.1.beta1.2/MixMHC2pred-2.1-beta1.zip` → HTTP 200, 24,067,571 bytes. (First attempt with tag `v2.1` 404'd; correct tag found via the GitHub releases API.)
- Unzipped to `mixmhc2pred/`; binary `MixMHC2pred_unix` made executable.
- Install verification (17:32:18 UTC): bundled test case
  `./MixMHC2pred_unix -i test/testData.txt -o test/out.txt -a DRB1_15_01 DRB5_01_01 DPA1_02_01__DPB1_01_01 DQA1_01_02__DQB1_05_01 DQA1_01_02__DQB1_06_02`
  → output **byte-identical to `test/out_compare.txt`** (diff empty). Install verified.
- Allele definitions confirmed present in `mixmhc2pred/PWMdef/`: DRB1_01_01, DRB1_03_01, DRB1_04_01, DRB1_07_01, DRB1_11_01, DRB1_13_01, DRB1_15_01, DQA1_05_01__DQB1_02_01, DQA1_03_01__DQB1_03_02, DQA1_01_02__DQB1_06_02 (10 alleles).
- Input generation (`gen_inputs.py`): sliding 15-mer windows over each **mature** sequence with the 12-aa context MixMHC2pred wants (3 upstream + first 3 + last 3 of the peptide + 3 downstream; `-` at termini). Windows: Bos d 9 = 185, Bos d 5 = 148, Gal d 1 = 172, Gal d 2 = 371 (876 total). Inputs saved as `input_<protein>.txt`; `input_meta.json` records UniProt offsets.
- Prediction runs (17:32:39–17:32:42 UTC, ~4 s total):
  `./mixmhc2pred/MixMHC2pred_unix -i input_<protein>.txt -o raw_mixmhc2pred_<protein>.txt -a DRB1_01_01 DRB1_03_01 DRB1_04_01 DRB1_07_01 DRB1_11_01 DRB1_13_01 DRB1_15_01 DQA1_05_01__DQB1_02_01 DQA1_03_01__DQB1_03_02 DQA1_01_02__DQB1_06_02`
- Raw outputs saved as `raw_mixmhc2pred_<protein>.txt`; parsed (per-peptide %Rank per allele) by `parse_mixmhc.py` → `parsed_<protein>.csv`.
- **What the tool returns:** MixMHC2pred outputs a presentation **%Rank** per allele (0 = best, 100 = worst) plus the predicted 9-mer binding core. It does **not** output IC50 affinity. "Strong binder" was defined as **%Rank ≤ 2.0** (top 2% of random peptides; the binder threshold commonly used with MixMHC2pred). Best (lowest) %Rank per peptide is also reported everywhere, so the ≤1.0 stricter cut can be read off the tables. Weak threshold ≤ 5.0 counted as `n_le5` in the CSVs.

## 3. B-cell / IgE epitope regions — literature (IEDB API unreachable, §2a)

No BepiPred run was possible (same blocked IEDB host). Instead, experimentally mapped linear IgE epitopes were taken from peer-reviewed mapping studies (overlapping synthetic-peptide / SPOT-membrane / microarray screens with allergic-patient sera), plus IEDB linear-epitope sequences reproduced in Food Chemistry X 2023;20:100911 Table 1 (IEDB IDs cited there), mapped onto the mature sequences by exact string match (all 18 found; positions verified by script — see `ige_regions.py`).

Region sets (mature numbering) are defined in `ige_regions.py` and merged in `combine.py`. Full citations in `candidate-peptides.md`.

- **Bos d 9:** Chatchatee et al. JACI 2001 (9 regions) + Cerecedo et al. 2008 microarray (28–50) + 9 IEDB linear epitopes. Merged avoid-regions: 7–50, 69–78, 81–102, 106–120, 123–132, 136–194 → **128/199 residues (64%) covered; longest IgE-free stretch 18 aa (51–68).**
- **Bos d 5:** Järvinen et al. 2001 (1–16, 31–60, 67–86, 127–152) + Sélo et al. 1999 (major 41–60, 102–124, 149–162; minor 1–8, 25–40, 9–14, 84–91, 92–100) + Cerecedo 2008 (58–77, 76–95, 121–140) + 2012 set (56–70, 76–90, 136–150) + 9 IEDB epitopes. Merged: 1–100, 102–162 → **153/162 residues (94%) covered; only residue 101 is IgE-free.**
- **Gal d 1:** Mine et al. BBRC 2002 (9 epitopes) + Cooke & Sampson 1997 (5) + 2013 microarray (4–20, 46–59, 91–104) + 2007 and 2001 sets (Matsuo et al. 2015 Table 1). Merged: 1–24, 31–75, 80–134, 159–186 → **152/186 residues (82%) covered; IgE-free stretches 25–30, 76–79, 135–158.**
- **Gal d 2:** Mine & Rupa Protein Eng 2003 (5 dominant: 38–49, 95–102, 191–200, 243–248, 251–260) + Benedé et al. 2014 digestion-surviving IgE peptides (125–134, 141–154, 159–172, 164–176, 188–198, 326–336, 370–385). Merged: 10 regions → **118/385 residues (31%) covered; large IgE-free stretches incl. 1–37, 50–94, 201–242, 261–325, 337–369.** **[CORRECTED 2026-12-02 — see §8: + 11–19, 56–70, 357–366 (Elsayed & Stavseng 1994; Honma 1996) → 13 regions, 152/385 residues (39.5%). A1/B1/B3 all HELD; effective shortlist zero.]**

Numbering note for Gal d 2: Mine & Rupa (2003) number the 385-aa mature chain (Gly=1); the Matsuo 2015 table lists the same epitopes +1 (39–50 etc.) because it uses the 386-aa UniProt numbering (Met=1). Both were converted to mature numbering here.

## 4. Combination — `combine.py`, `sensitivity.py`

- Distance rule (primary): a 15-mer passes iff it has **zero residue overlap** with any merged IgE-avoid region **and ≥3 residues clearance** to the nearest region on both sides.
- Coverage rule: Tier A = passes + strong (%Rank ≤ 2) on **≥4 of the 7 DR alleles**. Tier B = passes + strong on ≥2 of the 10 alleles with best %Rank ≤ 1.0. Overlapping windows within 6 residues of a better window were collapsed to one representative.
- Output: `combined_all.csv` (all 876 windows with per-allele %Rank, IgE overlap/gap, pass/fail), `combined.json`.
- Sensitivity check (`sensitivity.py`): same rules but IgE set restricted to the **single primary fine-mapping study per protein** (Bos d 9: Chatchatee 9 regions; Bos d 5: Järvinen 4 ranges; Gal d 1: Mine 2002 9 epitopes; Gal d 2: Mine & Rupa 5 epitopes). Results in `candidate-peptides.md` §5.

## 5. Headline counts

| Protein | Windows | Any strong (≤2) | Pass IgE rule (no overlap, gap ≥3) | Pass + strong | Tier A (≥4 DR) | Tier B |
|---|---|---|---|---|---|---|
| Bos d 9 | 185 | 24 | 0 | 0 | 0 | 0 |
| Bos d 5 | 148 | 20 | 0 | 0 | 0 | 0 |
| Gal d 1 | 172 | 9 | 4 | 0 | 0 | 0 |
| Gal d 2 | 371 | 64 | 127 → **73** (Dec 2 mask correction, §8) | 20 → **8** | 1 → **0** | 3 → **1** (survivor B2, killed by cross-check) |
| **Total** | **876** | **117** | **131** → **77** | **20** → **8** | **1** → **0** | **3** → **1** |

## 6. Files in this directory

| File | Contents |
|---|---|
| `P02662.fasta`, `P02754.fasta`, `P01005.fasta`, `P01012.fasta` | UniProt FASTA as fetched (Step 1) |
| `P02662.txt`, `P02754.txt`, `P01005.txt`, `P01012.txt` | UniProt text records (signal/chain annotations) |
| `raw_mixmhc2pred_<protein>.txt` (4) | Raw MixMHC2pred output, verbatim |
| `parsed_<protein>.csv` (4) | Parsed per-peptide %Rank per allele |
| `input_<protein>.txt` (4), `gen_inputs.py`, `input_meta.json` | Prediction inputs + generator |
| `combined_all.csv`, `combined.json` | All 876 windows + IgE overlap/gap + pass/fail (ORIGINAL mask — superseded for Gal d 2 by the Dec 2 correction, §8) |
| `combined_all_rev2.csv`, `combined_rev2.json`, `rerun_mask_20261202.py`, `rerun-2026-12-02-mask-correction.log/.md` | Mask-correction rerun (2026-12-02, §8): all 876 windows with OLD + NEW overlap/gap/pass; 54 windows changed, all PASS→FAIL; current pass/fail of record |
| `ige_regions.py`, `combine.py`, `parse_mixmhc.py`, `sensitivity.py` | Analysis scripts (re-runnable) |
| `mixmhc2pred/` | MixMHC2pred 2.1-beta1 install (binary, PWMdef, test files) |
| `run-log.md` (this file) | This log |
| `candidate-peptides.md` | Shortlist + rationale + near-misses + sensitivity |

## 7. Limitations (for the parent's synthesis — do not soften)

- In-silico %Rank is a presentation prediction, not measured binding, not T-cell activation, and not clinical tolerance. Nothing here changes clinical care.
- The IEDB-recommended method could not be run at all (host unreachable); results rest on one alternative predictor (MixMHC2pred 2.1-beta1). A second predictor (NetMHCIIpan) would be the obvious cross-check once its web service is reachable or its POST is approved to retry.
- IgE-avoidance used **linear** epitopes only. Conformational (discontinuous) IgE epitopes exist for Bos d 5, Gal d 1 and Gal d 2 and are not captured by residue ranges; "outside known IgE regions" does not mean "cannot bind IgE".

## 8. Egg IgE mask correction + rerun — 2026-12-02 (Astra action #1)

**Trigger.** A Dec 2 review found the original Gal d 2 mask missed three experimentally IgE-interacting segments from two primary studies (Elsayed & Stavseng 1994; Honma 1996).

**Coordinate verification (no discrepancy — no STOP).** Live UniProt REST fetch of P01012 byte-identical to local `P01012.fasta`. Mature chain = precursor minus Met1 (385 aa). Exact-match checks against the mature chain: CFDVFKELK at mature 11–19 (find()=11); EFRADHPFLF at mature 357–366 (find()=357); mature 56–70 extracted as VVRFDKLPGFGDSIE, independently confirmed by PMC3573279 Table ("56–70 | VVRFDKLPGFGDSIE"). Both papers number from the mature chain. A1/B1/B3/B2 sequences re-verified at their stated mature coordinates.

**Change.** Three intervals added as `IGE_ADD_20261202` in `ige_regions.py` (original `IGE` untouched):
- (11,19,'ElsayedStavseng1994-IgE-inhibition') — CFDVFKELK, specific IgE inhibition, DOI 10.1159/000236710
- (56,70,'ElsayedStavseng1994-IgE-inhibition') — VVRFDKLPGFGDSIE, IgE inhibition
- (357,366,'Honma1996-IgE-hapten-BAT') — EFRADHPFLF, IgE epitope in 2 patients + haptenic inhibition of basophil histamine release, DOI 10.1111/j.1365-2249.1996.tb08301.x, PMID 8608645

**Rerun.** `python3 rerun_mask_20261202.py` — recomputed overlap/gap/pass for all 876 windows from the existing MixMHC2pred scores (no new predictor jobs), same rule (zero overlap + ≥3 clearance). Self-check passed: recomputed OLD values match `combined_all.csv` exactly for all 876 windows. Outputs: `combined_all_rev2.csv`, `combined_rev2.json`; log `rerun-2026-12-02-mask-correction.md` (+ raw stdout `.log`).

**Results.** Gal d 2 merged regions 10 → 13; coverage 118/385 (31%) → 152/385 (39.5%). Gal d 2 pass 127 → 73; pass+strong 20 → 8; Tier A 1 → 0; Tier B (clustered) 3 → 1. **54 windows changed, all PASS→FAIL, zero FAIL→PASS** (20 around 11–19, 21 around 56–70, 13 around 357–366). Other three proteins unchanged. Candidates: A1 gap 11 → overlap 8 (HELD); B1 gap 8 → overlap 3 (HELD); B3 gap 3 → overlap 12 (HELD). The single surviving Tier B window is B2, already killed by the NetMHCIIpan cross-check — **effective shortlist: zero**. A1/B1/B3 remain as ex vivo BAT comparators only. The egg side now needs replacement candidates alongside the milk hunt.

**Not touched.** No PR changes, no filings, no new predictor jobs (per task scope).
- Epitope-region edges from decapeptide mapping have ~±5 aa resolution; the ≥3-residue clearance is a screening convention, not a safety margin.
- Only 4 proteins were screened (the hypothesis's set). Milk also contains αS2-, β-, κ-casein, α-lactalbumin, BSA; egg also ovotransferrin, lysozyme — not screened.
- Allele panel (7 DR + 3 DQ) is a common-allele subset, not population coverage; no frequency-weighted coverage was computed.

## 8. NetMHCIIpan 4.3 cross-check — RETRIED AND COMPLETED (2026-12-02, ~18:01–18:02 UTC)

User approved the retry ("try everything"). Full results: `netmhciipan-crosscheck.md`; raw: `netmhciipan_raw_job_6B105D05000BBEC3C677ED5E.html`, `netmhciipan_out.xls`, `netmhciipan_parsed.csv`.

### 8a. What blocked the first attempt, and how the retry fixed it

1. The Dec 2 earlier POST (full P01005 FASTA, 1 allele, `-m 120`) timed out with 0 bytes and was not retried per instructions. The retry used only the 4 candidate peptides (`/tmp/netmhc_peptides.txt`: FDVFKELKVHHANEN, AEAGVDAASVSEEFR, EKYNLTSVLMAMGIT, INKVVRFDKLPGFGD) in **peptide mode** (`inp=1`, `PEPPASTE`), all 10 alleles. The POST itself returned in ~1.5 s — the earlier 120 s timeout was a server/network stall, not job size.
2. **Do NOT use `curl -L`.** First retry followed the 302 to `/cgi-bin/webface2.cgi` and got `Configuration error: Jobid not provided` (the redirect-to-GET drops the jobid). Fix: capture the `Location` header (`-D`) and GET `https://services.healthtech.dtu.dk/cgi-bin/webface2.cgi?jobid=<ID>&wait=20` separately.
3. **DQ allele names need the `HLA-` prefix.** POST with `DQA10501-DQB10201` ran but errored: `Error. DQA10501-DQB10201 cannot be found in hla_pseudo list`. Valid names (from the page's `allelesValid` map + pre-combined DQ options): `HLA-DQA10501-DQB10201`, `HLA-DQA10301-DQB10302`, `HLA-DQA10102-DQB10602`. DR alleles use plain `DRB1_0101` form. Allele list verified against `https://services.healthtech.dtu.dk/services/NetMHCIIpan-4.3/alleles_name.txt` (2,718 lines) and the page's `allelesValid` JS map.

### 8b. Successful run (18:01:41 UTC)

```
curl -sS -m 300 -A "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36" \
  -X POST https://services.healthtech.dtu.dk/cgi-bin/webface2.fcgi \
  -F configfile=/var/www/services/services/NetMHCIIpan-4.3/webface.cf \
  -F inp=1 -F "PEPPASTE=</tmp/netmhc_peptides.txt" \
  -F allele="DRB1_0101,DRB1_0301,DRB1_0401,DRB1_0701,DRB1_1101,DRB1_1301,DRB1_1501,HLA-DQA10501-DQB10201,HLA-DQA10301-DQB10302,HLA-DQA10102-DQB10602" \
  -F thrs=1 -F thrw=5 -F thrf=10 -F xlsdump=on -F sort=on \
  -D /tmp/netmhc_headers3.txt -o /tmp/netmhc_result3.html
→ HTTP 302 in 1.48 s; Location: /cgi-bin/webface2.cgi?jobid=6B105D05000BBEC3C677ED5E&wait=20
```

Results fetched after the 20 s wait; the results page shows only the first allele/row inline — the full table is the linked `NetMHCIIpan_out.xls` (`https://services.healthtech.dtu.dk/services/NetMHCIIpan-4.3/tmp/3006389_NetMHCIIpan.xls`, tab-separated text, HTTP 200, 2,225 bytes). Parsed by script into `netmhciipan_parsed.csv`; side-by-side vs `parsed_Gal_d_2.csv` in `netmhciipan-crosscheck.md`.

### 8c. Verdicts (NetMHCIIpan SB ≤1.0, WB ≤5.0; MixMHC2pred strong ≤2.0)

| # | Peptide | MixMHC2pred strong | NetMHCIIpan confirmed (≤2.0) | Verdict |
|---|---|---|---|---|
| A1 | FDVFKELKVHHANEN | 4 DR | 2 DR (01:01 0.582, 11:01 0.911; both SB) | **DEMOTED** — Tier A no longer holds; still viable, 2-DR binder + weak 04:01 |
| B1 | AEAGVDAASVSEEFR | 3 DQ | 2 DQ (DQ8 0.310 SB, DQ2.5 1.655); DQ6.2 weak 4.955 | **CONFIRMED** (DQ-only) |
| B2 | EKYNLTSVLMAMGIT | 2 (DR 04:01, DQ6.2) | 0; best 11.93, NB = 0 | **KILLED** — removed from shortlist |
| B3 | INKVVRFDKLPGFGD | 2 DR | 2 DR confirmed at SB + NEW SB DRB1*03:01 (0.662) + 2 WB | **CONFIRMED, STRENGTHENED** — now the strongest cross-validated binder (3 SB); IgE-gap caveat (exactly 3) stands |

Agreement: 6/11 MixMHC2pred strong calls confirmed at NetMHCIIpan ≤2.0 (5/11 at SB ≤1.0); 1 new SB allele found only by NetMHCIIpan. Revised shortlist: **3 of 4 survive**. Negative results for Bos d 9 / Bos d 5 / Gal d 1 unaffected (cross-check ran only on the 4 shortlisted peptides). No standalone-binary install was needed (web service worked); no license form was submitted; no IEDB retry was needed for this step. The standalone-binary route (step 2 in the task) was not attempted because route 1 succeeded.
