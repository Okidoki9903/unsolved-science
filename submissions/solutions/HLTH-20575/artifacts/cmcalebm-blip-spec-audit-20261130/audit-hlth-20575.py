#!/usr/bin/env python3
"""Spec audit for Unsolved Science HLTH-20575, revision 17 (stdlib only, Python 3.10+).

Reproduces the audit's findings from a pinned, vendored snapshot so that
offline replay needs no network; live refresh re-queries the sources and
reports drift separately. In --live --repo-root . mode the catalog entry
is also loaded from the repository tree at the pinned commit (git show)
and cross-checked against the vendored snapshot, so the independent
upstream reproduction actually inspects the tree. An unavailable API is
reported as UNAVAILABLE and never counts as evidence of absence.

Pinned catalog: upstream commit b85742e2961a36d117d7f582c92b353e4e8127ad,
web/data/shards/health-sciences.json. The snapshot file committed next to
this script (catalog-hlth-20575-pinned-b85742e.json) carries that entry
verbatim plus the minimum live-source fields with per-field provenance.

Findings the script inspects (machine-checked):
  F1  The pinned catalog statement is generic boilerplate: it names no
      baseline, dataset, clinical endpoint, or numerical threshold.
  F2  The declared verifier path (verifiers/pending/hlth-20575) has no
      tracked entry in the repository tree at the pinned commit. The
      check inspects tracked entries (git ls-tree lists files and tree
      entries) and distinguishes a successful lookup showing absence from
      a failed lookup: a failed lookup exits 2 (UNAVAILABLE) and records
      no verdict, while a successful lookup with no entry records absence
      AT THE DECLARED PATH (not absence of any verifier anywhere). An
      unrelated file at the path proves tracked content, not a usable
      verifier.
  F3  Hong et al. (NCT02118987) is a single-group, non-randomized pilot
      (allocation N/A, enrollment 5) with no posted results.
  F4  Stein et al. 2022 (NCT02266355) is the second prospective
      omalizumab-desensitization pilot (n=9, single-arm, oxaliplatin,
      grade 1/2 reactions only). It was absent from revisions 1-13
      because the PubMed search was carboplatin-scoped; the record is
      now part of the screened evidence base (STEIN_2022), classified
      as outside B1 eligibility (single-arm, non-carboplatin, grade 1/2)
      but inside the prospective-evidence-base count. It does not change
      the "no eligible randomized trial" finding.

Manual source-paper finding (NOT machine-checked): the source paper is a
2-patient case report; its observations cannot establish what either
patient would have experienced with RDD alone. Recorded in
source_paper_facts_manual and human_reading_required, not asserted by
the machine-checked structural checks.

Reviewer judgments (labelled as such, NOT machine-checked): the taxonomy
misfiling, the setting/dose gaps, the absence claim's search record, and
the B1 candidate specification in the submission payload.

Statistical specification (rev 14): complete-data reference analysis and
planning calculations use Newcombe method 10, without continuity
correction. The primary estimator and confidence procedure under
incomplete ascertainment remain to be specified. Power figures are exact
enumeration of the operating probability of an approximate, nominal
two-sided 95% interval (not "exact" coverage). No confirmatory error
control is claimed for this candidate specification. Sizing uses the
single design example of 59 patients per arm (50% placebo success, true
+25-point gain: 80.87% detection, 2.26% probability of supporting the
+25-point target); rev 7's planning sizes (58/55/47/33) are a historical
note only. The 75% figure is a parameter-space boundary, not a
feasibility claim. Direction is reported as higher/lower composite
success or direction uncertain, never as overall clinical benefit or
toxicity. newcombe_interval() and _wilson_bounds() reject fractional and
boolean counts at runtime, so the "never feed fractional imputed counts
to ordinary Newcombe" rule is enforced at the interval function itself,
not only in aggregate_and_decide(). Moderate gains are underpowered at
the design example: a true +15-point gain (65% vs 50%) has 38.08%
detection at 59/arm and a +10-point gain (60% vs 50%) 19.66%; the
smallest per-arm n reaching 80% detection at +15 is 167 (80.13%; 79.74%
at 166). At 60% placebo success a +25-point gain needs 85% treatment
success, at 70% it needs 95%, at 75% it needs 100%: the +25 target is
out of reach at plausible control rates. Revision 17: the target-support
probability in newcombe_ci_success_probability() now uses the literal
comparison (lo >= target), matching the decision rule exactly; the 1e-12
tolerance is removed. The closest count-pair lower bounds are ~0.028/
0.044 percentage points from the 25-point boundary at 55/59 per arm, so
no published figure changes; the full suite was re-run to confirm. The candidate specification is
unchanged in revision 14; the sequencing changes instead: systematic
review, then registry, then feasibility pilot, then the definitive RCT
only if the gates pass (see the revision 14 note in the submission).

Fixture tests (exit non-zero if any fails):
  T1  Scoring: patient 2, cycle 1 of the source paper (full dose given,
      mild skin-only reaction during the documented infusion) must score
      completed_full_dose=yes, free_from_any_reaction=no,
      completed_without_moderate_or_severe=yes over the documented
      infusion. The source patients are OUTSIDE the documented B1
      population (no qualifying prior RDD), so no primary B1 patient
      score is emitted from them: score_b1_patient returns
      "inapplicable". Applying the outcome definition to that cycle while
      explicitly ignoring eligibility is a separate illustration only,
      and it yields "missing" (unknown), because the paper documents no
      systematic 24-hour follow-up. The observed infusion and the full
      endpoint get separate fields. The paper's 24-hour references concern
      patient 1's index event and the timing of the initial RDD, not
      systematic follow-up after these cycles. Counts are scoped to the
      two newly reported patients (the Table also contains three earlier
      published cases); they are descriptive cycle counts, not ten
      independent outcomes, ten measured dose fractions, or ten complete
      24-hour assessments. Aggregate calibration: 10/10 cycles completed,
      6/10 any-grade reaction-free. These test definitions only; they are
      not a placebo baseline and not ten independent patients.
  T2  Decision: the verifier must report exactly TWO decisions from one
      interval: direction and 25-point target status. Units are
      percentage points throughout for interpret_ci (the Newcombe
      functions use fractions internally; callers convert). The target is
      "at least +25 points": L >= 25 counts as SUPPORTED, including
      equality. Intervals are read UNROUNDED: [24.999, 30] is UNRESOLVED
      for the target and [20, 24.999] is RULED OUT, even though a
      displayed bound reads 25. Reversed bounds are invalid (ValueError).
      A CI of +1 to +8 rules out the 25-point target AND supports a
      smaller benefit; a verifier must report both facts, and must not
      call that result the pre-specified meaningful benefit. Non-finite
      bounds (NaN or infinity) are invalid (ValueError).
  T2b Power: sizing uses the single 59/arm example. Historical: rev 7's
      normal-approximation sizes (58/55/47/33) deliver only 78-80%
      detection under Newcombe. Unrounded boundary: detection at 59/arm
      is >= 0.80 and at 58/arm is < 0.80. False-benefit declarations at
      equal risks are also enumerated (no confirmatory error control is
      claimed; if the registered protocol claims it, it must evaluate
      false-benefit declarations, target declarations near the boundary,
      and coverage under the actual analysis and allocation design).
      (rev 14) Moderate gains are underpowered at the design example:
      +15 points detects at 38.08% at 59/arm, +10 at 19.66%; the
      smallest per-arm n reaching 80% detection at +15 is 167.
  T2d Patient-level rule: failure when ANY failure component is
      established; success when EVERY success component is established;
      unknown otherwise. Components: cancellation, incomplete dose,
      qualifying reaction with ONSET inside the window, death before the
      end of the window, and complete 24-hour follow-up. A reaction whose
      onset is inside the window counts even if it reaches grade 2/3
      after the window; onset beyond the window does not count for the
      primary endpoint (safety event only). Onset is computed by
      is_qualifying_reaction() from onset time and worst Brown grade, not
      passed in pre-adjudicated. A patient with no reaction (worst grade
      below 2) has no qualifying reaction even with no onset time
      recorded; an unknown grade is unknown, and a non-finite onset time
      is invalid (rev 12). Death before RDD, during RDD,
      or after full delivery but before the end of the window counts as
      failure under the composite strategy. Missing components (unknown
      dose, unknown follow-up, unknown cancellation, unknown vital
      status) yield "missing" unless a failure component is established;
      None for cancellation or vital status is unknown, never False (rev
      11: None no longer evaluates as False). Every fixture gives
      complete inputs.
  T2d1 (rev 17) Separate fields: the observed-infusion findings and the
      full primary endpoint are separate outputs from the same synthetic
      patient record. Three integration fixtures: (A) permanently
      cancelled infusion — observed infusion not applicable, full
      endpoint failure; (B) completed dose with a documented Brown
      grade 3 reaction during infusion and incomplete follow-up —
      observed infusion completed without moderate-or-severe = no, full
      endpoint failure; (C) completed dose with mild observed symptoms
      and incomplete follow-up — observed infusion completed without
      moderate-or-severe = yes, full endpoint missing, never success.
      The individual rules were already covered by T2d fixtures; T2d1
      asserts the combined output structure.
  T2e Reproducible power: smallest per-arm n reaching 80% detection
      (two-sided 95% Newcombe interval, exact enumeration, equal
      allocation, complete ascertainment, +25-point true gain): 60/59/
      48/34 at placebo 30/50/60/70%. No B1 control rate exists, so the
      table spans scenarios; the registered protocol must prespecify its
      rate and check power under its anticipated missingness.
  T3  Negative control: Erives et al. (bioRxiv 2026.11.09.765431, v1
      posted 2026-11-11) — the authors reported activity against
      receptor-bound IgE for 20 of 91 experimentally characterized
      disruptor designs in a competitive binding assay; in a
      dose-titration assay, three variants removed more receptor-bound
      IgE than omalizumab at the reported concentrations. Neither assay
      measured carboplatin RDD outcomes. It must classify as mechanistic
      evidence with zero eligible randomized patients and the clinical
      endpoint unavailable (recorded as missing, not as a zero clinical
      effect). A second negative control puts omalizumab in the
      intervention role of a mechanistic paper: a comparator-role test
      alone would give it clinical credit, so the clinical-endpoint
      requirement must also hold. It is insufficient evidence to score B1.
  T4  End-to-end: randomized patient records -> arm aggregation ->
      interval computation -> decision labels. Separate tests for patient
      scoring, arm aggregation, interval computation, and decision
      labels, then one end-to-end run. The end-to-end run scores raw
      patient records through score_b1_patient() (rev 11: earlier runs
      passed pre-scored strings). Covers unequal realized
      denominators, zero/all successes, duplicate patient IDs (rejected),
      missing or non-string patient_id (rejected), no usable
      observations, the missing-data branch (unknowns present:
      no Newcombe interval is computed; observed counts plus best/worst
      bounds are reported), arm order (reversal flips the decision), and
      unit conversion (fractions x 100 = percentage points).
      newcombe_interval() and _wilson_bounds() reject fractional and
      boolean counts at runtime (rev 11).

  T5  (rev 14) Stein record: Stein et al. 2022 (NCT02266355, PMID
      35849782) is recorded in the screened evidence base with its
      design (single-arm, oxaliplatin, grade 1/2 reactions only, n=9 of
      12 planned, 12% HSR rate over 58 cycles). It is classified as
      outside B1 eligibility and outside the randomized-trial count, but
      inside the prospective-pilot count (Hong + Stein = 2). The checks
      assert the audit's own record; the record's fields were verified
      against ClinicalTrials.gov API v2 and PubMed esummary, 2026-11-30.

  T6  (rev 15) Loophole wording: the submission payload's loophole must
      describe the prospective evidence base as TWO single-arm pilots
      (Hong + Stein), not Hong alone. Revision 14 added Stein to the
      screened evidence base but left "the only prospective trial
      (Hong ...)" in both loophole copies (spec_issue.loophole and
      payload.loophole); an independent reviewer of rev 14 caught it.
      The check reads the payload next to this script and asserts the
      corrected wording names both pilots, contains no "only prospective
      trial", keeps the two copies identical, and stays under the
      3000-character limit.

Self-test (--self-test): four verifier-path scenarios in a temporary git
repository (real verify.py at the declared path; an unrelated file at the
path; path absent; lookup failure on a nonexistent commit, which must
return None) plus a mutation negative test (mutating the vendored
statement or the verifier flag must flip the corresponding structural
check, and the unmutated input must pass). If a finding does not flip,
the check itself is broken.

Usage (from the repository root):
  python3 submissions/solutions/HLTH-20575/artifacts/cmcalebm-blip-spec-audit-20261130/audit-hlth-20575.py --offline
  python3 submissions/solutions/HLTH-20575/artifacts/cmcalebm-blip-spec-audit-20261130/audit-hlth-20575.py --live --repo-root .
  python3 submissions/solutions/HLTH-20575/artifacts/cmcalebm-blip-spec-audit-20261130/audit-hlth-20575.py --self-test

Exit codes: 0 = all structural checks and fixture tests passed;
1 = a check or test failed; 2 = an input is missing or a live source is
unavailable (no verdict is recorded in that case).
"""
import argparse
import json
import math
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

DOI = "10.18176/jiaci.0499"
PINNED_COMMIT = "b85742e2961a36d117d7f582c92b353e4e8127ad"
CATALOG_REL = "web/data/shards/health-sciences.json"
VERIFIER_REL = "verifiers/pending/hlth-20575"
UA = {"User-Agent": "unsolved-science-audit-hlth-20575/3.0"}
MEANINGFUL_DIFF_POINTS = 25

# Stein et al. 2022 (NCT02266355) — the second prospective
# omalizumab-desensitization pilot. Recorded in revision 14; absent from
# revisions 1-13 because the PubMed search was carboplatin-scoped
# ("omalizumab AND carboplatin AND desensitization"). Fields verified
# against ClinicalTrials.gov API v2 and PubMed esummary, 2026-11-30.
STEIN_2022 = {
    "pmid": "35849782",
    "doi": "10.46883/2022.25920965",
    "nct": "NCT02266355",
    "authors": "Stein S, Dooley K, Ubohla NV, Hochster HS",
    "journal": "Oncology (Williston Park) 2022;36(7):414-419",
    "sponsor": "Yale University",
    "phase": "PHASE1",
    "status": "COMPLETED",
    "enrolled": 9,
    "planned": 12,
    "allocation": "NA",
    "drug": "oxaliplatin",
    "index_reaction_grade": "1/2",
    "regimen": "omalizumab 300 mg SC every 2 weeks alternating with oxaliplatin",
    "design": "single-arm prospective pilot, prespecified 1-sided binomial design (null 70% HSR rate to 35%)",
    "hsr_rate_pct_over_cycles": 12,
    "cycles": 58,
    "completed_ge_2_cycles": "8/9",
    "completed_ge_4_cycles": "7/9",
    "eligible_randomized_trial": False,
    "in_prospective_pilot_count": True,
    "b1_eligible": False,
}


def script_dir() -> Path:
    return Path(__file__).resolve().parent


def submission_loophole_text() -> tuple[str | None, bool | None]:
    """Loophole text of the submission payload next to this script.

    Returns (text, copies_identical). In the repo layout the envelope is
    submissions/solutions/HLTH-20575/cmcalebm-blip-spec-audit-20261130.json
    (two levels above the artifacts dir), so both copies can be compared;
    in the working copy the payload object is solution.json beside the
    script, so copies_identical is None. Returns (None, None) when no
    payload file is found.
    """
    envelope_path = script_dir().parent.parent / "cmcalebm-blip-spec-audit-20261130.json"
    if envelope_path.is_file():
        env = json.loads(envelope_path.read_text(encoding="utf-8"))
        loop1 = (env.get("spec_issue") or {}).get("loophole")
        loop2 = (env.get("payload") or {}).get("loophole")
        if loop1 is None or loop2 is None:
            return None, False
        return loop1, loop1 == loop2
    payload_path = script_dir() / "solution.json"
    if payload_path.is_file():
        payload = json.loads(payload_path.read_text(encoding="utf-8"))
        return payload.get("loophole"), None
    return None, None


def snapshot_path() -> Path:
    return script_dir() / "catalog-hlth-20575-pinned-b85742e.json"


def get_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=UA)
    with urllib.request.urlopen(req, timeout=30) as resp:
        if resp.status != 200:
            raise RuntimeError(f"{url} -> HTTP {resp.status}")
        return json.load(resp)


def verifier_present_in_tree(repo_root: Path, commit: str) -> bool | None:
    """True/False if checkable at the pinned commit, None if not checkable."""
    git = repo_root / ".git"
    if git.exists():
        try:
            out = subprocess.run(
                ["git", "-C", str(repo_root), "ls-tree", "-r", "--name-only", commit, "--", VERIFIER_REL],
                capture_output=True, text=True, timeout=30, check=True,
            )
            return bool(out.stdout.strip())
        except (subprocess.SubprocessError, OSError):
            return None
    p = repo_root / VERIFIER_REL
    return p.exists()


def catalog_entry_in_tree(repo_root: Path, commit: str) -> dict | None:
    """Load HLTH-20575 from CATALOG_REL at commit, or None if not checkable."""
    git = repo_root / ".git"
    if not git.exists():
        return None
    try:
        out = subprocess.run(
            ["git", "-C", str(repo_root), "show", f"{commit}:{CATALOG_REL}"],
            capture_output=True, text=True, timeout=30, check=True,
        )
        shard = json.loads(out.stdout)
    except (subprocess.SubprocessError, OSError, json.JSONDecodeError):
        return None
    for item in shard:
        if isinstance(item, dict) and item.get("id") == "HLTH-20575":
            return item
    return None


def score_cycle(full_dose_given: bool, worst_reaction: str, observed_through: str = "documented infusion") -> dict:
    """Score one desensitization cycle. worst_reaction: none|mild|moderate|severe.

    The without-moderate-or-severe outcome is scored only over the window
    actually observed; anything beyond documented follow-up is recorded as
    data unavailable, never assumed.
    """
    return {
        "completed_full_dose": bool(full_dose_given),
        "free_from_any_reaction": bool(full_dose_given) and worst_reaction == "none",
        "completed_without_moderate_or_severe": bool(full_dose_given) and worst_reaction in ("none", "mild"),
        "observation_window": observed_through,
    }


def interpret_ci(lo: float, hi: float, meaningful_points: float = MEANINGFUL_DIFF_POINTS) -> dict:
    """Interpret a 95% CI for the absolute difference (omalizumab - placebo).

    Units are PERCENTAGE POINTS throughout this function. Returns exactly
    TWO decisions from one interval: (1) direction — "benefit" (entire CI
    above zero), "harm" (entire CI below zero), or "uncertain"; (2) the
    pre-specified 25-point target status — "supported" | "ruled_out" |
    "unresolved". The target is "at least +25 points", so L >= 25 counts
    as SUPPORTED, including equality (L == 25). Direction is reported as
    higher/lower composite success, never as overall clinical benefit or
    toxicity: a cancellation alone can move this endpoint, and a positive
    direction decision does not settle benefit-risk or establish that
    reactions were prevented. Intervals are read UNROUNDED: [+5, +25]
    leaves the target unresolved (L < 25) while [+25, +35] supports it.
    Reversed bounds are invalid and raise ValueError. The legacy
    "any_benefit" field is retained alongside "direction" for
    compatibility with earlier revisions; it carries the same
    information as direction (supported = benefit, ruled_out = harm,
    unresolved = uncertain).
    """
    if not (math.isfinite(lo) and math.isfinite(hi)):
        raise ValueError("invalid interval: bounds must be finite")
    if lo > hi:
        raise ValueError("invalid interval: lower bound exceeds upper bound")
    meaningful = ("supported" if lo >= meaningful_points
                  else "ruled_out" if hi < meaningful_points else "unresolved")
    any_benefit = ("supported" if lo > 0
                   else "ruled_out" if hi < 0 else "unresolved")
    direction = "benefit" if lo > 0 else "harm" if hi < 0 else "uncertain"
    return {
        "ci_points": [lo, hi],
        "meaningful_target_points": meaningful_points,
        "meaningful_benefit": meaningful,
        "any_benefit": any_benefit,
        "direction": direction,
    }


B1_ROLES = {
    "intervention": "omalizumab",
    "comparator": "matched placebo",
    "measurement": "clinical breakthrough reaction at first scheduled RDD",
}


Z_975 = 1.959963984540054


def _require_count_pair(k: int, n: int, label: str) -> None:
    if isinstance(k, bool) or isinstance(n, bool) or not isinstance(k, int) or not isinstance(n, int):
        raise TypeError(f"{label} counts must be exact integers (no fractional imputed counts)")
    if n <= 0 or k < 0 or k > n:
        raise ValueError(f"invalid {label} counts: k={k}, n={n}")


def _wilson_bounds(k: int, n: int) -> tuple[float, float]:
    """Wilson score interval (no continuity correction) for k/n."""
    _require_count_pair(k, n, "wilson")
    p = k / n
    d = 1 + Z_975 * Z_975 / n
    c = (p + Z_975 * Z_975 / (2 * n)) / d
    h = Z_975 * math.sqrt(p * (1 - p) / n + Z_975 * Z_975 / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def _binom_pmf(k: int, n: int, p: float) -> float:
    return math.comb(n, k) * p ** k * (1 - p) ** (n - k)


def newcombe_interval(k_treat: int, n_treat: int, k_ctrl: int, n_ctrl: int,
                      wilson_cache: dict | None = None) -> tuple[float, float]:
    """Two-sided 95% Newcombe interval (method 10; Wilson, no continuity
    correction) for the difference of two independent proportions.
    Fractions throughout; callers convert to percentage points (x 100).
    Rejects fractional/non-integer counts at runtime."""
    _require_count_pair(k_treat, n_treat, "treatment")
    _require_count_pair(k_ctrl, n_ctrl, "control")
    if wilson_cache is None:
        wilson_cache = {}

    def wb(k: int, n: int) -> tuple[float, float]:
        if (n, k) not in wilson_cache:
            wilson_cache[(n, k)] = _wilson_bounds(k, n)
        return wilson_cache[(n, k)]

    p1, p0 = k_treat / n_treat, k_ctrl / n_ctrl
    l1, u1 = wb(k_treat, n_treat)
    l0, u0 = wb(k_ctrl, n_ctrl)
    d = p1 - p0
    lo = d - math.sqrt((p1 - l1) ** 2 + (u0 - p0) ** 2)
    hi = d + math.sqrt((u1 - p1) ** 2 + (p0 - l0) ** 2)
    return (lo, hi)


def detection_probability(n: int, placebo_rate: float, treatment_rate: float) -> float:
    """P(two-sided 95% Newcombe interval excludes zero in favor of treatment).

    Exact binomial enumeration of the operating probability of an
    approximate, nominal two-sided 95% interval (not "exact" coverage),
    equal allocation, complete outcome ascertainment. Sizing and scoring
    use the SAME interval (rev 8): the normal-approximation sizes in rev 7
    (58/55/47/33 per arm) deliver only 78-80% detection under this rule.
    """
    wilson_cache: dict = {}
    pmf0 = [_binom_pmf(k, n, placebo_rate) for k in range(n + 1)]
    pmf1 = [_binom_pmf(k, n, treatment_rate) for k in range(n + 1)]
    total = 0.0
    for k1 in range(n + 1):
        for k0 in range(n + 1):
            lo, _ = newcombe_interval(k1, n, k0, n, wilson_cache)
            if lo > 0:
                total += pmf1[k1] * pmf0[k0]
    return total


def newcombe_ci_success_probability(n: int, placebo_rate: float, treatment_rate: float,
                                    target_points: float = MEANINGFUL_DIFF_POINTS) -> float:
    """P(Newcombe lower bound reaches the target): exact enumeration."""
    wilson_cache: dict = {}
    pmf0 = [_binom_pmf(k, n, placebo_rate) for k in range(n + 1)]
    pmf1 = [_binom_pmf(k, n, treatment_rate) for k in range(n + 1)]
    target = target_points / 100.0
    total = 0.0
    for k1 in range(n + 1):
        for k0 in range(n + 1):
            lo, _ = newcombe_interval(k1, n, k0, n, wilson_cache)
            if lo >= target:
                total += pmf1[k1] * pmf0[k0]
    return total


def is_qualifying_reaction(onset_hours_post_infusion: float | None,
                           worst_grade: int | None,
                           window_hours: float = 24.0) -> bool | None:
    """Onset-governs rule: Brown grade >= 2 with symptom onset <= window_hours
    counts even if progression to grade 2/3 occurs after the window."""
    if worst_grade is None or isinstance(worst_grade, bool):
        return None
    if worst_grade < 2:
        return False
    if onset_hours_post_infusion is None:
        return None
    if isinstance(onset_hours_post_infusion, bool) or not math.isfinite(onset_hours_post_infusion):
        raise ValueError(f"invalid onset time: {onset_hours_post_infusion!r}")
    return onset_hours_post_infusion <= window_hours


def score_primary_endpoint(received_full_dose: bool | None,
                             moderate_severe_breakthrough: bool | None,
                             cancelled_before_first_rdd: bool | None,
                             followup_complete_through_24h: bool | None,
                             died_before_window_end: bool | None = False) -> str:
    """Primary-endpoint outcome: 'success' | 'failure' | 'missing'.

    One rule for every randomized patient. Failure when ANY failure
    component is established; success when EVERY success component is
    established; unknown otherwise. Failure components: cancellation
    before the first scheduled RDD (any reason, including progression),
    incomplete dose, a qualifying reaction, or death before the end of
    the 24-hour window. Success components: full dose delivered, no
    qualifying reaction, no cancellation, complete 24-hour follow-up,
    alive through the window.

    Composite-variable strategy under ICH E9(R1) (rev 8 correction: rev 7
    wrongly called this treatment-policy). The intercurrent event is part
    of the outcome definition: a cancelled first infusion IS failure, for
    any reason including progression. Analyzing all randomized patients
    fixes the analysis population; it does not make the rule
    treatment-policy.

    ONSET RULE (rev 10): moderate_severe_breakthrough means a documented
    qualifying (Brown grade 2 or 3) reaction whose SYMPTOM ONSET is
    inside the window (infusion start through 24 hours after infusion
    end, inclusive). A reaction that starts inside the window but reaches
    grade 2/3 after the window still counts (onset governs). A reaction
    whose onset is beyond the window does not count for the primary
    endpoint (it remains a safety event). Biphasic reactions are scored
    on the first phase's onset; uncertain onset is adjudicated blinded
    and, if unresolved, the component is unknown (missing, not failure,
    unless another failure component is established).

    DEATH RULE (rev 10): death before RDD, during RDD, or after full
    delivery but before the end of the window counts as failure under
    the composite strategy (the patient did not achieve composite
    success). Deaths are reported separately by arm with cause and
    timing; the registered protocol must state this rule explicitly.

    A completed dose with mild symptoms and no documented 24-hour
    follow-up is UNKNOWN (missing), never assumed a success. A None
    component (unknown dose, unknown reaction, unknown follow-up, unknown
    cancellation, unknown vital status) yields "missing" unless a failure
    component is established. None for cancellation or vital status is
    unknown, never False.
    """
    if cancelled_before_first_rdd is True or died_before_window_end is True:
        return "failure"
    if received_full_dose is False or moderate_severe_breakthrough is True:
        return "failure"
    if (received_full_dose is True and moderate_severe_breakthrough is False
            and cancelled_before_first_rdd is False
            and died_before_window_end is False
            and followup_complete_through_24h is True):
        return "success"
    return "missing"


def score_b1_patient(documented_prior_failed_rdd: bool,
                     documented_severe_breakthrough_during_rdd: bool,
                     received_full_dose: bool | None,
                     moderate_severe_breakthrough: bool | None,
                     cancelled_before_first_rdd: bool | None,
                     followup_complete_through_24h: bool | None,
                     died_before_window_end: bool | None = False) -> str:
    """Primary B1 score for one patient, or 'inapplicable'.

    Never emits a primary B1 patient score from a patient outside the
    documented B1 population. The source patients return 'inapplicable'
    (no documented qualifying prior RDD). Applying score_primary_endpoint
    to them directly is a separate illustration of the outcome
    definition, not a B1 score.
    """
    if not b1_eligible(documented_prior_failed_rdd,
                       documented_severe_breakthrough_during_rdd):
        return "inapplicable"
    return score_primary_endpoint(received_full_dose, moderate_severe_breakthrough,
                                  cancelled_before_first_rdd,
                                  followup_complete_through_24h,
                                  died_before_window_end)


def b1_eligible(documented_prior_failed_rdd: bool,
                 documented_severe_breakthrough_during_rdd: bool) -> bool:
    """B1 eligibility: a prior QUALIFYING carboplatin RDD is required.

    Either a prior RDD that ended before delivery of the planned dose
    because of a hypersensitivity reaction, or a Brown grade 3 breakthrough
    reaction during a prior RDD despite eventual dose completion. First
    RDD after index anaphylaxis is B2, not B1. Formal eligibility under
    a later protocol is a separate determination; this function tests
    only whether the documented history supplies a qualifying prior RDD.
    Neither source patient documents one (both received omalizumab before
    their first reported RDD), so a B1 primary score is inapplicable
    to them.
    """
    return bool(documented_prior_failed_rdd or documented_severe_breakthrough_during_rdd)


def best_worst_bounds(t_success: int, t_failure: int, t_unknown: int,
                      c_success: int, c_failure: int, c_unknown: int) -> tuple[float, float]:
    """Transparent supplement for incomplete ascertainment (rev 10).

    Returns (worst, best) possible risk differences in percentage points
    given the unknown outcomes: best case assigns every unknown
    treatment outcome to success and every unknown control outcome to
    failure; worst case reverses that. These are bounds, not estimates,
    and they are published alongside the observed success/failure/
    unknown counts.
    """
    n_t = t_success + t_failure + t_unknown
    n_c = c_success + c_failure + c_unknown
    if n_t == 0 or n_c == 0:
        raise ValueError("empty arm: best/worst bounds undefined")
    best = (t_success + t_unknown) / n_t - c_success / n_c
    worst = t_success / n_t - (c_success + c_unknown) / n_c
    return (worst * 100.0, best * 100.0)


def aggregate_and_decide(records: list[dict]) -> dict:
    """End-to-end: randomized patient records -> decision (rev 10).

    records: [{"patient_id", "arm" ("treatment"|"control"),
    "outcome" ("success"|"failure"|"missing")}]. Duplicate patient IDs
    are rejected. With unknowns present in either arm the ordinary
    Newcombe interval is NOT computed: the primary estimator and
    confidence procedure under incomplete ascertainment remain to be
    specified, so the function returns the observed counts plus
    best/worst bounds. With no usable observations (an arm with zero
    success-or-failure records) the interval is undefined. Otherwise it
    computes the Newcombe interval from the counts (fractions), converts
    to percentage points, and interprets it on the UNROUNDED interval.
    """
    counts = {"treatment": {"success": 0, "failure": 0, "missing": 0},
              "control": {"success": 0, "failure": 0, "missing": 0}}
    seen: set[str] = set()
    for r in records:
        pid = r.get("patient_id")
        if not isinstance(pid, str) or not pid.strip():
            raise ValueError(f"missing or invalid patient id: {pid!r}")
        if pid in seen:
            raise ValueError(f"duplicate patient id: {pid}")
        seen.add(pid)
        arm = r.get("arm")
        outcome = r.get("outcome")
        if arm not in counts:
            raise ValueError(f"unknown arm: {arm}")
        if outcome not in ("success", "failure", "missing"):
            raise ValueError(f"unknown outcome: {outcome}")
        counts[arm][outcome] += 1
    t, c = counts["treatment"], counts["control"]
    n_t = t["success"] + t["failure"] + t["missing"]
    n_c = c["success"] + c["failure"] + c["missing"]
    usable_t = t["success"] + t["failure"]
    usable_c = c["success"] + c["failure"]
    if n_t == 0 or n_c == 0 or usable_t == 0 or usable_c == 0:
        return {"status": "no_usable_observations", "observed": counts,
                "interval_points": None, "decision": None,
                "note": "at least one arm has no success-or-failure records; no interval is defined"}
    if t["missing"] > 0 or c["missing"] > 0:
        worst, best = best_worst_bounds(t["success"], t["failure"], t["missing"],
                                        c["success"], c["failure"], c["missing"])
        return {"status": "incomplete_ascertainment", "observed": counts,
                "interval_points": None,
                "best_worst_bounds_points": [round(worst, 2), round(best, 2)],
                "decision": None,
                "note": "Primary estimator and confidence procedure under incomplete "
                        "ascertainment remain to be specified; the ordinary Newcombe "
                        "interval is not computed from data with unknown outcomes. "
                        "Observed success/failure/unknown counts and best/worst bounds "
                        "are published alongside any estimated risks."}
    lo, hi = newcombe_interval(t["success"], n_t, c["success"], n_c)
    decision = interpret_ci(lo * 100.0, hi * 100.0)
    return {"status": "complete_data", "observed": counts,
            "interval_points": [round(lo * 100.0, 2), round(hi * 100.0, 2)],
            "decision": decision}


def sample_size_per_arm(placebo_rate: float, target_diff_points: float = 25.0,
                        power: float = 0.8) -> int:
    """Smallest patients per arm with >= power probability of detection.

    Detection = two-sided 95% Newcombe interval excluding zero (Wilson,
    no continuity correction), exact binomial enumeration of the operating
    probability of an approximate, nominal two-sided 95% interval, equal
    allocation, complete ascertainment. Same interval the verifier scores
    with. Raises ValueError when the target gain is mathematically
    impossible (placebo_rate + target > 100%). No B1 control-rate
    estimate exists, so callers must pass an assumed placebo rate; the
    registered protocol must prespecify it with a justification, and must
    check power under its anticipated missingness.
    """
    p0 = placebo_rate
    p1 = p0 + target_diff_points / 100.0
    if p1 > 1.0:
        raise ValueError("target gain impossible at this placebo rate")
    n = 5
    while n <= 500:
        if detection_probability(n, p0, p1) >= power:
            return n
        n += 1
    raise ValueError("no arm size up to 500 reaches the target power")


def treatment_rate_for_ci_success(n: int, placebo_rate: float,
                                  target_points: float = MEANINGFUL_DIFF_POINTS,
                                  prob: float = 0.8) -> float:
    """Treatment success rate giving `prob` chance the Newcombe lower bound
    reaches the target (bisection; the probability is monotone in the
    treatment rate). Rev 7's normal approximation said about +50 points
    at 55/arm and 50% placebo; the exact figure is about +46.5, because
    the approximation holds the standard error fixed while the treatment
    rate moves toward 100%, where its variance changes substantially."""
    lo = placebo_rate + target_points / 100.0
    hi = 1.0
    for _ in range(40):
        mid = (lo + hi) / 2
        if newcombe_ci_success_probability(n, placebo_rate, mid, target_points) >= prob:
            hi = mid
        else:
            lo = mid
    return hi


def feasible_placebo_rate(placebo_rate: float, target_diff_points: float = 25.0) -> bool:
    """Parameter-space boundary (rev 10): true while a target-point
    absolute gain is mathematically possible at this placebo rate. This
    is a boundary on the parameter space only — it says nothing about
    precision or recruitment feasibility, which are reported separately.
    At 75% placebo success, only 100% treatment success yields a
    25-point gain."""
    return placebo_rate + target_diff_points / 100.0 <= 1.0


def classify_evidence(record: dict) -> dict:
    """Classify one evidence record against the B1 clinical question.

    Intervention, comparator, and measurement are stored separately so a
    shared drug name cannot trigger clinical credit. A record only counts
    as clinical evidence for B1 if it has randomized patients undergoing
    carboplatin RDD with a clinical reaction endpoint. Anything else is
    mechanistic (or otherwise non-clinical) background: the clinical
    endpoint is recorded as MISSING, never as zero effect. A
    comparator-role test alone is not enough: a mechanistic paper that
    happened to put omalizumab in the intervention role still fails this
    test, because it has no clinical endpoint (see T3b).
    """
    endpoint = record.get("endpoint", "")
    randomized_patients = int(record.get("randomized_patients", 0) or 0)
    is_clinical_rdd = (
        randomized_patients > 0
        and "carboplatin" in record.get("intervention_setting", "").lower()
        and "reaction" in endpoint.lower()
    )
    roles = {
        "intervention": record.get("intervention", ""),
        "comparator": record.get("comparator", ""),
        "measurement": endpoint,
    }
    if is_clinical_rdd:
        return {
            "classification": "clinical_evidence",
            "roles": roles,
            "eligible_randomized_patients": randomized_patients,
            "clinical_endpoint": "available",
            "sufficient_to_score_b1": True,
        }
    return {
        "classification": "mechanistic_evidence",
        "roles": roles,
        "eligible_randomized_patients": 0,
        "clinical_endpoint": "unavailable (missing, not zero)",
        "sufficient_to_score_b1": False,
    }


def comparator_role_check(record: dict) -> dict:
    """Check whether a record's roles match B1's roles.

    In the Erives preprint the experimental antibodies are the intervention
    and omalizumab is the comparator; in B1 omalizumab is the intervention
    and matched placebo is the comparator. The roles are swapped, so even
    a genuine assay improvement cannot estimate the B1 treatment effect:
    different estimand, different comparator, different measurement.
    """
    roles = {
        "intervention": record.get("intervention", ""),
        "comparator": record.get("comparator", ""),
        "measurement": record.get("endpoint", ""),
    }
    match = roles == B1_ROLES
    return {
        "record_roles": roles,
        "b1_roles": dict(B1_ROLES),
        "roles_match_b1": match,
        "clinical_credit": match,
        "reason": ("roles match B1" if match else
                   "omalizumab is the comparator here but the intervention in B1; "
                   "measurement is an in vitro assay, not a clinical RDD outcome"),
    }


def check_pinned_entry(entry: dict, verifier_present: bool) -> list[str]:
    """Structural checks F1/F2 on a pinned catalog entry (extracted so the
    mutation negative test can exercise them). Returns failure strings."""
    failures: list[str] = []
    verif = entry.get("verification") or {}
    expected_statement = ("Peer-reviewed open frontier (2020, 11 citations) in Medicine & Clinical "
                          "Sciences \u203a Dermatology. Ready for anti-loophole formalization, "
                          "benchmarking, or verifiable breakthroughs.")
    if entry.get("statement") != expected_statement:
        failures.append("Pinned catalog statement differs from the recorded finding")
    if entry.get("subfield") != "Dermatology":
        failures.append("Pinned catalog subfield is not Dermatology")
    if (verif.get("tier"), verif.get("adapter")) != ("tier2_simulation", "docker_benchmark"):
        failures.append("Pinned verification tier/adapter mismatch")
    if verif.get("verifier_repo") != VERIFIER_REL:
        failures.append("Pinned declared verifier path mismatch")
    if verif.get("criteria") != ("Reproducible simulation or fixed-seed benchmark container objectively "
                                  "beating the public baseline."):
        failures.append("Pinned verification criteria mismatch")
    if verifier_present:
        failures.append("F2 no longer holds: a verifier now exists at the declared path")
    return failures


def run_fixture_tests() -> tuple[list[dict], list[str]]:
    results, failures = [], []

    def check(name, got, want):
        ok = got == want
        results.append({"test": name, "got": got, "want": want, "pass": ok})
        if not ok:
            failures.append(f"Fixture test {name} failed: got {got}, want {want}")

    def check_raises(name, fn, exc_type, match=None):
        try:
            fn()
            check(name, "no error raised", f"{exc_type.__name__} raised")
        except exc_type as exc:
            if match is not None and match not in str(exc):
                check(name, f"{exc_type.__name__} raised: {exc}",
                      f"{exc_type.__name__} raised with {match!r}")
            else:
                check(name, f"{exc_type.__name__} raised", f"{exc_type.__name__} raised")
        except Exception as exc:  # noqa: BLE001
            check(name, f"{type(exc).__name__} raised", f"{exc_type.__name__} raised")

    # T1a: patient 2, cycle 1 — full dose, mild skin-only reaction.
    p2c1 = score_cycle(True, "mild")
    check("scoring_patient2_cycle1", {
        "completed_full_dose": p2c1["completed_full_dose"],
        "free_from_any_reaction": p2c1["free_from_any_reaction"],
        "completed_without_moderate_or_severe": p2c1["completed_without_moderate_or_severe"],
    }, {"completed_full_dose": True, "free_from_any_reaction": False,
        "completed_without_moderate_or_severe": True})
    # T1a2 (rev 10): the source patients are OUTSIDE the documented B1
    # population, so no primary B1 patient score is emitted from them.
    # B1 applicability = outside documented B1 population; reported cycle
    # completion = yes; skin-only reaction during observed infusion = yes;
    # systematic 24-hour status = undocumented. Applying the outcome
    # definition while explicitly IGNORING eligibility is a separate
    # illustration only, and it yields "missing", not a B1 score.
    check("source_patient2_b1_primary_score",
          score_b1_patient(False, False, True, False, False, False), "inapplicable")
    check("source_patient1_b1_primary_score",
          score_b1_patient(False, False, True, False, False, True), "inapplicable")
    # (rev 13) Fixture hygiene: the per-patient B1 status of the source
    # patients is already asserted above via score_b1_patient ->
    # "inapplicable", and the patient 2 cycle 1 illustration (full dose,
    # mild reaction, no 24-hour follow-up -> "missing") is asserted once
    # in T2d as endpoint_full_dose_mild_incomplete_followup. The general
    # rule (no qualifying prior RDD -> not B1-eligible) is asserted once
    # in T2d2 as b1_eligible_first_rdd_after_anaphylaxis. The identical
    # calls were previously asserted again here under scenario aliases;
    # they are one computation each, so they are not re-asserted.
    # T1b: the other cells of the truth table.
    check("scoring_no_reaction", {k: v for k, v in score_cycle(True, "none").items() if k != "observation_window"},
          {"completed_full_dose": True, "free_from_any_reaction": True, "completed_without_moderate_or_severe": True})
    check("scoring_severe_reaction", {k: v for k, v in score_cycle(True, "severe").items() if k != "observation_window"},
          {"completed_full_dose": True, "free_from_any_reaction": False, "completed_without_moderate_or_severe": False})
    check("scoring_aborted_infusion", {k: v for k, v in score_cycle(False, "severe").items() if k != "observation_window"},
          {"completed_full_dose": False, "free_from_any_reaction": False, "completed_without_moderate_or_severe": False})
    # T1c: aggregate calibration across the source paper's 10 cycles,
    # computed from score_cycle() rather than asserted as literals.
    source_cycles = [score_cycle(True, "none")] * 6 + [score_cycle(True, "mild")] * 4
    check("aggregate_cycles", {
        "completed": f"{sum(c['completed_full_dose'] for c in source_cycles)}/{len(source_cycles)}",
        "any_grade_reaction_free": f"{sum(c['free_from_any_reaction'] for c in source_cycles)}/{len(source_cycles)}",
    }, {"completed": "10/10", "any_grade_reaction_free": "6/10"})

    # T2: decision fixture — each case asserts the TWO decisions (direction
    # and target status) from one unrounded interval, in percentage points.
    check("decision_ci_+1_to_+8", interpret_ci(1, 8),
          {"ci_points": [1, 8], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_+26_to_+40", interpret_ci(26, 40),
          {"ci_points": [26, 40], "meaningful_target_points": 25,
           "meaningful_benefit": "supported", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_+10_to_+30", interpret_ci(10, 30),
          {"ci_points": [10, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_-5_to_-1", interpret_ci(-5, -1),
          {"ci_points": [-5, -1], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "ruled_out",
           "direction": "harm"})
    # (-5, +5): the whole interval sits below +25, so the 25-point target
    # is ruled out even though the interval spans zero (direction is
    # genuinely uncertain there).
    check("decision_ci_-5_to_+5", interpret_ci(-5, 5),
          {"ci_points": [-5, 5], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "unresolved",
           "direction": "uncertain"})

    # T2b: power arithmetic, exact enumeration of the operating probability
    # of an approximate, nominal two-sided 95% interval. The single design
    # example is 59/arm at 50% placebo success: 80.87% detection, 2.26%
    # probability of supporting the 25-point target, and ~95.75%
    # treatment success for an 80% chance of supporting the target.
    # Historical note: rev 7's normal-approximation sizes (58/55/47/33)
    # deliver only 78-80% detection under this rule.
    check("power_detection_rev7_size_30pct",
          round(detection_probability(58, 0.30, 0.55) * 100, 2), 78.36)
    check("power_detection_rev7_size_50pct",
          round(detection_probability(55, 0.50, 0.75) * 100, 2), 78.88)
    check("power_detection_rev7_size_60pct",
          round(detection_probability(47, 0.60, 0.85) * 100, 2), 79.24)
    check("power_detection_rev7_size_70pct",
          round(detection_probability(33, 0.70, 0.95) * 100, 2), 79.97)
    check("power_detection_59arm_50pct",
          round(detection_probability(59, 0.50, 0.75) * 100, 2), 80.87)
    check("power_ci_success_59arm_50pct",
          round(newcombe_ci_success_probability(59, 0.50, 0.75) * 100, 2), 2.26)
    check("power_treatment_rate_for_80pct_ci_success_59arm",
          round(treatment_rate_for_ci_success(59, 0.50), 4), 0.9575)
    # Historical: the 55/arm figures (rev 7 planning size evaluated under
    # Newcombe), retained only to document why that size was superseded.
    check("power_ci_success_55arm_50pct_historical",
          round(newcombe_ci_success_probability(55, 0.50, 0.75) * 100, 2), 2.22)
    check("power_treatment_rate_for_80pct_ci_success_55arm_historical",
          round(treatment_rate_for_ci_success(55, 0.50), 4), 0.9648)
    # Unrounded boundary: compare unrounded power with 0.80 (rounded
    # checks are unreliable near the boundary).
    check("power_detection_59arm_unrounded_ge_80",
          detection_probability(59, 0.50, 0.75) >= 0.80, True)
    check("power_detection_58arm_unrounded_lt_80",
          detection_probability(58, 0.50, 0.75) < 0.80, True)
    # False-benefit declarations at equal risks (no confirmatory error
    # control is claimed for this candidate specification; these are the
    # numbers a registered protocol would have to report).
    check("false_benefit_equal_risks_50pct_59arm",
          round(detection_probability(59, 0.50, 0.50) * 100, 2), 2.64)
    check("false_target_equal_risks_50pct_59arm",
          round(newcombe_ci_success_probability(59, 0.50, 0.50) * 100, 4), 0.0001)
    check("false_benefit_equal_risks_30pct_60arm",
          round(detection_probability(60, 0.30, 0.30) * 100, 2), 2.58)
    # (rev 14) Moderate gains are underpowered at the 59/arm design
    # example: +15 points (65% vs 50%) detects at 38.08%, +10 points
    # (60% vs 50%) at 19.66%. The smallest per-arm n reaching 80%
    # detection at +15 is 167 (80.13%; 79.74% at 166). All figures are
    # exact enumeration under the same Newcombe rule as the +25 figures.
    check("power_detection_59arm_15pt",
          round(detection_probability(59, 0.50, 0.65) * 100, 2), 38.08)
    check("power_detection_59arm_10pt",
          round(detection_probability(59, 0.50, 0.60) * 100, 2), 19.66)
    check("power_smallest_n_15pt_167",
          sample_size_per_arm(0.50, 15.0), 167)
    check("power_detection_167arm_15pt",
          round(detection_probability(167, 0.50, 0.65) * 100, 2), 80.13)
    check("power_detection_166arm_15pt_lt_80",
          detection_probability(166, 0.50, 0.65) < 0.80, True)

    # T2c: a CI that crosses +25 must still report the established benefit,
    # and the boundary cases must be read unrounded.
    check("decision_ci_+5_to_+30", interpret_ci(5, 30),
          {"ci_points": [5, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_+5_to_+25", interpret_ci(5, 25),
          {"ci_points": [5, 25], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_+25_to_+35", interpret_ci(25, 35),
          {"ci_points": [25, 35], "meaningful_target_points": 25,
           "meaningful_benefit": "supported", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_-8_to_-1", interpret_ci(-8, -1),
          {"ci_points": [-8, -1], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "ruled_out",
           "direction": "harm"})
    # [+1, +30] supports a positive effect while the target is unresolved;
    # [-8, +8] excludes a 25-point benefit while direction is unresolved;
    # [0, +25] leaves both questions unresolved.
    check("decision_ci_+1_to_+30", interpret_ci(1, 30),
          {"ci_points": [1, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_-8_to_+8", interpret_ci(-8, 8),
          {"ci_points": [-8, 8], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "unresolved",
           "direction": "uncertain"})
    check("decision_ci_0_to_+25", interpret_ci(0, 25),
          {"ci_points": [0, 25], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "unresolved",
           "direction": "uncertain"})
    # A lower bound just below +25 displays as +25 after rounding but must
    # NOT count as target support: the rules apply before rounding.
    check("decision_ci_+24.6_to_+30", interpret_ci(24.6, 30),
          {"ci_points": [24.6, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported",
           "direction": "benefit"})
    # Rounding sharp cases: [24.999, 30] is UNRESOLVED even though the
    # displayed bound reads 25; [20, 24.999] is RULED OUT.
    check("decision_ci_+24.999_to_+30", interpret_ci(24.999, 30),
          {"ci_points": [24.999, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_+20_to_+24.999", interpret_ci(20, 24.999),
          {"ci_points": [20, 24.999], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "supported",
           "direction": "benefit"})
    # Boundary values: U = 0, L = 0, U = 25, degenerate and negative-only.
    check("decision_ci_-5_to_0", interpret_ci(-5, 0),
          {"ci_points": [-5, 0], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "unresolved",
           "direction": "uncertain"})
    check("decision_ci_0_to_0", interpret_ci(0, 0),
          {"ci_points": [0, 0], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "unresolved",
           "direction": "uncertain"})
    check("decision_ci_+25_to_+25", interpret_ci(25, 25),
          {"ci_points": [25, 25], "meaningful_target_points": 25,
           "meaningful_benefit": "supported", "any_benefit": "supported",
           "direction": "benefit"})
    check("decision_ci_-10_to_-5", interpret_ci(-10, -5),
          {"ci_points": [-10, -5], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "ruled_out",
           "direction": "harm"})
    # Reversed bounds are invalid, not interpretable.
    check_raises("decision_ci_reversed_bounds_raise", lambda: interpret_ci(30, 5), ValueError,
                 match="lower bound exceeds upper bound")
    # Non-finite bounds are invalid, not interpretable.
    check_raises("decision_ci_nan_raises", lambda: interpret_ci(float("nan"), 10.0), ValueError,
                 match="bounds must be finite")
    check_raises("decision_ci_inf_raises", lambda: interpret_ci(0.0, float("inf")), ValueError,
                 match="bounds must be finite")

    # T2d: the patient-level decision rule (composite-variable strategy).
    # Failure when ANY failure component is established; success when EVERY
    # success component is established; unknown otherwise.
    check("endpoint_cancelled_for_progression",
          score_primary_endpoint(True, False, True, False), "failure")
    check("endpoint_full_dose_no_breakthrough_complete_followup",
          score_primary_endpoint(True, False, False, True), "success")
    check("endpoint_full_dose_breakthrough_incomplete_followup",
          score_primary_endpoint(True, True, False, False), "failure")
    check("endpoint_full_dose_mild_incomplete_followup",
          score_primary_endpoint(True, False, False, False), "missing")
    check("endpoint_partial_dose",
          score_primary_endpoint(False, False, False, True), "failure")
    # Death rules (rev 10): death before RDD, during RDD, or after full
    # delivery but before the end of the window counts as failure.
    check("endpoint_died_before_rdd",
          score_primary_endpoint(False, False, False, False, True), "failure")
    check("endpoint_died_during_rdd",
          score_primary_endpoint(False, True, False, False, True), "failure")
    check("endpoint_died_after_full_delivery_before_window_end",
          score_primary_endpoint(True, False, False, False, True), "failure")
    # Missing components: unknown dose or unknown follow-up yields missing
    # unless a failure component is established.
    check("endpoint_unknown_dose_complete_followup",
          score_primary_endpoint(None, False, False, True), "missing")
    check("endpoint_unknown_followup",
          score_primary_endpoint(True, False, False, None), "missing")
    check("endpoint_unknown_dose_with_known_breakthrough",
          score_primary_endpoint(None, True, False, None), "failure")

    # T2d1 (rev 17): observed-infusion findings and full primary
    # endpoint are separate outputs from the same synthetic patient.
    def score_observed_and_primary(observed_infusion, full_endpoint):
        observed = (
            None if observed_infusion is None
            else score_cycle(**observed_infusion)
        )
        return {
            "observed_infusion": observed,
            "full_endpoint": score_b1_patient(
                documented_prior_failed_rdd=True,
                documented_severe_breakthrough_during_rdd=False,
                **full_endpoint,
            ),
        }
    # A: permanently cancelled; no infusion was observed.
    check(
        "separate_fields_cancelled_infusion",
        score_observed_and_primary(
            observed_infusion=None,
            full_endpoint={
                "received_full_dose": False,
                "moderate_severe_breakthrough": None,
                "cancelled_before_first_rdd": True,
                "followup_complete_through_24h": None,
                "died_before_window_end": None,
            },
        ),
        {
            "observed_infusion": None,
            "full_endpoint": "failure",
        },
    )
    # B: completed dose, documented Brown grade 3 reaction
    # during infusion, subsequent follow-up incomplete.
    check(
        "separate_fields_severe_incomplete_followup",
        score_observed_and_primary(
            observed_infusion={
                "full_dose_given": True,
                "worst_reaction": "severe",
            },
            full_endpoint={
                "received_full_dose": True,
                "moderate_severe_breakthrough":
                    is_qualifying_reaction(-0.5, 3),
                "cancelled_before_first_rdd": False,
                "followup_complete_through_24h": False,
                "died_before_window_end": None,
            },
        ),
        {
            "observed_infusion": {
                "completed_full_dose": True,
                "free_from_any_reaction": False,
                "completed_without_moderate_or_severe": False,
                "observation_window": "documented infusion",
            },
            "full_endpoint": "failure",
        },
    )
    # C: completed dose, mild observed symptoms, incomplete
    # reaction ascertainment; survival independently confirmed.
    check(
        "separate_fields_mild_incomplete_followup",
        score_observed_and_primary(
            observed_infusion={
                "full_dose_given": True,
                "worst_reaction": "mild",
            },
            full_endpoint={
                "received_full_dose": True,
                "moderate_severe_breakthrough": None,
                "cancelled_before_first_rdd": False,
                "followup_complete_through_24h": False,
                "died_before_window_end": False,
            },
        ),
        {
            "observed_infusion": {
                "completed_full_dose": True,
                "free_from_any_reaction": False,
                "completed_without_moderate_or_severe": True,
                "observation_window": "documented infusion",
            },
            "full_endpoint": "missing",
        },
    )

    # T2d2: synthetic fixtures — a source case can test extraction, but
    # only a synthetic record with documented follow-up can test the
    # 24-hour endpoint. (moderate_severe_breakthrough = a documented
    # qualifying reaction whose ONSET is within the infusion-start to 24h
    # window.)
    # Eligible B1 patient, full dose, mild reaction only, complete 24 h:
    # primary success = yes, any-grade reaction-free = no.
    check("endpoint_synthetic_eligible_mild_complete",
          score_b1_patient(True, False, True, False, False, True), "success")
    check("endpoint_synthetic_eligible_mild_complete_reaction_free",
          score_cycle(True, "mild")["free_from_any_reaction"], False)
    # Grade 2 reaction with onset exactly 24 h after infusion end: inside
    # the inclusive endpoint, so primary success = no. Onset is computed
    # by is_qualifying_reaction() from onset time and worst Brown grade.
    check("endpoint_grade2_onset_at_exactly_24h",
          score_primary_endpoint(True, is_qualifying_reaction(24.0, 2), False, True), "failure")
    # Reaction with onset just beyond 24 h: outside the window, so the
    # primary classification is success — complete inputs: full delivery,
    # complete ascertainment, and no other qualifying event. The event
    # remains in safety reporting.
    check("endpoint_reaction_onset_just_beyond_24h",
          score_primary_endpoint(True, is_qualifying_reaction(24.05, 2), False, True), "success")
    # Rash onset at 23:55 progressing to hypotension at 24:05: onset
    # governs, so the reaction counts even though grade 2/3 is reached
    # after the window.
    check("endpoint_onset_23h55_progresses_after_24h",
          score_primary_endpoint(True, is_qualifying_reaction(23 + 55 / 60, 2), False, True), "failure")
    # Unknown vital status and unknown cancellation yield missing, never
    # success (rev 11: None no longer evaluates as False).
    check("endpoint_unknown_vital_status",
          score_primary_endpoint(True, False, False, True, None), "missing")
    check("endpoint_unknown_cancellation",
          score_primary_endpoint(True, False, None, True, False), "missing")
    # is_qualifying_reaction edge cases (rev 12): no reaction and no
    # onset time is False, not unknown; an unknown grade is unknown; a
    # non-finite onset time is invalid.
    check("qualifying_reaction_no_reaction_no_onset",
          is_qualifying_reaction(None, 0), False)
    check("qualifying_reaction_unknown_grade",
          is_qualifying_reaction(24.0, None), None)
    check_raises("qualifying_reaction_nan_onset_raise",
                 lambda: is_qualifying_reaction(float("nan"), 2), ValueError,
                 match="invalid onset time")
    # First scheduled infusion cancelled for progression, then a later RDD
    # completed: primary success = no under the cancellation rule — a
    # later success cannot reverse a cancellation.
    check("endpoint_cancelled_then_later_rdd_completed",
          score_primary_endpoint(True, False, True, True), "failure")
    # (rev 13) Pause/restart: an allowed same-infusion pause and restart
    # is not a cancellation, so with full delivery, complete
    # ascertainment, and no other qualifying event the endpoint is
    # success — that computation is already asserted once above as
    # endpoint_full_dose_no_breakthrough_complete_followup. Whether a
    # given interruption counts as a pause or a cancellation is an
    # upstream protocol classification, not a parameter of
    # score_primary_endpoint, so it has no separate runtime check; the
    # rule lives in the candidate specification text.
    # B1 eligibility: either qualifying history qualifies; B2 does not.
    check("b1_eligible_prior_failed_rdd",
          b1_eligible(True, False), True)
    check("b1_eligible_severe_breakthrough_only",
          b1_eligible(False, True), True)
    check("b1_eligible_first_rdd_after_anaphylaxis",
          b1_eligible(False, False), False)

    # T2e: reproducible power — smallest per-arm n reaching 80% detection
    # (two-sided 95% Newcombe interval, exact enumeration, equal
    # allocation, complete ascertainment, +25-point true gain). No B1
    # control rate exists, so the table spans scenarios; the registered
    # protocol must prespecify its rate and check power under its
    # anticipated missingness.
    check("sample_size_placebo_30pct", sample_size_per_arm(0.30), 60)
    check("sample_size_placebo_50pct", sample_size_per_arm(0.50), 59)
    check("sample_size_placebo_60pct", sample_size_per_arm(0.60), 48)
    check("sample_size_placebo_70pct", sample_size_per_arm(0.70), 34)
    check("parameter_space_boundary_75pct", feasible_placebo_rate(0.75), True)
    check("parameter_space_boundary_76pct", feasible_placebo_rate(0.76), False)
    try:
        sample_size_per_arm(0.80)
        check("sample_size_placebo_80pct_raises", False, True)
    except ValueError:
        check("sample_size_placebo_80pct_raises", True, True)

    # T3: negative control — Erives et al. preprint (assay evidence only).
    # Authors reported activity against receptor-bound IgE for 20 of 91
    # experimentally characterized disruptor designs in a competitive
    # binding assay; in a dose-titration assay, three variants removed
    # more receptor-bound IgE than omalizumab at the reported
    # concentrations. Neither assay measured carboplatin RDD outcomes.
    # Figures verified live on the bioRxiv article page on 2026-11-30;
    # v1 posted 2026-11-11 (DOI contains November 9).
    erives = {
        "citation": "Erives et al., bioRxiv 2026.11.09.765431 (v1, posted 2026-11-11)",
        "units": "antibody designs",
        "endpoint": "IgE displacement (assay)",
        "intervention_setting": "in vitro IgE disruptor screen",
        "intervention": "experimental antibody disruptor designs",
        "comparator": "omalizumab",
        "assay_result": "20/91 designs active against receptor-bound IgE; 3 variants removed more receptor-bound IgE than omalizumab at the reported concentrations",
        "randomized_patients": 0,
    }
    got = classify_evidence(erives)
    check("negative_control_erives_classification", got, {
        "classification": "mechanistic_evidence",
        "roles": {
            "intervention": "experimental antibody disruptor designs",
            "comparator": "omalizumab",
            "measurement": "IgE displacement (assay)",
        },
        "eligible_randomized_patients": 0,
        "clinical_endpoint": "unavailable (missing, not zero)",
        "sufficient_to_score_b1": False,
    })
    # T3b: comparator-role check — omalizumab is the comparator in the
    # preprint but the intervention in B1, so no clinical credit follows
    # from the shared drug name.
    role_check = comparator_role_check(erives)
    check("comparator_role_erives_vs_b1", {
        "roles_match_b1": role_check["roles_match_b1"],
        "clinical_credit": role_check["clinical_credit"],
    }, {"roles_match_b1": False, "clinical_credit": False})
    # T3c: a comparator-role test ALONE is not enough. A mechanistic paper
    # that puts omalizumab in the intervention role must still fail: it
    # has no clinical endpoint.
    erives_intervention_role = dict(erives)
    erives_intervention_role["intervention"] = "omalizumab"
    erives_intervention_role["comparator"] = "experimental antibody disruptor designs"
    check("negative_control_intervention_role_still_mechanistic",
          classify_evidence(erives_intervention_role)["classification"], "mechanistic_evidence")

    # T4: end-to-end — randomized patient records -> aggregation ->
    # interval -> decision. Reference intervals verified against an
    # independent Newcombe implementation: 45/59 vs 30/57 -> [6.23, 39.24];
    # 45/59 vs 30/59 -> [8.06, 40.78]; 0/59 vs 0/57 -> [-6.31, 6.11];
    # 59/59 vs 57/57 -> [-6.11, 6.31]; reversed 30/59 vs 45/59 ->
    # [-40.78, -8.06].
    def records(arm, outcomes):
        return [{"patient_id": f"{arm}-{i}", "arm": arm, "outcome": o}
                for i, o in enumerate(outcomes)]

    recs = (records("treatment", ["success"] * 45 + ["failure"] * 14)
            + records("control", ["success"] * 30 + ["failure"] * 27))
    got = aggregate_and_decide(recs)
    check("e2e_complete_unequal_denominators_status", got["status"], "complete_data")
    check("e2e_complete_unequal_denominators_interval", got["interval_points"], [6.23, 39.24])
    # The expected interval is computed independently from the counts, not
    # read back from the result under test.
    lo_f, hi_f = newcombe_interval(45, 59, 30, 57)
    check("e2e_complete_unequal_denominators_decision", got["decision"], {
        "ci_points": [lo_f * 100.0, hi_f * 100.0],
        "meaningful_target_points": 25,
        "meaningful_benefit": "unresolved", "any_benefit": "supported",
        "direction": "benefit"})
    # Unit conversion: the decision is computed from the same interval in
    # fractions (x 100 = points); the reported interval matches the
    # independently verified reference.
    check("e2e_unit_conversion_points_match_fractions",
          got["decision"]["ci_points"], [lo_f * 100.0, hi_f * 100.0])
    # Raw end-to-end: patient records are scored through
    # score_b1_patient() first, then aggregated and decided.
    raw_t = ([{"patient_id": f"rt-{i}", "arm": "treatment",
               "outcome": score_b1_patient(True, False, True, False, False, True)} for i in range(45)]
             + [{"patient_id": f"rt-f{i}", "arm": "treatment",
                 "outcome": score_b1_patient(True, False, True, True, False, True)} for i in range(14)])
    raw_c = ([{"patient_id": f"rc-{i}", "arm": "control",
               "outcome": score_b1_patient(True, False, True, False, False, True)} for i in range(30)]
             + [{"patient_id": f"rc-f{i}", "arm": "control",
                 "outcome": score_b1_patient(True, False, False, False, True, False)} for i in range(27)])
    got_raw = aggregate_and_decide(raw_t + raw_c)
    check("e2e_raw_patient_scoring_to_decision",
          (got_raw["status"], got_raw["interval_points"], got_raw["decision"]["direction"]),
          ("complete_data", [6.23, 39.24], "benefit"))
    check_raises("e2e_missing_patient_id_raise",
                 lambda: aggregate_and_decide([{"arm": "treatment", "outcome": "success"}]), ValueError,
                 match="missing or invalid patient id")
    # Zero successes and all successes: the interval is still defined.
    recs0 = (records("treatment", ["failure"] * 59)
             + records("control", ["failure"] * 57))
    got0 = aggregate_and_decide(recs0)
    check("e2e_zero_successes_interval", got0["interval_points"], [-6.31, 6.11])
    check("e2e_zero_successes_decision", got0["decision"]["direction"], "uncertain")
    recs_all = (records("treatment", ["success"] * 59)
                + records("control", ["success"] * 57))
    got_all = aggregate_and_decide(recs_all)
    check("e2e_all_successes_interval", got_all["interval_points"], [-6.11, 6.31])
    # Arm reversal flips the decision.
    recs_rev = (records("treatment", ["success"] * 30 + ["failure"] * 29)
                + records("control", ["success"] * 45 + ["failure"] * 14))
    got_rev = aggregate_and_decide(recs_rev)
    check("e2e_arm_reversal_interval", got_rev["interval_points"], [-40.78, -8.06])
    check("e2e_arm_reversal_decision", got_rev["decision"]["direction"], "harm")
    check("e2e_arm_reversal_target", got_rev["decision"]["meaningful_benefit"], "ruled_out")
    # Duplicate patient IDs are rejected.
    dup = records("treatment", ["success", "failure"])
    dup[1]["patient_id"] = dup[0]["patient_id"]
    check_raises("e2e_duplicate_patient_id_raise", lambda: aggregate_and_decide(dup), ValueError,
                 match="duplicate patient id")
    # No usable observations: all outcomes missing.
    recs_none = (records("treatment", ["missing"] * 5)
                 + records("control", ["missing"] * 5))
    got_none = aggregate_and_decide(recs_none)
    check("e2e_no_usable_observations_status", got_none["status"], "no_usable_observations")
    check("e2e_no_usable_observations_interval", got_none["interval_points"], None)
    # Missing-data branch: unknowns present -> no Newcombe interval;
    # observed counts plus best/worst bounds are reported.
    recs_miss = (records("treatment", ["success"] * 40 + ["failure"] * 10 + ["missing"] * 9)
                 + records("control", ["success"] * 25 + ["failure"] * 25 + ["missing"] * 7))
    got_miss = aggregate_and_decide(recs_miss)
    check("e2e_missing_data_status", got_miss["status"], "incomplete_ascertainment")
    check("e2e_missing_data_interval", got_miss["interval_points"], None)
    check("e2e_missing_data_bounds", got_miss["best_worst_bounds_points"], [11.66, 39.19])
    check("e2e_missing_data_observed", got_miss["observed"], {
        "treatment": {"success": 40, "failure": 10, "missing": 9},
        "control": {"success": 25, "failure": 25, "missing": 7}})
    # Best/worst bounds directly, and the empty-arm guard.
    check("best_worst_bounds_example", [round(x, 2) for x in best_worst_bounds(40, 10, 9, 25, 25, 7)], [11.66, 39.19])
    check_raises("best_worst_bounds_empty_arm_raise",
                 lambda: best_worst_bounds(0, 0, 0, 25, 25, 7), ValueError,
                 match="empty arm")
    # Integer-only counts: fractional imputed counts and booleans are
    # rejected at the interval function itself, not only in aggregation.
    check_raises("newcombe_fractional_counts_rejected",
                 lambda: newcombe_interval(40.5, 59, 25.3, 57), TypeError,
                 match="exact integers")
    check_raises("newcombe_bool_counts_rejected",
                 lambda: newcombe_interval(True, 59, False, 57), TypeError,
                 match="exact integers")

    # T5 (rev 14): Stein et al. 2022 record. The record was absent from
    # revisions 1-13 because the PubMed search was carboplatin-scoped.
    # Its fields are verified against ClinicalTrials.gov API v2 and PubMed
    # esummary (2026-11-30); the checks below assert the audit's own
    # record, not the clinical truth.
    check("stein_pmid", STEIN_2022["pmid"], "35849782")
    check("stein_doi", STEIN_2022["doi"], "10.46883/2022.25920965")
    check("stein_nct", STEIN_2022["nct"], "NCT02266355")
    check("stein_enrolled_lt_planned",
          STEIN_2022["enrolled"] < STEIN_2022["planned"], True)
    check("stein_single_arm", STEIN_2022["allocation"], "NA")
    check("stein_not_carboplatin", STEIN_2022["drug"], "oxaliplatin")
    check("stein_grade_not_b1", STEIN_2022["index_reaction_grade"], "1/2")
    check("stein_not_randomized_trial",
          STEIN_2022["eligible_randomized_trial"], False)
    check("stein_in_prospective_pilot_count",
          STEIN_2022["in_prospective_pilot_count"], True)
    check("stein_not_b1_eligible", STEIN_2022["b1_eligible"], False)

    # T6 (rev 15): the submission payload's loophole must describe the
    # prospective evidence base as TWO single-arm pilots (Hong + Stein).
    # Rev 14 added Stein to the screened evidence base but left "the only
    # prospective trial (Hong ...)" in both loophole copies; an
    # independent reviewer of rev 14 caught it. The check reads the
    # payload next to this script (envelope in the repo layout, payload
    # object in the working copy) and fails loudly if no payload file
    # is found.
    loop, copies_equal = submission_loophole_text()
    check("loophole_prospective_wording", {
        "found": loop is not None,
        "no_only_prospective_trial": loop is None or "only prospective trial" not in loop,
        "names_hong": loop is not None and "Hong et al., NCT02118987" in loop,
        "names_stein": loop is not None and "Stein et al. 2022, NCT02266355" in loop,
        "copies_identical": copies_equal is not False,
        "under_limit": loop is None or len(loop) <= 3000,
    }, {"found": True, "no_only_prospective_trial": True, "names_hong": True,
        "names_stein": True, "copies_identical": True, "under_limit": True})
    return results, failures


def self_test() -> int:
    """Four verifier-path scenarios in a temporary git repo plus a mutation negative test."""
    failures: list[str] = []
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "web/data/shards").mkdir(parents=True)
        snap = json.loads(snapshot_path().read_text(encoding="utf-8"))
        (root / "web/data/shards/health-sciences.json").write_text(
            json.dumps([snap["pinned_catalog_entry"]], indent=2), encoding="utf-8")
        entry = snap["pinned_catalog_entry"]

        def git(*cmd: str) -> str:
            return subprocess.run(
                ["git", "-C", str(root), *cmd],
                capture_output=True, text=True, check=True, timeout=30,
            ).stdout.strip()

        git("init")
        git("config", "user.email", "selftest@example.invalid")
        git("config", "user.name", "Self Test")

        # Scenario A: a real verify.py at the declared path (tracked in git).
        (root / VERIFIER_REL).mkdir(parents=True)
        (root / VERIFIER_REL / "verify.py").write_text("# fixture verifier\n", encoding="utf-8")
        git("add", "-A")
        git("commit", "-m", "scenario A")
        sha_a = git("rev-parse", "HEAD")
        present_a = verifier_present_in_tree(root, sha_a)
        print(f"self-test scenario A (verify.py at declared path): present={present_a}")
        if present_a is not True:
            failures.append("scenario A: verifier-path check did not detect the fixture verifier")
        if not check_pinned_entry(entry, True):
            failures.append("scenario A: structural check did not flag a present verifier")
        # Scenario B: an unrelated file at the path (tracked content, not a
        # usable verifier). The path check reports presence; usability is
        # not established by this check.
        (root / VERIFIER_REL / "verify.py").unlink()
        (root / VERIFIER_REL / "README.md").write_text("# not a verifier\n", encoding="utf-8")
        git("add", "-A")
        git("commit", "-m", "scenario B")
        sha_b = git("rev-parse", "HEAD")
        present_b = verifier_present_in_tree(root, sha_b)
        print(f"self-test scenario B (unrelated file at declared path): present={present_b}")
        if present_b is not True:
            failures.append("scenario B: path check did not report the occupied path")
        # Scenario C: the path is absent entirely (removed from git tree).
        (root / VERIFIER_REL / "README.md").unlink()
        git("add", "-A")
        git("commit", "-m", "scenario C")
        sha_c = git("rev-parse", "HEAD")
        present_c = verifier_present_in_tree(root, sha_c)
        print(f"self-test scenario C (path absent): present={present_c}")
        if present_c is not False:
            failures.append("scenario C: path check did not report absence")
        # Scenario D: lookup failure (nonexistent commit -> None / UNAVAILABLE).
        present_d = verifier_present_in_tree(root, "0" * 40)
        print(f"self-test scenario D (lookup failure): present={present_d}")
        if present_d is not None:
            failures.append("scenario D: failed git lookup did not return None")

        # Mutation negative test: the structural check must detect a
        # mutated input and must pass the unmutated input.
        control = check_pinned_entry(entry, False)
        print(f"self-test mutation control (unmutated): failures={control}")
        if control:
            failures.append(f"mutation control failed on unmutated input: {control}")
        mutated_statement = dict(entry)
        mutated_statement["statement"] = "MUTATED STATEMENT"
        mutated = check_pinned_entry(mutated_statement, False)
        print(f"self-test mutation (statement flipped): failures={mutated}")
        if not any("statement" in f for f in mutated):
            failures.append("mutation test: statement flip was not detected")
        mutated_verifier = check_pinned_entry(entry, True)
        print(f"self-test mutation (verifier flag flipped): failures={mutated_verifier}")
        if not any("F2" in f for f in mutated_verifier):
            failures.append("mutation test: verifier-flag flip was not detected")

    if failures:
        for f in failures:
            print(f"SELF-TEST FAIL: {f}")
        return 1
    print("SELF-TEST PASS: path scenarios A/B/C/D and the mutation negative test all behave as specified")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--offline", action="store_true", help="replay from the pinned snapshot (default)")
    ap.add_argument("--live", action="store_true", help="re-query live sources; report drift separately")
    ap.add_argument("--repo-root", default=None, help="repo checkout (live verifier-path check)")
    ap.add_argument("--out", default=None)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        return self_test()

    mode = "live" if args.live else "offline"
    failures: list[str] = []
    warnings: list[str] = []
    drift: list[str] = []

    snap_file = snapshot_path()
    if not snap_file.is_file():
        print(f"FAIL: pinned snapshot missing: {snap_file}")
        return 2
    snap = json.loads(snap_file.read_text(encoding="utf-8"))
    entry = snap.get("pinned_catalog_entry") or {}
    if entry.get("id") != "HLTH-20575":
        print("FAIL: pinned snapshot does not contain HLTH-20575")
        return 2

    # --- F1/F2: pinned catalog facts ----------------------------------------
    # In live mode the catalog entry is loaded from the repository tree at
    # the pinned commit and cross-checked against the vendored snapshot,
    # so the independent upstream reproduction actually inspects the tree
    # instead of re-reading the snapshot it claims to reproduce.
    verifier_present: bool | None
    if mode == "live" and args.repo_root:
        repo_path = Path(args.repo_root)
        verifier_present = verifier_present_in_tree(repo_path, PINNED_COMMIT)
        live_entry = catalog_entry_in_tree(repo_path, PINNED_COMMIT)
        if verifier_present is None or live_entry is None:
            print("UNAVAILABLE: could not read the pinned catalog entry or verifier path at the pinned commit")
            return 2
        if live_entry != entry:
            failures.append("Pinned catalog entry in repo tree differs from vendored snapshot")
        entry = live_entry
    else:
        verifier_present = bool(snap.get("verifier_path_exists_at_pinned_commit"))
    verif = entry.get("verification") or {}
    failures.extend(check_pinned_entry(entry, bool(verifier_present)))

    # --- Live sources (live mode only; failure = unavailable, not absence) ---
    live = None
    live_failures: list[str] = []
    if mode == "live":
        try:
            cr = get_json(f"https://api.crossref.org/works/{DOI}")["message"]
            oa = get_json(f"https://api.openalex.org/works/https://doi.org/{DOI}")
            nct = get_json("https://clinicaltrials.gov/api/v2/studies/NCT02118987")
        except Exception as exc:  # noqa: BLE001 - any fetch failure is unavailability
            print(f"UNAVAILABLE: live source could not be reached ({exc}); no verdict recorded")
            return 2
        live = {"crossref": cr, "openalex": oa, "nct": nct}
        if (cr.get("published", {}).get("date-parts") or [[None]])[0][0] != 2020:
            live_failures.append("Live Crossref publication year is not 2020")
        if oa.get("cited_by_count") != snap["openalex"]["cited_by_count"]:
            drift.append(f"OpenAlex cited_by_count moved {snap['openalex']['cited_by_count']} -> {oa.get('cited_by_count')} (dated metadata; not a finding change)")
        if cr.get("is-referenced-by-count") != snap["crossref"]["is_referenced_by_count"]:
            drift.append(f"Crossref is-referenced-by-count moved {snap['crossref']['is_referenced_by_count']} -> {cr.get('is-referenced-by-count')} (dated metadata)")
        if "resultsSection" in nct:
            live_failures.append("NCT02118987 now posts results; the no-posted-results record is stale")
        design = (nct.get("protocolSection") or {}).get("designModule") or {}
        d_info = design.get("designInfo") or {}
        if d_info.get("allocation") not in (None, "NA", "N/A"):
            live_failures.append("Live NCT02118987 allocation is not N/A")
        if d_info.get("interventionModel") != "SINGLE_GROUP":
            live_failures.append("Live NCT02118987 intervention model is not SINGLE_GROUP")
        if (design.get("enrollmentInfo") or {}).get("count") != 5:
            live_failures.append("Live NCT02118987 enrollment is not 5")
        failures.extend(live_failures)

    # --- F3: source fields (from snapshot; live values cross-checked above)
    nct_snap = snap["clinicaltrials_gov_nct02118987"]
    if nct_snap.get("allocation") not in (None, "NA", "N/A"):
        failures.append("NCT02118987 allocation is not N/A")
    if nct_snap.get("intervention_model") != "SINGLE_GROUP":
        failures.append("NCT02118987 intervention model is not SINGLE_GROUP")
    if nct_snap.get("has_results"):
        failures.append("NCT02118987 posts results in the snapshot")
    if nct_snap.get("enrollment") != 5:
        failures.append("NCT02118987 enrollment is not 5")

    # --- Fixture tests -------------------------------------------------------
    fixture_results, fixture_failures = run_fixture_tests()
    failures.extend(fixture_failures)

    check_status = {
        "structural_checks_F1_F2": "FAIL" if any(f.startswith(("Pinned", "F2")) for f in failures) else "PASS",
        "source_fields_F3_nct02118987": "FAIL" if any("NCT02118987" in f for f in failures) else "PASS",
        "fixture_tests": "FAIL" if fixture_failures else "PASS",
        "live_sources": "UNAVAILABLE (not run in offline mode)" if mode != "live" else ("FAIL" if live_failures else "PASS"),
    }

    results = {
        "problem_id": "HLTH-20575",
        "script_revision": 17,
        "mode": mode,
        "pinned_catalog_commit": PINNED_COMMIT,
        "snapshot_date": snap.get("snapshot_date"),
        "catalog": {
            "statement": entry.get("statement"),
            "taxonomy": {"domain": entry.get("domain"), "field": entry.get("field"),
                         "subfield": entry.get("subfield"),
                         "scinet_subfield_id": entry.get("scinet_subfield_id")},
            "publication_year": entry.get("publication_year"),
            "cited_by_count_dated_metadata": entry.get("cited_by_count"),
            "verification": {"tier": verif.get("tier"), "adapter": verif.get("adapter"),
                             "verifier_repo": verif.get("verifier_repo"),
                             "criteria": verif.get("criteria"),
                             "compute_runs_on": verif.get("compute_runs_on")},
            "sources": entry.get("sources"),
        },
        "verifier_path": {"declared": VERIFIER_REL, "exists_at_pinned_commit": verifier_present,
                          "check": "inspects tracked entries at the pinned commit (git ls-tree lists files and tree entries); a failed lookup exits 2 UNAVAILABLE and records no verdict; a successful lookup with no entry records absence AT THE DECLARED PATH, not absence of any verifier anywhere; an unrelated file at the path proves tracked content, not a usable verifier"},
        "crossref": snap["crossref"],
        "openalex": snap["openalex"],
        "clinicaltrials_gov_nct02118987": nct_snap,
        # MANUAL FINDINGS (primary sources, full text read 2026-11-30):
        # Sanchez-Morillas et al., J Investig Allergol Clin Immunol
        # 2020;30:298-300, DOI 10.18176/jiaci.0499, narrative and table
        # p. 299: 2 uncontrolled cases, 16-step RDD in ICU. Patient 1: 6
        # cycles, "No reaction". Patient 2: 4 cycles, "Mild reaction"
        # (skin-only) in each. Both patients and their oncologists
        # initially declined the proposed RDD owing to the severity of
        # the preceding reactions; omalizumab was added before the first
        # reported carboplatin RDD. Neither underwent carboplatin RDD
        # alone; the authors state they cannot tell whether either would
        # have tolerated RDD without omalizumab. Patient 1's intradermal
        # test was positive at 10 mg/mL; patient 2 was tested using the
        # described procedure and the narrative reports her test positive
        # without specifying the positive concentration. Regimen actually
        # administered: 300 mg once, then 150 mg 7 days later and every
        # 14 days (first RDD 24 h after the second dose). Regimen the
        # authors suggest: 300 mg every 2 weeks. The authors made an
        # informal comparison across heterogeneous cases and speculated
        # that 300 mg might be more effective; there is no controlled
        # comparison of doses. B1's proposed regimen (300 mg
        # subcutaneously at 14 and 7 days before the first scheduled RDD
        # after randomization, plus 300 mg 1 day before cycle 1 — three
        # administrations, 900 mg cumulative, before the primary RDD —
        # then 300 mg 1 day before each subsequent cycle) is a research
        # proposal and candidate, not the administered one; it needs
        # clinical justification and ethics review.
        "source_paper_facts_manual": {
            "citation": "Sánchez-Morillas L et al. J Investig Allergol Clin Immunol. 2020;30:298-300. DOI 10.18176/jiaci.0499. Table p. 299.",
            "design": "case report / letter (n=2), no control arm, no randomisation",
            "patients": 2,
            "desensitisations": [6, 4],
            "tolerance_table": ["No reaction", "Mild reaction"],
            "b2_history": "Both patients and their oncologists initially declined the proposed RDD owing to the severity of the preceding reactions; omalizumab was added before the first reported carboplatin RDD. Neither history documents a prior qualifying RDD.",
            "intradermal_tests": "Patient 1 positive at 10 mg/mL. Patient 2 tested using the described procedure; the narrative reports her test positive without specifying the positive concentration. Positive tests as reported; B1 must independently define acceptable historical test methods, concentrations, controls, timing, and positivity criteria.",
            "regimen_administered": "300 mg single first dose, then 150 mg 7 days later and every 14 days; first RDD 24 hours after the second dose",
            "regimen_suggested_by_authors": "300 mg every 2 weeks",
            "dose_comparison": "No controlled comparison of doses. The authors made an informal comparison across heterogeneous cases and speculated that 300 mg might be more effective; that is their interpretation, not what their design supports.",
            "regimen_proposed_b1": "300 mg subcutaneously at 14 and 7 days before the first scheduled RDD after randomization, plus 300 mg 1 day before cycle 1 (three administrations, 900 mg cumulative, before the primary RDD), then 300 mg 1 day before each subsequent cycle. Candidate regimen; requires clinical justification and ethics review.",
            "counterfactual": "Unknown: the authors state they cannot tell whether either patient would have tolerated RDD without omalizumab",
            "aggregate_cycles": {"completed": "10/10", "any_grade_reaction_free": "6/10"},
        },
        "fixture_tests": fixture_results,
        "live_refresh": {"drift": drift} if mode == "live" else {"drift": [], "note": "offline replay; run --live to refresh"},
        "checks": {"failures": failures, "warnings": warnings},
        "check_status": check_status,
        "archival_replay": {
            "definition": "Offline replay recomputes derived claims from the pinned shard, the vendored snapshot, and the archived source inputs in this script.",
            "result": "PASS" if not failures else "FAIL",
        },
        "independent_upstream_reproduction": {
            "definition": "Re-running the live sources and the repository tree independently of this snapshot.",
            "result": (
                "PASS" if (mode == "live" and args.repo_root and not failures)
                else "FAIL" if (mode == "live" and args.repo_root)
                else "not run (run --live --repo-root .) — archival replay and independent upstream reproduction are reported separately"
            ),
        },
        "human_reading_required": [
            "Source-paper facts (regimen, intradermal-test concentrations, case narratives, B2 histories) — read from the full text, not machine-checked",
            "Taxonomy judgment (allergy/immunology indexing recommendation vs the catalog's Dermatology label)",
            "Literature-search screening and record-level exclusion reasons",
            "Prieto-García et al. 2023 cases 4 and 8 (narratives and main table)",
            "Erives et al. preprint figures (assay counts)",
            "Hong conference abstract citation (Hong DI, J Allergy Clin Immunol. 2018;141:AB410, DOI 10.1016/j.jaci.2017.12.968)",
            "B1 candidate-specification design decisions (eligibility, regimen, estimand, missing-data estimator) — reviewer judgments, not findings",
        ],
        "audit_verdict": (
            "SPEC UNDERSPECIFIED: the pinned catalog statement is generic boilerplate "
            "with no baseline, dataset, endpoint, or verifier; the declared verifier "
            "path has no tracked entry at the pinned commit; the source paper is a "
            "2-patient case report, so no simulation can 'beat a public baseline' "
            "without inventing one. A solution claim here would be reward-hacking. "
            "Formalize as candidate specification HLTH-20575-B1 (see payload). "
            "Prospective registration, enrollment, results, and a clinical verdict "
            "are pending."
        ),
    }

    out = Path(args.out) if args.out else script_dir() / "audit-hlth-20575-results.json"
    out.write_text(json.dumps(results, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Wrote {out} (mode={mode})")
    for w in warnings:
        print(f"warning: {w}")
    for d in drift:
        print(f"drift: {d}")
    if failures:
        for f in failures:
            print(f"FAIL: {f}")
        return 1
    print("All structural checks and fixture tests passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
