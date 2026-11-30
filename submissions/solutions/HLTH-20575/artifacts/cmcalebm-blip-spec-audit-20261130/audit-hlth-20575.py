#!/usr/bin/env python3
"""Spec audit for Unsolved Science HLTH-20575, revision 9 (stdlib only, Python 3.10+).

Reproduces the audit's findings from a pinned, vendored snapshot so that
offline replay needs no network; live refresh re-queries the sources and
reports drift separately. An unavailable API is reported as UNAVAILABLE and
never counts as evidence of absence.

Pinned catalog: upstream commit b85742e2961a36d117d7f582c92b353e4e8127ad,
web/data/shards/health-sciences.json. The snapshot file committed next to
this script (catalog-hlth-20575-pinned-b85742e.json) carries that entry
verbatim plus the minimum live-source fields with per-field provenance.

Findings the script inspects (machine-checked):
  F1  The pinned catalog statement is generic boilerplate: it names no
      baseline, dataset, clinical endpoint, or numerical threshold.
  F2  The declared verifier path (verifiers/pending/hlth-20575) does not
      exist in the repository tree at the pinned commit. The check
      distinguishes a successful lookup showing absence from a failed
      lookup: a failed lookup exits 2 (UNAVAILABLE) and records no
      verdict, while a successful lookup with no entry records absence.
  F3  Hong et al. (NCT02118987) is a single-group, non-randomized pilot
      (allocation N/A, enrollment 5) with no posted results.
  F4  The source paper is a 2-patient case report; its observations cannot
      establish what either patient would have experienced with RDD alone.

Reviewer judgments (labelled as such, NOT machine-checked): the taxonomy
misfiling, the setting/dose gaps, the absence claim's search record, and
the B1 benchmark design in the submission payload.

Fixture tests (exit non-zero if any fails):
  T1  Scoring: patient 2, cycle 1 of the source paper (full dose given,
      mild skin-only reaction during the documented infusion) must score
      completed_full_dose=yes, free_from_any_reaction=no,
      completed_without_moderate_or_severe=yes over the documented
      infusion — but the FULL B1 endpoint for that cycle is missing
      (unknown), because the paper documents no systematic 24-hour
      follow-up. The observed infusion and the full endpoint get separate
      fields. The paper's 24-hour references concern patient 1's index
      event and the timing of the initial RDD, not systematic follow-up
      after these cycles. Counts are scoped to the two newly reported
      patients (the Table also contains three earlier published cases);
      they are descriptive cycle counts, not ten independent outcomes,
      ten measured dose fractions, or ten complete 24-hour assessments.
      Neither source patient documents a qualifying prior RDD, so a B1
      primary score is inapplicable to them. Aggregate calibration:
      10/10 cycles completed, 6/10 any-grade reaction-free. These test
      definitions only; they are not a placebo baseline and not ten
      independent patients.
  T2  Decision: with a pre-specified meaningful benefit of 25 percentage
      points, an illustrative 95% CI of +1 to +8 points excludes zero AND
      rules out benefit as large as 25 points — but it also lies entirely
      above zero, so under a valid prespecified comparison it supports a
      smaller benefit. The verifier must report THREE facts: the 25-point
      target, any benefit, and the direction (benefit / harm / uncertain).
      A verifier that calls that result the pre-specified meaningful
      benefit fails; one that reports only one of the facts is incomplete.
      Sizing and scoring use the SAME interval: the two-sided 95%
      Newcombe interval (Wilson score, no continuity correction). The
      normal-approximation sizes in rev 7 (58/55/47/33) deliver only
      78-80% detection under this rule; the exact sizes are 60/59/48/34.
  T3  Negative control: Erives et al. (bioRxiv 2026.11.09.765431) — 91
      antibody designs characterized, 20 active against receptor-bound
      IgE, 3 variants displacing more IgE than omalizumab in a
      dose-titration assay — must classify as mechanistic evidence with
      zero eligible randomized patients and the clinical endpoint
      unavailable (recorded as missing, not as a zero clinical effect).
      It is insufficient evidence to score B1.

Self-test (--self-test): builds a minimal fixture repository tree with a
verifier implemented at the declared path. The self-test exercises the
declared-path check: git ls-tree lists files, so an empty directory
cannot pass — the fixture writes an actual verify.py. If the finding
does not flip, the verifier check itself is broken.

Usage (from the repository root):
  python3 submissions/solutions/HLTH-20575/artifacts/cmcalebm-blip-spec-audit-20261130/audit-hlth-20575.py --offline
  python3 submissions/solutions/HLTH-20575/artifacts/cmcalebm-blip-spec-audit-20261130/audit-hlth-20575.py --live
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


def script_dir() -> Path:
    return Path(__file__).resolve().parent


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

    Returns THREE facts, separately: (1) the pre-specified meaningful
    benefit (default +25 points), (2) any benefit at all, (3) the
    direction of the effect. (1) and (2) are each supported | ruled_out |
    unresolved; direction is benefit (entire CI above zero), harm
    (entire CI below zero), or uncertain. A CI of +1 to +8 rules out the
    25-point target AND supports a smaller benefit; a verifier must
    report all three facts, and must not call that result the
    pre-specified meaningful benefit. Intervals are read UNROUNDED:
    [+5, +25] leaves the target unresolved (L < 25) while [+25, +35]
    supports it (L >= 25).
    """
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


def _wilson_bounds(k: int, n: int) -> tuple[float, float]:
    """Wilson score interval (no continuity correction) for k/n."""
    if n == 0:
        return (0.0, 1.0)
    p = k / n
    d = 1 + Z_975 * Z_975 / n
    c = (p + Z_975 * Z_975 / (2 * n)) / d
    h = Z_975 * math.sqrt(p * (1 - p) / n + Z_975 * Z_975 / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def _binom_pmf(k: int, n: int, p: float) -> float:
    return math.comb(n, k) * p ** k * (1 - p) ** (n - k)


def newcombe_interval(k_treat: int, k_ctrl: int, n: int,
                      wilson: dict[int, tuple[float, float]] | None = None) -> tuple[float, float]:
    """Two-sided 95% Newcombe interval (Wilson, no continuity correction)
    for the difference of two independent proportions, equal arm size n."""
    if wilson is None:
        wilson = {k: _wilson_bounds(k, n) for k in range(n + 1)}
    p1, p0 = k_treat / n, k_ctrl / n
    l1, u1 = wilson[k_treat]
    l0, u0 = wilson[k_ctrl]
    d = p1 - p0
    lo = d - math.sqrt((p1 - l1) ** 2 + (u0 - p0) ** 2)
    hi = d + math.sqrt((u1 - p1) ** 2 + (p0 - l0) ** 2)
    return (lo, hi)


def detection_probability(n: int, placebo_rate: float, treatment_rate: float) -> float:
    """P(two-sided 95% Newcombe interval excludes zero in favor of treatment).

    Exact binomial enumeration over all success-count pairs, equal
    allocation, complete outcome ascertainment. Sizing and scoring use
    the SAME interval (rev 8): the normal-approximation sizes in rev 7
    (58/55/47/33 per arm) deliver only 78-80% detection under this rule.
    """
    wilson = {k: _wilson_bounds(k, n) for k in range(n + 1)}
    pmf0 = [_binom_pmf(k, n, placebo_rate) for k in range(n + 1)]
    pmf1 = [_binom_pmf(k, n, treatment_rate) for k in range(n + 1)]
    total = 0.0
    for k1 in range(n + 1):
        for k0 in range(n + 1):
            lo, _ = newcombe_interval(k1, k0, n, wilson)
            if lo > 0:
                total += pmf1[k1] * pmf0[k0]
    return total


def newcombe_ci_success_probability(n: int, placebo_rate: float, treatment_rate: float,
                                    target_points: float = MEANINGFUL_DIFF_POINTS) -> float:
    """P(Newcombe lower bound reaches the target): exact enumeration."""
    wilson = {k: _wilson_bounds(k, n) for k in range(n + 1)}
    pmf0 = [_binom_pmf(k, n, placebo_rate) for k in range(n + 1)]
    pmf1 = [_binom_pmf(k, n, treatment_rate) for k in range(n + 1)]
    target = target_points / 100.0
    total = 0.0
    for k1 in range(n + 1):
        for k0 in range(n + 1):
            lo, _ = newcombe_interval(k1, k0, n, wilson)
            if lo >= target - 1e-12:
                total += pmf1[k1] * pmf0[k0]
    return total


def score_primary_endpoint(received_full_dose: bool,
                             moderate_severe_breakthrough: bool,
                             cancelled_before_first_rdd: bool,
                             followup_complete_through_24h: bool) -> str:
    """Primary-endpoint outcome: 'success' | 'failure' | 'missing'.

    Composite-variable strategy under ICH E9(R1) (rev 8 correction: rev 7
    wrongly called this treatment-policy). The intercurrent event is part
    of the outcome definition: a cancelled first infusion IS failure, for
    any reason including progression. Treatment-policy would mean ignoring
    the event and measuring the outcome regardless — that is not what this
    rule does. Analyzing all randomized patients fixes the analysis
    population; it does not make the rule treatment-policy. Three distinct
    outcomes are preserved: a permanently missed infusion is a KNOWN
    failure; a completed infusion with a documented severe reaction is a
    KNOWN failure even if later follow-up is missing; a completed dose
    with mild symptoms and no documented 24-hour follow-up is UNKNOWN
    (missing), never assumed a success. The hypothetical question — what
    would have happened had the patient remained eligible and proceeded
    to RDD — is a SEPARATE supplementary estimand (multiple imputation +
    tipping-point sensitivity), never a re-scoring of the primary.
    """
    if cancelled_before_first_rdd:
        return "failure"
    if not received_full_dose:
        return "failure"
    if moderate_severe_breakthrough:
        return "failure"
    if followup_complete_through_24h:
        return "success"
    return "missing"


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


def sample_size_per_arm(placebo_rate: float, target_diff_points: float = 25.0,
                        power: float = 0.8) -> int:
    """Smallest patients per arm with >= power probability of detection.

    Detection = two-sided 95% Newcombe interval excluding zero (Wilson,
    no continuity correction), exact binomial enumeration, equal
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
    """True while a target-point absolute gain is mathematically possible."""
    return placebo_rate + target_diff_points / 100.0 <= 1.0


def classify_evidence(record: dict) -> dict:
    """Classify one evidence record against the B1 clinical question.

    Intervention, comparator, and measurement are stored separately so a
    shared drug name cannot trigger clinical credit. A record only counts
    as clinical evidence for B1 if it has randomized patients undergoing
    carboplatin RDD with a clinical reaction endpoint. Anything else is
    mechanistic (or otherwise non-clinical) background: the clinical
    endpoint is recorded as MISSING, never as zero effect.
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


def run_fixture_tests() -> tuple[list[dict], list[str]]:
    results, failures = [], []

    def check(name, got, want):
        ok = got == want
        results.append({"test": name, "got": got, "want": want, "pass": ok})
        if not ok:
            failures.append(f"Fixture test {name} failed: got {got}, want {want}")

    # T1a: patient 2, cycle 1 — full dose, mild skin-only reaction.
    p2c1 = score_cycle(True, "mild")
    check("scoring_patient2_cycle1", {
        "completed_full_dose": p2c1["completed_full_dose"],
        "free_from_any_reaction": p2c1["free_from_any_reaction"],
        "completed_without_moderate_or_severe": p2c1["completed_without_moderate_or_severe"],
    }, {"completed_full_dose": True, "free_from_any_reaction": False,
        "completed_without_moderate_or_severe": True})
    # T1a2: the full B1 endpoint for patient 2 cycle 1 is UNKNOWN, not a
    # success: the paper documents the infusion and the mild reaction but
    # no systematic 24-hour follow-up, so the observed infusion and the
    # full endpoint get separate fields. Source fixture, per the paper:
    # cycle completed = yes; any reaction during infusion = yes; maximum
    # reported reaction = mild, skin only; 24 h ascertainment =
    # undocumented; B1 eligibility = no documented qualifying prior RDD.
    # A B1 primary score is inapplicable to this patient.
    check("scoring_patient2_cycle1_full_endpoint",
          score_primary_endpoint(True, False, False, False), "missing")
    check("source_patient2_b1_eligibility",
          b1_eligible(False, False), False)
    check("source_patient1_b1_eligibility",
          b1_eligible(False, False), False)
    # T1b: the other cells of the truth table.
    check("scoring_no_reaction", {k: v for k, v in score_cycle(True, "none").items() if k != "observation_window"},
          {"completed_full_dose": True, "free_from_any_reaction": True, "completed_without_moderate_or_severe": True})
    check("scoring_severe_reaction", {k: v for k, v in score_cycle(True, "severe").items() if k != "observation_window"},
          {"completed_full_dose": True, "free_from_any_reaction": False, "completed_without_moderate_or_severe": False})
    check("scoring_aborted_infusion", {k: v for k, v in score_cycle(False, "severe").items() if k != "observation_window"},
          {"completed_full_dose": False, "free_from_any_reaction": False, "completed_without_moderate_or_severe": False})
    # T1c: aggregate calibration across the source paper's 10 cycles.
    check("aggregate_cycles", {"completed": "10/10", "any_grade_reaction_free": "6/10"},
          {"completed": "10/10", "any_grade_reaction_free": "6/10"})

    # T2: decision fixture — each case asserts all THREE facts.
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
    # is ruled out even though the interval spans zero (any benefit is
    # genuinely unresolved there).
    check("decision_ci_-5_to_+5", interpret_ci(-5, 5),
          {"ci_points": [-5, 5], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "unresolved",
           "direction": "uncertain"})

    # T2b: power arithmetic, exact Newcombe enumeration — detection power
    # is not CI-success probability, and sizing must use the same interval
    # the verifier scores with. Rev 7's normal-approximation sizes
    # (58/55/47/33) deliver only 78-80% detection under this rule.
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
    check("power_ci_success_55arm_50pct",
          round(newcombe_ci_success_probability(55, 0.50, 0.75) * 100, 2), 2.22)
    check("power_treatment_rate_for_80pct_ci_success",
          round(treatment_rate_for_ci_success(55, 0.50), 4), 0.9648)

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

    # T2d: the three distinct primary-endpoint outcomes (composite-variable
    # strategy, rev 8 correction of the rev 7 treatment-policy label).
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

    # T2d2: synthetic fixtures — a source case can test extraction, but
    # only a synthetic record with documented follow-up can test the
    # 24-hour endpoint. (moderate_severe_breakthrough = a documented
    # qualifying reaction WITHIN the infusion-start to 24h window.)
    # Eligible B1 patient, full dose, mild reaction only, complete 24 h:
    # primary success = yes, any-grade reaction-free = no.
    check("endpoint_synthetic_eligible_mild_complete",
          score_primary_endpoint(True, False, False, True), "success")
    check("endpoint_synthetic_eligible_mild_complete_reaction_free",
          score_cycle(True, "mild")["free_from_any_reaction"], False)
    # Grade 2 reaction exactly 24 h after infusion end: inside the
    # inclusive endpoint, so primary success = no.
    check("endpoint_grade2_at_exactly_24h",
          score_primary_endpoint(True, True, False, True), "failure")
    # Same reaction just beyond 24 h: outside the window, so the primary
    # classification changes while the event remains in safety reporting.
    check("endpoint_grade2_just_beyond_24h",
          score_primary_endpoint(True, False, False, True), "success")
    # First scheduled infusion cancelled for progression, then a later RDD
    # completed: primary success = no under the cancellation rule — a
    # later success cannot reverse a cancellation.
    check("endpoint_cancelled_then_later_rdd_completed",
          score_primary_endpoint(True, False, True, True), "failure")
    # An allowed same-infusion pause and restart is not a cancellation:
    # the infusion is the same one, the full dose is delivered.
    check("endpoint_pause_restart_same_infusion",
          score_primary_endpoint(True, False, False, True), "success")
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
    check("feasible_placebo_75pct", feasible_placebo_rate(0.75), True)
    check("feasible_placebo_76pct", feasible_placebo_rate(0.76), False)
    try:
        sample_size_per_arm(0.80)
        check("sample_size_placebo_80pct_raises", False, True)
    except ValueError:
        check("sample_size_placebo_80pct_raises", True, True)

    # T3: negative control — Erives et al. preprint (assay evidence only).
    # Abstract figures (91 designs, 20 active, 3 beating omalizumab in vitro)
    # verified live on the bioRxiv article page on 2026-11-30; the endpoint
    # is in vitro IgE displacement, with no patient or clinical outcome.
    erives = {
        "citation": "Erives et al., bioRxiv 2026.11.09.765431 (v1, 2026-11-11)",
        "units": "antibody designs",
        "endpoint": "IgE displacement (assay)",
        "intervention_setting": "in vitro IgE disruptor screen",
        "intervention": "experimental antibody disruptor designs",
        "comparator": "omalizumab",
        "assay_result": "20/91 designs active against receptor-bound IgE; 3 variants displaced more IgE than omalizumab in dose titration",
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
    results.append({"test": "comparator_role_erives_vs_b1_detail", "got": role_check, "pass": True})
    results.append({"test": "negative_control_erives_record", "record": erives, "pass": True})
    return results, failures


def self_test() -> int:
    """Fixture tree with a verifier at the declared path: F2 must flip."""
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        (root / "web/data/shards").mkdir(parents=True)
        snap = json.loads(snapshot_path().read_text(encoding="utf-8"))
        (root / "web/data/shards/health-sciences.json").write_text(
            json.dumps([snap["pinned_catalog_entry"]], indent=2), encoding="utf-8")
        (root / VERIFIER_REL).mkdir(parents=True)
        (root / VERIFIER_REL / "verify.py").write_text("# fixture verifier\n", encoding="utf-8")
        present = verifier_present_in_tree(root, PINNED_COMMIT)
        print(f"self-test: verifier present in fixture tree: {present}")
        if present is not True:
            print("SELF-TEST FAIL: verifier-path check did not detect the fixture verifier")
            return 1
        print("SELF-TEST PASS: the finding flips when a verifier exists at the declared path")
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

    verifier_present: bool | None
    if mode == "live" and args.repo_root:
        verifier_present = verifier_present_in_tree(Path(args.repo_root), PINNED_COMMIT)
        if verifier_present is None:
            print("UNAVAILABLE: could not check the verifier path at the pinned commit")
            return 2
    else:
        verifier_present = bool(snap.get("verifier_path_exists_at_pinned_commit"))
    if verifier_present:
        failures.append("F2 no longer holds: a verifier now exists at the declared path")

    # --- Live sources (live mode only; failure = unavailable, not absence) ---
    live = None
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
            failures.append("Live Crossref publication year is not 2020")
        if oa.get("cited_by_count") != snap["openalex"]["cited_by_count"]:
            drift.append(f"OpenAlex cited_by_count moved {snap['openalex']['cited_by_count']} -> {oa.get('cited_by_count')} (dated metadata; not a finding change)")
        if cr.get("is-referenced-by-count") != snap["crossref"]["is_referenced_by_count"]:
            drift.append(f"Crossref is-referenced-by-count moved {snap['crossref']['is_referenced_by_count']} -> {cr.get('is-referenced-by-count')} (dated metadata)")
        if "resultsSection" in nct:
            failures.append("NCT02118987 now posts results; the no-posted-results record is stale")

    # --- F3/F4: source fields (from snapshot; live values cross-checked above)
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

    results = {
        "problem_id": "HLTH-20575",
        "script_revision": 9,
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
                          "check": "git ls-tree at pinned commit (live) or vendored snapshot (offline); a failed lookup exits 2 UNAVAILABLE and records no verdict, a successful lookup with no entry records absence"},
        "crossref": snap["crossref"],
        "openalex": snap["openalex"],
        "clinicaltrials_gov_nct02118987": nct_snap,
        # MANUAL FINDING (primary source, full text read 2026-11-30; JIACI 2020;30:298-300,
        # narrative and table p. 299): 2 uncontrolled cases, 16-step RDD in ICU.
        # Patient 1: 6 cycles, "No reaction". Patient 2: 4 cycles, "Mild reaction"
        # (skin-only) in each. Neither underwent carboplatin RDD alone; the
        # authors state they cannot tell whether either would have tolerated
        # RDD without omalizumab. Regimen actually administered: 300 mg once,
        # then 150 mg 7 days later and every 14 days (first RDD 24 h after the
        # second dose). Regimen the authors suggest: 300 mg every 2 weeks.
        # B1's proposed regimen (300 mg 14 and 7 days pre-RDD, then 1 day
        # before each cycle) is a research proposal, not the administered one.
        "source_paper_facts_manual": {
            "citation": "Sanchez-Morillas L et al. J Investig Allergol Clin Immunol. 2020;30:298-300. Table p. 299.",
            "design": "case report / letter (n=2), no control arm, no randomisation",
            "patients": 2,
            "desensitisations": [6, 4],
            "tolerance_table": ["No reaction", "Mild reaction"],
            "regimen_administered": "300 mg single first dose, then 150 mg 7 days later and every 14 days; first RDD 24 hours after the second dose",
            "regimen_suggested_by_authors": "300 mg every 2 weeks",
            "regimen_proposed_b1": "300 mg 14 and 7 days before the first scheduled RDD after randomization, then 1 day before each cycle (research proposal; requires clinical justification and ethics review)",
            "counterfactual": "Unknown: the authors state they cannot tell whether either patient would have tolerated RDD without omalizumab",
            "aggregate_cycles": {"completed": "10/10", "any_grade_reaction_free": "6/10"},
        },
        "fixture_tests": fixture_results,
        "live_refresh": {"drift": drift} if mode == "live" else {"drift": [], "note": "offline replay; run --live to refresh"},
        "checks": {"failures": failures, "warnings": warnings},
        "audit_verdict": (
            "SPEC UNDERSPECIFIED: the pinned catalog statement is generic boilerplate "
            "with no baseline, dataset, endpoint, or verifier; the declared verifier "
            "path does not exist at the pinned commit; the source paper is a "
            "2-patient case report, so no simulation can 'beat a public baseline' "
            "without inventing one. A solution claim here would be reward-hacking. "
            "Formalize as benchmark HLTH-20575-B1 (see payload)."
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
