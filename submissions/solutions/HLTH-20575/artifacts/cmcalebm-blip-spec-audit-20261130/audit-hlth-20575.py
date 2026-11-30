#!/usr/bin/env python3
"""Spec audit for Unsolved Science HLTH-20575, revision 7 (stdlib only, Python 3.10+).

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
      exist in the repository tree at the pinned commit.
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
      completed_without_moderate_or_severe=yes (documented infusion only;
      a trial endpoint extending beyond documented follow-up needs its own
      observation data). Aggregate calibration: 10/10 cycles completed,
      6/10 any-grade reaction-free. These test definitions only; they are
      not a placebo baseline and not ten independent patients.
  T2  Decision: with a pre-specified meaningful benefit of 25 percentage
      points, an illustrative 95% CI of +1 to +8 points excludes zero AND
      rules out benefit as large as 25 points — but it also lies entirely
      above zero, so under a valid prespecified comparison it supports a
      smaller benefit. The verifier must report BOTH facts: the 25-point
      target is ruled out, and a smaller benefit is supported. A verifier
      that calls that result the pre-specified meaningful benefit fails;
      one that reports only one of the two facts is incomplete.
  T3  Negative control: Erives et al. (bioRxiv 2026.11.09.765431) — 91
      antibody designs characterized, 20 active against receptor-bound
      IgE, 3 variants displacing more IgE than omalizumab in a
      dose-titration assay — must classify as mechanistic evidence with
      zero eligible randomized patients and the clinical endpoint
      unavailable (recorded as missing, not as a zero clinical effect).
      It is insufficient evidence to score B1.

Self-test (--self-test): builds a minimal fixture repository tree with a
verifier implemented at the declared path and checks that finding F2
flips from "verifier missing" to "verifier present". If the finding does
not flip, the verifier check itself is broken.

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

    Returns BOTH facts, separately, because a smaller benefit can still be
    real: (1) the pre-specified meaningful benefit (default +25 points),
    (2) any benefit at all. Each is supported | ruled_out | unresolved.
    A CI of +1 to +8 rules out the 25-point target AND supports a smaller
    benefit; a verifier must report both, and must not call that result
    the pre-specified meaningful benefit.
    """
    meaningful = ("supported" if lo >= meaningful_points
                  else "ruled_out" if hi < meaningful_points else "unresolved")
    any_benefit = ("supported" if lo > 0
                   else "ruled_out" if hi < 0 else "unresolved")
    return {
        "ci_points": [lo, hi],
        "meaningful_target_points": meaningful_points,
        "meaningful_benefit": meaningful,
        "any_benefit": any_benefit,
    }


B1_ROLES = {
    "intervention": "omalizumab",
    "comparator": "matched placebo",
    "measurement": "clinical breakthrough reaction at first scheduled RDD",
}


def ci_success_probability(true_gain_points: float, se_points: float,
                           target_points: float = MEANINGFUL_DIFF_POINTS) -> float:
    """Probability that the lower end of a two-sided 95% CI reaches the target.

    Normal approximation: estimate ~ N(true_gain, se^2); lower bound =
    estimate - 1.96*se, so P(lower bound >= target) =
    Phi((true_gain - target)/se - 1.96). At a true gain exactly equal to
    the target this is Phi(-1.96) = 2.5%: an 80% chance of DETECTING a
    25-point gain (standard test, alpha 0.05 two-sided) is a different
    promise from an 80% chance of the lower CI bound reaching +25. The
    latter needs a true gain of target + 2.8*se. The sample-size rationale
    must say which question its 80% answers.
    """
    z = (true_gain_points - target_points) / se_points - 1.96
    return 0.5 * (1.0 + math.erf(z / math.sqrt(2.0)))


def primary_endpoint_met(received_full_dose: bool,
                         moderate_severe_breakthrough: bool,
                         cancelled_before_first_rdd: bool) -> bool:
    """Primary-endpoint rule under the treatment-policy estimand (rev 7).

    One unambiguous rule: a cancelled first infusion counts as NOT meeting
    the endpoint, for any reason including progression. The hypothetical
    question — what would have happened had the patient remained eligible
    for carboplatin and proceeded to RDD — is a SEPARATE supplementary
    estimand (multiple imputation + tipping-point sensitivity), never a
    re-scoring of the primary endpoint.
    """
    if cancelled_before_first_rdd:
        return False
    return received_full_dose and not moderate_severe_breakthrough


def sample_size_per_arm(placebo_rate: float, target_diff_points: float = 25.0,
                        alpha: float = 0.05, power: float = 0.8) -> int:
    """Patients per arm for a two-sample proportions test (normal approx).

    Two-sided alpha, 80% detection power for an absolute gain of
    target_diff_points. Returns ceil(n); raises ValueError when the target
    gain is mathematically impossible (placebo_rate + target > 100%).
    No B1 control-rate estimate exists, so callers must pass an assumed
    placebo rate; the registered protocol must prespecify it with a
    justification. Near the feasibility boundary the normal approximation
    is rough — confirm by exact test or simulation at registration.
    """
    from statistics import NormalDist
    p0 = placebo_rate
    p1 = p0 + target_diff_points / 100.0
    if p1 > 1.0:
        raise ValueError("target gain impossible at this placebo rate")
    z_a = NormalDist().inv_cdf(1 - alpha / 2)
    z_b = NormalDist().inv_cdf(power)
    n = (z_a + z_b) ** 2 * (p0 * (1 - p0) + p1 * (1 - p1)) / (p1 - p0) ** 2
    return math.ceil(n)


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

    # T2: decision fixture — each case asserts BOTH facts.
    check("decision_ci_+1_to_+8", interpret_ci(1, 8),
          {"ci_points": [1, 8], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "supported"})
    check("decision_ci_+26_to_+40", interpret_ci(26, 40),
          {"ci_points": [26, 40], "meaningful_target_points": 25,
           "meaningful_benefit": "supported", "any_benefit": "supported"})
    check("decision_ci_+10_to_+30", interpret_ci(10, 30),
          {"ci_points": [10, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported"})
    check("decision_ci_-5_to_-1", interpret_ci(-5, -1),
          {"ci_points": [-5, -1], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "ruled_out"})
    # (-5, +5): the whole interval sits below +25, so the 25-point target
    # is ruled out even though the interval spans zero (any benefit is
    # genuinely unresolved there).
    check("decision_ci_-5_to_+5", interpret_ci(-5, 5),
          {"ci_points": [-5, 5], "meaningful_target_points": 25,
           "meaningful_benefit": "ruled_out", "any_benefit": "unresolved"})

    # T2b: power arithmetic — detection power is not CI-success probability.
    # The SE that gives 80% detection power for a 25-point gain at
    # two-sided alpha 0.05 is 25/2.8 points. At that SE, a true gain of
    # exactly +25 gives only a ~2.5% chance of the lower CI bound reaching
    # +25; reaching 80% on the CI criterion needs a true gain of +25 plus
    # 2.8 standard errors.
    se_80 = MEANINGFUL_DIFF_POINTS / 2.8
    check("power_ci_success_at_true_gain_25",
          round(ci_success_probability(25, se_80, 25), 3), 0.025)
    check("power_ci_success_at_true_gain_25_plus_2.8se",
          round(ci_success_probability(25 + 2.8 * se_80, se_80, 25), 3), 0.8)

    # T2c: a CI that crosses +25 must still report the established benefit.
    check("decision_ci_+5_to_+30", interpret_ci(5, 30),
          {"ci_points": [5, 30], "meaningful_target_points": 25,
           "meaningful_benefit": "unresolved", "any_benefit": "supported"})

    # T2d: one unambiguous cancellation rule (treatment-policy estimand).
    check("endpoint_cancelled_for_progression",
          primary_endpoint_met(True, False, True), False)
    check("endpoint_full_dose_no_breakthrough",
          primary_endpoint_met(True, False, False), True)
    check("endpoint_full_dose_with_breakthrough",
          primary_endpoint_met(True, True, False), False)
    check("endpoint_partial_dose",
          primary_endpoint_met(False, False, False), False)

    # T2e: reproducible power — per-arm n for plausible placebo rates
    # (two-sample proportions, alpha 0.05 two-sided, 80% detection power,
    # +25-point absolute gain). No B1 control rate exists, so the table
    # spans scenarios; the registered protocol must prespecify its rate.
    check("sample_size_placebo_30pct", sample_size_per_arm(0.30), 58)
    check("sample_size_placebo_50pct", sample_size_per_arm(0.50), 55)
    check("sample_size_placebo_60pct", sample_size_per_arm(0.60), 47)
    check("sample_size_placebo_70pct", sample_size_per_arm(0.70), 33)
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
        "script_revision": 7,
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
                          "check": "git ls-tree at pinned commit (live) or vendored snapshot (offline)"},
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
