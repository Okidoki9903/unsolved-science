"""Combine all CS-10038 replication legs into one results artifact.

Legs:
  1. verbatim: the author's verify.py re-run (actual.json, classifications.csv)
     -- byte-identical to the original results.json, CSV sha matches.
  2. independent: replicate_cs10038.py full-scale frontier 4..4096 +
     divmod brute-force controls (repl_brute.json, repl_frontier_full.json).
  3. independent ternary: ternary-60 join, short-circuit check
     (repl_ternary60.json from ternary60_fast.py).
  4. small-scale cross-checks from the earlier session
     (repl_frontier36.json, repl_frontier400.json, repl_ternary12.json).
"""
import hashlib
import json

ORIG_SHA = "0ff9e160ac14f84080e0e08652823e0222520738f39d0b8991abb54893e2b0c3"


def load(name):
    with open(name) as f:
        return json.load(f)


def main():
    orig = load("results.json")
    actual = load("actual.json")
    brute = load("repl_brute.json")
    frontier = load("repl_frontier_full.json")["frontier_range"]
    ternary60 = load("repl_ternary60.json")
    f36 = load("repl_frontier36.json")["frontier_range"]
    f400 = load("repl_frontier400.json")["frontier_range"]
    t12 = load("repl_ternary12.json")["ternary"]

    with open("classifications.csv", "rb") as f:
        csv_sha = hashlib.sha256(f.read()).hexdigest()

    checks = {
        "verbatim_actual_json_identical_to_original_results_json": actual == orig,
        "verbatim_classifications_csv_sha256_matches_published": csv_sha == ORIG_SHA,
        "verbatim_classifications_csv_sha256": csv_sha,
        "independent_frontier_total_solutions": frontier["total_solutions"],
        "independent_frontier_total_matches_original_201640": frontier["total_solutions"] == 201640,
        "independent_frontier_csv_sha256_matches_published": frontier["csv_sha256"] == ORIG_SHA,
        "independent_frontier_exhaustion_counts_match_original": (
            frontier["exhaust_counts"]
            == {f"{c['depth']}/{c['direction']}": c["alphabets"]
                for c in orig["frontier_exhaustion_counts"]}
        ),
        "independent_frontier_long_zero_free_match_original": (
            frontier["long_zero_free"] == orig["solutions_with_three_or_more_digits_and_no_zero"]
        ),
        "independent_ternary60_solutions_match_original": (
            ternary60["solutions"] == orig["base3_bounded"]["solutions_with_no_zero"]
        ),
        "independent_ternary60_candidate_count_match_original": (
            ternary60["frontier_candidate_squares"]
            == orig["base3_bounded"]["frontier_candidate_squares"]
        ),
        "independent_brute_long_zero_free_match_original": (
            brute["brute_force"]["brute_long_zero_free_bases4_36_below200k"]
            == orig["solutions_with_three_or_more_digits_and_no_zero"]
        ),
        "independent_brute_base3_below_3_12_match_original": (
            brute["brute_force"]["brute_base3_zero_free_below_3^12"]
            == orig["base3_bounded"]["solutions_with_no_zero"]
        ),
        "small_scale_frontier36_csv_sha_matches_verbatim_smoke_test": (
            f36["csv_sha256"] == "9d190494a84cd0c54943d50b47c4549457bacfba138ca265e0a55c12c271d819"
        ),
        "small_scale_frontier400_long_zero_free_match_original": (
            f400["long_zero_free"] == orig["solutions_with_three_or_more_digits_and_no_zero"]
        ),
        "small_scale_ternary12_match_original": (
            t12["solutions"] == orig["base3_bounded"]["solutions_with_no_zero"]
        ),
    }
    result = {
        "problem_id": "CS-10038",
        "replication_of": "CS-10038/siddsg7-two-digit-classification",
        "method": (
            "Two legs. (1) Verbatim re-run of the author's verify.py "
            "(README replay: python3 verify.py --write-nonzero-csv "
            "classifications.csv > actual.json). (2) Independent "
            "re-implementation (replicate_cs10038.py: own frontier code, "
            "divmod digit controls) at full scale, plus a short-circuit "
            "ternary-60 join (ternary60_fast.py)."
        ),
        "verbatim": {
            "actual_json_identical_to_original_results_json": actual == orig,
            "classifications_csv_sha256": csv_sha,
        },
        "independent_frontier_full_range_4_4096": frontier,
        "independent_ternary60": ternary60,
        "independent_brute_force_controls": brute["brute_force"],
        "small_scale_cross_checks": {
            "frontier_4_36": f36,
            "frontier_4_400": f400,
            "ternary_12": t12,
        },
        "checks": checks,
        "all_checks_pass": all(checks.values()),
    }
    with open("replication_results.json", "w") as f:
        json.dump(result, f, indent=1, sort_keys=True)
    print("all_checks_pass:", all(checks.values()))
    for k, v in checks.items():
        print(("PASS " if v else "FAIL ") + k)


if __name__ == "__main__":
    main()
