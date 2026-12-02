"""Recalculate the MRI archive distances using a separate R parser and scalar geometry."""

import argparse
from collections import Counter, defaultdict
import gzip
import itertools
import json
import math
from pathlib import Path
from statistics import fmean, median
import warnings

import numpy as np
from rdata.conversion import SimpleConverter
from rdata.parser import _parser, _xdr


def first_table(path, expected):
    raw = path.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    if not raw.startswith(b"RDX3\nX\n"):
        raise ValueError("Unsupported source workspace")
    p = _xdr.ParserXDR(
        memoryview(raw)[7:],
        expand_altrep=True,
        altrep_constructor_dict=_parser.DEFAULT_ALTREP_MAP,
    )
    v = p.parse_versions()
    p.parse_extra_info(v)
    header = _parser.parse_r_object_info(p.parse_int())
    assert header.type == _parser.RObjectType.LIST and header.tag
    refs = []
    source_name = SimpleConverter().convert(p.parse_R_object(refs))
    if source_name != expected:
        raise ValueError("Source table name differs")
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        return SimpleConverter().convert(p.parse_R_object(refs))


def verify(src, out):
    tab = first_table(src / "Shiny_laugh_dat_v3.RData", "Shiny_scores")
    saved = first_table(src / "published-distances.rda", "distance_scores_melt")
    report = json.loads((out / "results.json").read_text())
    numeric = 0

    def match(a, b, tol=2e-10):
        nonlocal numeric
        np.testing.assert_allclose(a, b, atol=tol, rtol=0)
        numeric += int(np.size(a))

    types = {"Spontaneous Laughter": 0, "Volitional Laughter": 1, "Vowel": 2}
    keys = {
        "Real_Laugh": "Spontaneous Laughter",
        "Fake_Laugh": "Volitional Laughter",
        "Vowel": "Vowel",
    }
    groups = defaultdict(list)
    for row in tab.itertuples(index=False):
        groups[str(row.Speaker)].append(
            (
                types[str(row.Run_type)],
                int(row.Run_numeber),
                str(row.Vocalisation),
                (float(row.PC1), float(row.PC2), float(row.PC3), float(row.PC4)),
            )
        )

    def center(rows):
        return tuple(median(values) for values in zip(*(z[3] for z in rows)))

    def pair(vec, cen):
        return sum(map(abs, (a - b for a, b in zip(vec, cen)))), math.dist(vec, cen)

    def correct(q, k):
        return 1.0 if q[k] < q[1 - k] else (0.5 if q[k] == q[1 - k] else 0.0)

    true_counts = Counter()
    published = [defaultdict(list) for _ in range(3)]
    for r in saved.itertuples(index=False):
        k = types[keys[str(r.Centroid)]]
        tag = (
            str(r.Speaker),
            types[keys[str(r.Run_type)]],
            keys.get(str(r.Vocalisation), str(r.Vocalisation)),
        )
        published[k][tag].append(float(r.Distance))
    for tag in published[0]:
        for triple in zip(*(v[tag] for v in published)):
            true_counts[(tag, tuple(round(v, 7) for v in triple))] += 1
    rr = [[], []]
    conditional = [[], []]
    held = [[], []]
    reused = [[], []]
    base = [[], []]
    flip_rates = []
    swaps = 0
    cases = 0
    rr_counts = Counter()
    for speaker, rows in groups.items():
        typ = [[r for r in rows if r[0] == c] for c in range(3)]
        full = [center(a) for a in typ]
        byrun = [
            {k: [r for r in a if r[1] == k] for k in {r[1] for r in a}} for a in typ
        ]
        vdist = [[defaultdict(list) for _ in range(2)] for _ in range(2)]
        acc = [[[] for _ in range(2)] for _ in range(2)]
        for c, run, vocal, vec in rows:
            dd = list(zip(*(pair(vec, g) for g in full)))
            rr_counts[((speaker, c, vocal), tuple(round(z, 7) for z in dd[0]))] += 1
            if c == 2:
                continue
            for j in (0, 1):
                vdist[j][c][run].append(dd[j][2])
                acc[j][c].append(correct(dd[j], c))
            swaps += int(correct(dd[0], c) != correct(dd[1], c))
        for j in (0, 1):
            means = [fmean(itertools.chain.from_iterable(v.values())) for v in vdist[j]]
            rn = [fmean(fmean(vals) for vals in v.values()) for v in vdist[j]]
            rr[j].append(means[0] / means[1])
            conditional[j].append(rn[0] / rn[1])
            base[j].append(fmean(fmean(v) for v in acc[j]))
        person = [[], []]
        person_all = [[], []]
        pf = []
        for i, k in itertools.product(byrun[0], byrun[1]):
            cases += 1
            cc = [
                center([r for r in typ[c] if r[1] != h]) for c, h in enumerate((i, k))
            ]
            per = [[], []]
            al = [[], []]
            fl = []
            for c, run in enumerate((i, k)):
                q = [[], []]
                qa = [[], []]
                ff = []
                for r in byrun[c][run]:
                    ds = list(zip(*(pair(r[3], g) for g in cc)))
                    re = list(zip(*(pair(r[3], g) for g in full[:2])))
                    for j in (0, 1):
                        q[j].append(correct(ds[j], c))
                        qa[j].append(correct(re[j], c))
                    ff.append(q[0][-1] != q[1][-1])
                for j in (0, 1):
                    per[j].append(fmean(q[j]))
                    al[j].append(fmean(qa[j]))
                fl.append(fmean(ff))
            for j in (0, 1):
                person[j].append(fmean(per[j]))
                person_all[j].append(fmean(al[j]))
            pf.append(fmean(fl))
        for j in (0, 1):
            held[j].append(fmean(person[j]))
            reused[j].append(fmean(person_all[j]))
        flip_rates.append(fmean(pf))
    if rr_counts != true_counts:
        raise AssertionError(
            "Source and recalculated within-group distance triples differ at seven decimal places."
        )
    match(len(tab), report["all_frames"])
    match(len(saved), report["source_metric_check"]["distance_values"])
    match(swaps, report["own_centers_changed_choices"])
    match(cases, report["heldout_run_pairs"])
    match(fmean(flip_rates), report["heldout_choice_change_rate"])
    for j, metric in enumerate(("L1", "L2")):
        match(fmean(held[j]), report["heldout_run_balanced_accuracy"][metric])
        match(fmean(reused[j]), report["run_matched_reused_balanced_accuracy"][metric])
        match(fmean(base[j]), report["own_centers_balanced_accuracy"][metric])
        for results, field in [
            (rr, "distance_to_vowels"),
            (conditional, "equal_run_distance_to_vowels"),
        ]:
            logs = list(map(math.log, results[j]))
            vals = sorted(math.exp(fmean(v)) for v in itertools.product(logs, repeat=5))
            q = report[field][metric]
            match(math.exp(fmean(logs)), q["geometric_mean"])
            match(sum(v > 0 for v in logs), q["speakers_above_one"])
            match([min(results[j]), max(results[j])], q["speaker_range"])
            match(
                [np.quantile(vals, 0.025), np.quantile(vals, 0.975)],
                q["whole_speaker_percentile95"],
            )
    return {
        "status": "PASS",
        "original_distance_values_checked": len(saved),
        "original_score_frames_checked": len(tab),
        "retrospective_heldout_run_pairs_checked": cases,
        "additional_numeric_checks": numeric,
        "distinct_source_tables": 2,
        "approach": "Separate XDR parser, coordinatewise statistics.median, scalar Manhattan and math.dist distances, and independent exhaustive whole-speaker resampling.",
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sources", type=Path)
    p.add_argument("out", type=Path)
    a = p.parse_args()
    r = verify(a.sources, a.out)
    (a.out / "verification.json").write_text(json.dumps(r, indent=2) + "\n")
    print(json.dumps(r))
