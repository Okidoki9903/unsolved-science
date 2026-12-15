"""Public development benchmark for HUM-0001. Python 3.10+, standard library only."""

import argparse
import csv
import hashlib
import io
import json
import random
import sys
import urllib.request
from collections import defaultdict
from itertools import chain, islice
from pathlib import Path

REVISION = "480bad2487820e3737fecfdd108214efa769e34b"
DATA_URL = f"https://raw.githubusercontent.com/j-luo93/NeuroDecipher/{REVISION}/data/"
DATASETS = {
    "linear_b": (
        "linear_b-greek.cog",
        "0e8099cd9f02c36fc14599d9bc12836489816c0b1d17f471e723b98c978b10fa",
        ("linear_b", "greek"),
    ),
    "ugaritic": (
        "uga-heb.no_spe.cog",
        "b4ef9c91a245cb1ff1583c56a3c243fb3db8078da12fb9b895982dffebe4fa7e",
        ("uga-no_spe", "heb-no_spe"),
    ),
}
PROTOCOL = "hum-0001-public-cognates-v1"
NULL_DRAWS = 200
NULL_SEED = 8031


def stable_order(namespace, values):
    return sorted(values, key=lambda value: (
        hashlib.sha256(f"{PROTOCOL}/{namespace}/{value}".encode()).digest(), value,
    ))


def load_corpus(dataset, data_dir):
    filename, sha256, columns = DATASETS[dataset]
    if data_dir is None:
        with urllib.request.urlopen(DATA_URL + filename, timeout=30) as response:
            data = response.read()
    else:
        data = (data_dir / filename).read_bytes()
    if hashlib.sha256(data).hexdigest() != sha256:
        raise ValueError(f"{filename}: SHA-256 does not match the pinned revision")

    rows = csv.reader(io.StringIO(data.decode("utf-8")), delimiter="\t")
    if tuple(next(rows, [])) != columns:
        raise ValueError(f"{filename}: invalid header")
    source_gold = defaultdict(set)
    targets = set()
    for source_cell, target_cell in rows:
        source_forms = set(source_cell.split("|")) - {"_"}
        target_forms = set(target_cell.split("|")) - {"_"}
        if "" in source_forms or "" in target_forms:
            raise ValueError(f"{filename}: unexpected empty form")
        targets.update(target_forms)
        for source in source_forms:
            source_gold[source].update(target_forms)
    return source_gold, targets


def benchmark_inputs(dataset, source_gold, targets):
    # Split the deduplicated source forms before scoring any gold annotations.
    sources = stable_order(dataset + "/split", source_gold)
    holdout_size = len(sources) // 5
    signs = stable_order(dataset + "/signs", set(chain.from_iterable(sources)))
    sign_ids = {sign: i for i, sign in enumerate(signs)}
    source_ids = {form: f"s{i:05d}" for i, form in enumerate(sources)}
    target_ids = {form: f"t{i:05d}" for i, form in enumerate(stable_order(dataset + "/targets", targets))}
    masked = {source_ids[form]: tuple(sign_ids[sign] for sign in form) for form in sources}
    inputs = {
        "dev": {source_ids[form]: masked[source_ids[form]] for form in sources[holdout_size:]},
        "evaluation": {source_ids[form]: masked[source_ids[form]] for form in sources[:holdout_size]},
        "targets": {target_id: form for form, target_id in target_ids.items()},
    }
    gold = {
        source_ids[form]: frozenset(target_ids[target] for target in source_gold[form])
        for form in sources[:holdout_size]
    }
    return inputs, gold


def repeat_pattern(form):
    seen = {}
    return tuple(seen.setdefault(sign, len(seen)) for sign in form)


def pattern_baseline(inputs):
    """Rank exact repeat-pattern matches first, then by absolute length difference."""
    by_length = defaultdict(list)
    by_pattern = defaultdict(list)
    for target, form in inputs["targets"].items():
        by_length[len(form)].append(target)
        by_pattern[repeat_pattern(form)].append(target)

    predictions = {}
    for query, form in inputs["evaluation"].items():
        exact = by_pattern.get(repeat_pattern(form), [])
        if len(exact) >= 5:
            predictions[query] = exact[:5]
            continue
        exact_ids = set(exact)
        lengths = sorted(by_length, key=lambda n: (abs(n - len(form)), n))
        rest = (target for n in lengths for target in by_length[n] if target not in exact_ids)
        predictions[query] = list(islice(chain(exact, rest), 5))
    return predictions


def validate_predictions(inputs, predictions):
    if not isinstance(predictions, dict):
        raise ValueError("predictions for each dataset must be an object keyed by evaluation ID")
    for query, targets in predictions.items():
        if query not in inputs["evaluation"]:
            raise ValueError(f"{query}: unknown or development query ID")
        if not isinstance(targets, list) or len(targets) > 5:
            raise ValueError(f"{query}: expected a list of at most five target IDs")
        if any(not isinstance(target, str) or target not in inputs["targets"] for target in targets):
            raise ValueError(f"{query}: unknown target ID")
        if len(set(targets)) != len(targets):
            raise ValueError(f"{query}: duplicate target ID")


def score(predictions, gold):
    ranks = []
    answered_paired = 0
    answered_unpaired = 0
    unpaired = 0
    for query, accepted in gold.items():
        ranked = predictions.get(query, [])
        if accepted:
            answered_paired += bool(ranked)
            rank = next((i for i, target in enumerate(ranked, start=1) if target in accepted), 0)
            ranks.append(rank)
        else:
            unpaired += 1
            answered_unpaired += bool(ranked)
    top1 = ranks.count(1)
    top5 = len(ranks) - ranks.count(0)
    return {
        "paired_queries": len(ranks),
        "paired_answered": answered_paired,
        "top_1_hits": top1,
        "top_1_rate": round(top1 / len(ranks), 6),
        "top_5_hits": top5,
        "top_5_rate": round(top5 / len(ranks), 6),
        "mrr_at_5": round(sum(1 / rank for rank in ranks if rank) / len(ranks), 6),
        "queries_without_annotated_target": unpaired,
        "answered_without_annotated_target": answered_unpaired,
        "answer_rate_without_annotated_target": round(answered_unpaired / unpaired, 6) if unpaired else None,
    }


def permutation_control(inputs, predictions, gold, observed_hits):
    """Shuffle annotated target sets among queries of equal length and gold cardinality."""
    groups = defaultdict(list)
    for query, accepted in gold.items():
        if accepted:
            groups[len(inputs["evaluation"][query]), len(accepted)].append(query)
    movable = [queries for queries in groups.values() if len(queries) > 1]
    static_hits = sum(
        bool(gold[queries[0]].intersection(predictions.get(queries[0], [])))
        for queries in groups.values() if len(queries) == 1
    )
    rng = random.Random(NULL_SEED)
    hits = []
    for _ in range(NULL_DRAWS):
        count = static_hits
        for queries in movable:
            shuffled = [gold[query] for query in queries]
            rng.shuffle(shuffled)
            count += sum(
                bool(accepted.intersection(predictions.get(query, [])))
                for query, accepted in zip(queries, shuffled)
            )
        hits.append(count)
    exceedances = sum(count >= observed_hits for count in hits)
    return {
        "draws": NULL_DRAWS,
        "seed": NULL_SEED,
        "mean_top_5_hits": round(sum(hits) / NULL_DRAWS, 6),
        "max_top_5_hits": max(hits),
        "draws_at_least_observed": exceedances,
        "conditional_tail_fraction": round((1 + exceedances) / (1 + NULL_DRAWS), 6),
        "queries_in_shufflable_strata": sum(map(len, movable)),
    }


def evaluate(dataset, inputs, gold, external):
    predictions = pattern_baseline(inputs) if external is None else external
    validate_predictions(inputs, predictions)
    metrics = score(predictions, gold)
    # Demonstrate that conditional retrieval scores alone cannot detect forced guesses on unpaired queries.
    oracle = {query: [min(accepted)] for query, accepted in gold.items() if accepted}
    default_target = next(iter(inputs["targets"]))
    forced_oracle = {query: oracle.get(query, [default_target]) for query in gold}
    return {
        "filename": DATASETS[dataset][0],
        "sha256": DATASETS[dataset][1],
        "dev_types": len(inputs["dev"]),
        "evaluation_types": len(inputs["evaluation"]),
        "target_types": len(inputs["targets"]),
        "paired_queries_with_multiple_gold_targets": sum(len(targets) > 1 for targets in gold.values()),
        "retrieval": metrics,
        "permuted_gold_control": permutation_control(inputs, predictions, gold, metrics["top_5_hits"]),
        "gold_informed_metric_audit": {
            "abstaining_oracle": score(oracle, gold),
            "forced_prediction_oracle": score(forced_oracle, gold),
        },
    }


def unique_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON object key in predictions")
    return result


def render(data):
    return json.dumps(data, indent=2, sort_keys=True) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=Path, help="directory containing the two pinned .cog files")
    parser.add_argument("--export-inputs", type=Path, help="write gold-free model inputs to this local JSON file")
    parser.add_argument("--predictions", type=Path, help="score external rankings JSON instead of the built-in baseline")
    args = parser.parse_args()
    try:
        external = None
        if args.predictions is not None:
            external = json.loads(args.predictions.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
            if not isinstance(external, dict) or external.keys() != DATASETS.keys():
                raise ValueError(f"predictions must contain exactly these datasets: {', '.join(DATASETS)}")
        inputs_by_dataset, results = {}, {}
        for dataset in DATASETS:
            inputs, gold = benchmark_inputs(dataset, *load_corpus(dataset, args.data_dir))
            inputs_by_dataset[dataset] = inputs
            predictions = None if external is None else external[dataset]
            if external is not None and predictions is None:
                raise ValueError(f"{dataset}: expected a prediction object, got null")
            results[dataset] = evaluate(dataset, inputs, gold, predictions)
        if args.export_inputs is not None:
            args.export_inputs.write_bytes(render(inputs_by_dataset).encode("utf-8"))
    except (OSError, ValueError, csv.Error) as exc:
        parser.exit(2, f"{parser.prog}: {exc}\n")
    output = render({
        "protocol": PROTOCOL,
        "neurodecipher_revision": REVISION,
        "rankings": "repeat_pattern_and_length" if external is None else "external",
        "datasets": results,
    })
    sys.stdout.buffer.write(output.encode("utf-8"))


if __name__ == "__main__":
    main()
