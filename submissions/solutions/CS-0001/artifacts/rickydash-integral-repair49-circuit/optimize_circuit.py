#!/usr/bin/env python3
"""Bounded, exact add/sub CSE for one pinned integer 4x4 bilinear scheme.

No multiplication-rank or global addition-optimality claim is made.  Arithmetic
instructions, including a possible 0-x negation, are counted explicitly.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import time

INPUT_SHA256 = "81258788e039f1693161bc58b91539b8d03b9dbcdd572381180315ab81e87f86"
HERE = Path(__file__).resolve().parent
DEFAULT_INPUT = HERE.parent / "aghilliotti-integral-rank48-residual-reduction" / "integral-repair49.json"


def load_input(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != INPUT_SHA256:
        raise ValueError("Input bytes differ from pinned integral-repair49.json")
    data = json.loads(raw)
    if (data["m"], data["k"], data["n"]) != (4, 4, 4):
        raise ValueError("Expected 4x4 dimensions")
    flat = {}
    for key in ("U", "V", "W"):
        matrices = data[key]
        if len(matrices) != 49 or any(len(m) != 4 or any(len(r) != 4 for r in m) for m in matrices):
            raise ValueError("Expected 49 4x4 factor matrices")
        rows = [[v for row in m for v in row] for m in matrices]
        if any(type(v) is not int for row in rows for v in row):
            raise ValueError("Expected exact integer coefficients")
        flat[key] = rows
    flat["W"] = list(map(list, zip(*flat["W"])))
    return data, flat


def _pairs(form):
    items = sorted(form.items())
    for pos, (i, ci) in enumerate(items):
        if abs(ci) >= 2:
            yield (i, i, 1), abs(ci) // 2
        for j, cj in items[pos + 1:]:
            yield (i, j, 1 if ci * cj > 0 else -1), min(abs(ci), abs(cj))


def _take_pair(form, pair, newvar):
    i, j, relation = pair
    ci, cj = form.get(i, 0), form.get(j, 0)
    if not ci or not cj:
        return
    if i == j:
        amount = abs(ci) // 2
        if not amount:
            return
        signed = amount if ci > 0 else -amount
        form[i] -= 2 * signed
    else:
        if (1 if ci * cj > 0 else -1) != relation:
            return
        amount = min(abs(ci), abs(cj))
        signed = amount if ci > 0 else -amount
        form[i] -= signed
        form[j] -= relation * signed
    for index in (i, j):
        if form.get(index) == 0:
            form.pop(index, None)
    form[newvar] = signed


def greedy(rows, seed, near_best=0):
    """Extract signed pairs used at least twice; all candidate choice is seeded."""
    rng = random.Random(seed)
    ninputs = len(rows[0])
    forms = [{i: c for i, c in enumerate(row) if c} for row in rows]
    definitions = []
    while True:
        counts = Counter()
        for form in forms:
            for pair, amount in _pairs(form):
                counts[pair] += amount
        best = max(counts.values(), default=0)
        if best < 2:
            break
        cutoff = max(2, best - near_best)
        candidates = sorted(pair for pair, count in counts.items() if count >= cutoff)
        pair = candidates[rng.randrange(len(candidates))]
        newvar = ninputs + len(definitions)
        for form in forms:
            _take_pair(form, pair, newvar)
        definitions.append(pair)
    return definitions, forms


def materialize(ninputs, definitions, forms):
    """Return explicit local SSA binary +/- operations and output aliases.

    Variable -1 is the constant zero. Copies and aliases are free. Every other
    operation, including doubling and zero-minus-x, is an explicit instruction.
    """
    operations = []
    for i, j, relation in definitions:
        operations.append(["+" if relation == 1 else "-", i, j])
    outputs = []
    negations = {}
    for form in forms:
        positive = [i for i, c in sorted(form.items()) for _ in range(max(c, 0))]
        negative = [i for i, c in sorted(form.items()) for _ in range(max(-c, 0))]
        if positive:
            current = positive.pop(0)
        elif negative:
            first = negative.pop(0)
            if first not in negations:
                negations[first] = ninputs + len(operations)
                operations.append(["-", -1, first])
            current = negations[first]
        else:
            current = -1
        for op, indices in (("+", positive), ("-", negative)):
            for index in indices:
                operations.append([op, current, index])
                current = ninputs + len(operations) - 1
        outputs.append(current)
    return operations, outputs


def direct(rows):
    """Each form evaluated independently; 2x, 3x, 4x use minimum add chains.

    These are the only coefficient magnitudes in the pinned input. No temporary
    is shared across different target forms. Signs enter binary sums directly.
    """
    ninputs = len(rows[0])
    operations, outputs = [], []
    for row in rows:
        positive, negative = [], []
        for index, coefficient in enumerate(row):
            magnitude = abs(coefficient)
            if not magnitude:
                continue
            if magnitude > 4:
                raise ValueError("Direct baseline only specifies magnitudes through 4")
            current = index
            if magnitude >= 2:
                operations.append(["+", index, index])
                current = ninputs + len(operations) - 1
            if magnitude >= 3:
                operations.append(["+", current, index if magnitude == 3 else current])
                current = ninputs + len(operations) - 1
            (positive if coefficient > 0 else negative).append(current)
        if positive:
            current = positive.pop(0)
        elif negative:
            operations.append(["-", -1, negative.pop(0)])
            current = ninputs + len(operations) - 1
        else:
            current = -1
        for op, indices in (("+", positive), ("-", negative)):
            for index in indices:
                operations.append([op, current, index])
                current = ninputs + len(operations) - 1
        outputs.append(current)
    return operations, outputs


def check_linear(rows, operations, outputs):
    """Generator-internal dense integer replay of every local instruction."""
    ninputs = len(rows[0])
    values = [[int(i == j) for j in range(ninputs)] for i in range(ninputs)]
    zero = [0] * ninputs
    for op, left, right in operations:
        if op not in ("+", "-") or left < -1 or right < -1 or max(left, right) >= len(values):
            raise ValueError("Invalid/non-topological linear instruction")
        x, y = (zero if left == -1 else values[left]), (zero if right == -1 else values[right])
        values.append([a + b if op == "+" else a - b for a, b in zip(x, y)])
    got = [zero if index == -1 else values[index] for index in outputs]
    if got != rows:
        raise ValueError("Linear circuit does not reconstruct pinned coefficient forms")


def transpose_linear(ninputs, operations, outputs):
    """Transpose a linear circuit by exact reverse accumulation.

    A signed alias is only bookkeeping: every sign is eventually absorbed into
    a binary subtraction or emitted as an explicit 0-x output instruction.
    """
    new_ninputs = len(outputs)
    adjoints = [Counter() for _ in range(ninputs + len(operations))]
    for i, node in enumerate(outputs):
        if node != -1:
            adjoints[node][i] += 1
    new_operations = []
    new_outputs = []

    def accumulate(form):
        positive = [i for i, c in sorted(form.items()) for _ in range(max(c, 0))]
        negative = [i for i, c in sorted(form.items()) for _ in range(max(-c, 0))]
        if positive:
            current, sign = positive.pop(0), 1
        elif negative:
            positive, negative = negative, []
            current, sign = positive.pop(0), -1
        else:
            return 1, -1
        for op, indices in (("+", positive), ("-", negative)):
            for index in indices:
                new_operations.append([op, current, index])
                current = new_ninputs + len(new_operations) - 1
        return sign, current

    for node in range(len(adjoints) - 1, ninputs - 1, -1):
        sign, value = accumulate(adjoints[node])
        if value == -1:
            continue
        op, x, y = operations[node - ninputs]
        if x != -1:
            adjoints[x][value] += sign
        if y != -1:
            adjoints[y][value] += sign if op == "+" else -sign
    for node in range(ninputs):
        sign, value = accumulate(adjoints[node])
        if sign == -1 and value != -1:
            new_operations.append(["-", -1, value])
            value = new_ninputs + len(new_operations) - 1
        new_outputs.append(value)
    return new_operations, new_outputs


def global_circuit(stages):
    inputs_a = [f"a{i}{j}" for i in range(4) for j in range(4)]
    inputs_b = [f"b{i}{j}" for i in range(4) for j in range(4)]
    instructions = []
    stage_outputs = {}

    def emit(prefix, inputs, operations, outputs):
        names = list(inputs)
        for op, i, j in operations:
            dst = f"{prefix}{len(names) - len(inputs)}"
            instructions.append([dst, op, "zero" if i == -1 else names[i], "zero" if j == -1 else names[j]])
            names.append(dst)
        return ["zero" if i == -1 else names[i] for i in outputs]

    for key, prefix, inputs in (("U", "u", inputs_a), ("V", "v", inputs_b)):
        operations, outputs = stages[key]
        stage_outputs[key] = emit(prefix, inputs, operations, outputs)
    products = []
    for i, (x, y) in enumerate(zip(stage_outputs["U"], stage_outputs["V"])):
        name = f"p{i}"
        instructions.append([name, "*", x, y])
        products.append(name)
    operations, outputs = stages["W"]
    stage_outputs["W"] = emit("w", products, operations, outputs)
    counts = {key: len(stages[key][0]) for key in ("U", "V", "W")}
    return {
        "format": "integer-bilinear-ssa-v1",
        "shape": [4, 4, 4],
        "input_sha256": INPUT_SHA256,
        "arithmetic_model": "Each binary +, -, or * costs one. Copy/alias and the ring constant zero are free. No uncounted scaling or negation.",
        "inputs": {"A": inputs_a, "B": inputs_b},
        "instructions": instructions,
        "left_factor_nodes": stage_outputs["U"],
        "right_factor_nodes": stage_outputs["V"],
        "product_nodes": products,
        "outputs": [stage_outputs["W"][4 * i:4 * i + 4] for i in range(4)],
        "counts": {"left_add_sub": counts["U"], "right_add_sub": counts["V"], "output_add_sub": counts["W"],
                   "add_sub": sum(counts.values()), "bilinear_multiplications": len(products),
                   "zero_minus_negations_included": sum(op == "-" and x == "zero" for _, op, x, _ in instructions)},
    }


def write_python(circuit, path):
    lines = ['"""Generated exact 4x4 matrix-product circuit; see circuit.json and README.md."""', "", "def multiply4x4(A, B):", "    zero = 0"]
    for matrix, names in circuit["inputs"].items():
        for index, name in enumerate(names):
            lines.append(f"    {name} = {matrix}[{index // 4}][{index % 4}]")
    for dst, op, x, y in circuit["instructions"]:
        lines.append(f"    {dst} = {x} {op} {y}")
    lines.append("    return [")
    for row in circuit["outputs"]:
        lines.append("        [" + ", ".join(row) + "],")
    lines.append("    ]")
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=DEFAULT_INPUT)
    parser.add_argument("--seeds", type=int, default=256)
    parser.add_argument("--output-dir", type=Path, default=HERE)
    args = parser.parse_args()
    if args.seeds < 1 or args.seeds > 2048:
        parser.error("--seeds must be 1..2048")
    _, flat = load_input(args.input)
    best_stages, baseline_stages, receipts = {}, {}, {}
    start = time.monotonic()
    for key in ("U", "V", "W"):
        rows = flat[key]
        baseline = direct(rows)
        check_linear(rows, *baseline)
        baseline_stages[key] = baseline
        best, best_record = None, None
        histogram = Counter()
        for method in (("direct", "transposed") if key == "W" else ("direct",)):
            search_rows = rows if method == "direct" else list(map(list, zip(*rows)))
            for relaxation in (0, 1):
                for seed in range(args.seeds):
                    definitions, forms = greedy(search_rows, seed, relaxation)
                    candidate = materialize(len(search_rows[0]), definitions, forms)
                    if method == "transposed":
                        candidate = transpose_linear(len(search_rows[0]), *candidate)
                    check_linear(rows, *candidate)
                    count = len(candidate[0])
                    histogram[count] += 1
                    if best is None or count < len(best[0]):
                        best = candidate
                        best_record = {"method": method, "seed": seed, "near_best": relaxation,
                                       "shared_pair_nodes": len(definitions), "add_sub": count}
        best_stages[key] = best
        receipts[key] = {"baseline_add_sub": len(baseline[0]), "selected": best_record,
                         "candidate_counts": {str(k): v for k, v in sorted(histogram.items())}}
        print(json.dumps({"stage": key, **receipts[key], "elapsed_seconds": round(time.monotonic() - start, 3)}), flush=True)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    for name, stages in (("circuit", best_stages), ("direct-circuit", baseline_stages)):
        circuit = global_circuit(stages)
        (args.output_dir / f"{name}.json").write_text(json.dumps(circuit, indent=2) + "\n")
        write_python(circuit, args.output_dir / f"{name.replace('-', '_')}.py")
    result = {"input_sha256": INPUT_SHA256, "seed_range_inclusive": [0, args.seeds - 1], "near_best_values": [0, 1],
              "exact_linear_replays": args.seeds * 2 * 4 + 3, "stages": receipts,
              "baseline_add_sub": sum(len(v[0]) for v in baseline_stages.values()),
              "optimized_add_sub": sum(len(v[0]) for v in best_stages.values()),
              "bilinear_multiplications": 49}
    (args.output_dir / "search-results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
