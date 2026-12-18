#!/usr/bin/env python3
"""Independent exact replay of the fixed-scheme JSON and executable circuits.

Uses only the standard library. No optimizer code is imported, and no numerical
sampling substitutes for the complete symbolic polynomial identity check.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
import copy
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFAULT_INPUT = HERE.parent / "aghilliotti-integral-rank48-residual-reduction" / "integral-repair49.json"
PINNED_INPUT_SHA256 = "81258788e039f1693161bc58b91539b8d03b9dbcdd572381180315ab81e87f86"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add(left, right, sign=1):
    result = dict(left)
    for key, value in right.items():
        result[key] = result.get(key, 0) + sign * value
        if not result[key]:
            del result[key]
    return result


def multiply(left, right):
    result = {}
    for k1, v1 in left.items():
        for k2, v2 in right.items():
            key = tuple(sorted(k1 + k2))
            result[key] = result.get(key, 0) + v1 * v2
    return {k: v for k, v in result.items() if v}


def expected_product(i, j):
    return {tuple(sorted((f"a{i}{k}", f"b{k}{j}"))): 1 for k in range(4)}


def verify_graph(source, circuit):
    require(circuit.get("format") == "integer-bilinear-ssa-v1", "Unknown circuit format")
    require(circuit.get("shape") == [4, 4, 4], "Wrong circuit shape")
    require(circuit.get("input_sha256") == PINNED_INPUT_SHA256, "Wrong circuit input hash")
    want_inputs = {name: [f"{name.lower()}{i}{j}" for i in range(4) for j in range(4)] for name in ("A", "B")}
    require(circuit.get("inputs") == want_inputs, "Wrong circuit input names/order")
    linear, polynomials = {"zero": {}}, {"zero": {}}
    for names in want_inputs.values():
        for name in names:
            linear[name] = {name: 1}
            polynomials[name] = {(name,): 1}
    counts = Counter()
    products = []
    factors_u, factors_v = [], []
    plusminus_stages = Counter()
    for item in circuit["instructions"]:
        require(isinstance(item, list) and len(item) == 4 and all(type(v) is str for v in item), "Malformed instruction")
        dst, op, x, y = item
        require(dst not in linear, "SSA destination redefined")
        require(x in linear and y in linear, "Non-topological/unknown operand")
        require(op in ("+", "-", "*"), "Unsupported arithmetic operation")
        counts[op] += 1
        if op == "*":
            require(all(k in want_inputs["A"] for k in linear[x]), "Left product factor is not A-linear")
            require(all(k in want_inputs["B"] for k in linear[y]), "Right product factor is not B-linear")
            require(len(products) < 49, "Too many bilinear products")
            index = len(products)
            require(x == circuit["left_factor_nodes"][index] and y == circuit["right_factor_nodes"][index], "Factor metadata differs from executed operands")
            products.append(dst)
            factors_u.append([linear[x].get(name, 0) for name in want_inputs["A"]])
            factors_v.append([linear[y].get(name, 0) for name in want_inputs["B"]])
            linear[dst] = {dst: 1}
            polynomials[dst] = multiply(polynomials[x], polynomials[y])
        else:
            value = add(linear[x], linear[y], 1 if op == "+" else -1)
            all_keys = set(linear[x]) | set(linear[y])
            require(all(key in want_inputs["A"] or key in want_inputs["B"] or key in products for key in all_keys), "Unknown linear basis symbol")
            categories = set("U" if key in want_inputs["A"] else "V" if key in want_inputs["B"] else "W" for key in all_keys)
            require(len(categories) == 1, "Addition mixes input/product stages or has two zero operands")
            plusminus_stages[next(iter(categories))] += 1
            linear[dst] = value
            polynomials[dst] = add(polynomials[x], polynomials[y], 1 if op == "+" else -1)
    require(len(products) == 49 and products == circuit["product_nodes"], "Wrong product list")
    require(len(circuit["outputs"]) == 4 and all(len(row) == 4 for row in circuit["outputs"]), "Wrong output dimensions")
    output_nodes = [name for row in circuit["outputs"] for name in row]
    require(all(name in linear for name in output_nodes), "Unknown output node")
    output_forms = []
    for i, name in enumerate(output_nodes):
        require(all(k in products for k in linear[name]), "Output is not a product-linear form")
        output_forms.append([linear[name].get(product, 0) for product in products])
        require(polynomials[name] == expected_product(i // 4, i % 4), f"Polynomial identity fails at C[{i // 4}][{i % 4}]")
    recovered = {"m": 4, "k": 4, "n": 4}
    for key, rows in (("U", factors_u), ("V", factors_v), ("W", list(map(list, zip(*output_forms))))):
        recovered[key] = [[row[4 * i:4 * i + 4] for i in range(4)] for row in rows]
        require(recovered[key] == source[key], f"Recovered {key} differs from the pinned decomposition")
    measured = {
        "left_add_sub": plusminus_stages["U"],
        "right_add_sub": plusminus_stages["V"],
        "output_add_sub": plusminus_stages["W"],
        "add_sub": counts["+"] + counts["-"],
        "bilinear_multiplications": counts["*"],
        "zero_minus_negations_included": sum(op == "-" and x == "zero" for _, op, x, _ in circuit["instructions"]),
    }
    require(measured == circuit["counts"], "Reported arithmetic counts do not equal executed instructions")
    return recovered, measured


class CountedPolynomial:
    counts = Counter()

    def __init__(self, terms):
        self.terms = terms

    @staticmethod
    def coerce(value):
        if isinstance(value, CountedPolynomial):
            return value.terms
        require(type(value) is int and value == 0, "Generated circuit used an unexpected constant")
        return {}

    def __add__(self, other):
        type(self).counts["+"] += 1
        return type(self)(add(self.terms, self.coerce(other)))

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        type(self).counts["-"] += 1
        return type(self)(add(self.terms, self.coerce(other), -1))

    def __rsub__(self, other):
        type(self).counts["-"] += 1
        return type(self)(add(self.coerce(other), self.terms, -1))

    def __mul__(self, other):
        type(self).counts["*"] += 1
        return type(self)(multiply(self.terms, self.coerce(other)))


def verify_executable(path, measured):
    """Execute the delivered function in an exact polynomial ring and count ops."""
    tree = ast.parse(path.read_text())
    binary_ops = Counter(type(n.op).__name__ for n in ast.walk(tree) if isinstance(n, ast.BinOp))
    require(set(binary_ops) <= {"Add", "Sub", "Mult"}, "Generated function uses uncounted operator types")
    require(not any(isinstance(n, ast.UnaryOp) for n in ast.walk(tree)), "Generated function has hidden unary arithmetic")
    require(binary_ops["Add"] + binary_ops["Sub"] == measured["add_sub"], "Generated source add/sub count differs")
    require(binary_ops["Mult"] == measured["bilinear_multiplications"], "Generated source multiply count differs")
    spec = importlib.util.spec_from_file_location("checked_generated_circuit", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    matrices = [[[CountedPolynomial({(f"{label}{i}{j}",): 1}) for j in range(4)] for i in range(4)] for label in ("a", "b")]
    CountedPolynomial.counts = Counter()
    result = module.multiply4x4(*matrices)
    require(len(result) == 4 and all(len(row) == 4 for row in result), "Executable output shape differs")
    for i in range(4):
        for j in range(4):
            require(isinstance(result[i][j], CountedPolynomial) and result[i][j].terms == expected_product(i, j), "Executable polynomial identity fails")
    actual = CountedPolynomial.counts
    require(actual["+"] + actual["-"] == measured["add_sub"] and actual["*"] == 49, "Executed operation count differs")
    return dict(actual)


def rename_products(circuit):
    renamed = copy.deepcopy(circuit)
    mapping = {name: f"aProduct{i}" for i, name in enumerate(circuit["product_nodes"])}
    renamed["instructions"] = [[mapping.get(dst, dst), op, mapping.get(x, x), mapping.get(y, y)]
                               for dst, op, x, y in renamed["instructions"]]
    renamed["product_nodes"] = [mapping[name] for name in renamed["product_nodes"]]
    renamed["outputs"] = [[mapping.get(name, name) for name in row] for row in renamed["outputs"]]
    return renamed


def negative_controls(source, circuit):
    malformed = []
    wrong_count = copy.deepcopy(circuit)
    wrong_count["counts"]["add_sub"] += 1
    malformed.append(("incorrect_count", wrong_count))
    broken = copy.deepcopy(circuit)
    op = broken["instructions"][-1][1]
    require(op in ("+", "-"), "Expected final linear instruction")
    broken["instructions"][-1][1] = "-" if op == "+" else "+"
    malformed.append(("flipped_output_operation", broken))
    duplicate = copy.deepcopy(circuit)
    duplicate["instructions"].append(duplicate["instructions"][-1])
    malformed.append(("redefined_ssa_destination", duplicate))
    renamed = rename_products(circuit)
    verify_graph(source, renamed)  # Product names must not affect valid stage counts.
    renamed["counts"]["left_add_sub"] += renamed["counts"]["output_add_sub"]
    renamed["counts"]["output_add_sub"] = 0
    malformed.append(("renamed_products_forged_stage_counts", renamed))
    results = []
    for label, candidate in malformed:
        try:
            verify_graph(source, candidate)
        except (ValueError, KeyError, IndexError) as error:
            results.append({"case": label, "rejected": True, "reason": str(error)})
        else:
            raise ValueError(f"Checker accepted negative control: {label}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=HERE)
    parser.add_argument("--input", type=Path, default=DEFAULT_INPUT)
    parser.add_argument("--write-report", action="store_true")
    args = parser.parse_args()
    source_bytes = args.input.read_bytes()
    require(hashlib.sha256(source_bytes).hexdigest() == PINNED_INPUT_SHA256, "Pinned source digest mismatch")
    source = json.loads(source_bytes)
    report = {"input_sha256": PINNED_INPUT_SHA256, "polynomial_coefficient_checks_per_circuit": 4096,
              "arithmetic": "integer polynomials, no random numerical identity tests", "circuits": {}}
    for name in ("direct-circuit", "circuit"):
        path = args.directory / f"{name}.json"
        raw = path.read_bytes()
        circuit = json.loads(raw)
        recovered, measured = verify_graph(source, circuit)
        executed = verify_executable(args.directory / f"{name.replace('-', '_')}.py", measured)
        controls = negative_controls(source, circuit)
        report["circuits"][name] = {"sha256": hashlib.sha256(raw).hexdigest(), "counts": measured,
            "executed_python_operations": executed, "exact_source_forms_recovered": True,
            "complete_polynomial_identity": True, "renamed_product_labels_preserve_stage_counts": True,
            "negative_controls": controls}
        if name == "circuit" and args.write_report:
            (args.directory / "tensor-from-circuit.json").write_text(json.dumps(recovered, indent=2) + "\n")
    report["saved_add_sub"] = report["circuits"]["direct-circuit"]["counts"]["add_sub"] - report["circuits"]["circuit"]["counts"]["add_sub"]
    if args.write_report:
        (args.directory / "verification-results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
