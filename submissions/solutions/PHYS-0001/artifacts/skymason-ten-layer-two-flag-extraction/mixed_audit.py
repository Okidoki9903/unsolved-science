"""Compare a backward physical-circuit model to two independent Stim calculations."""

import argparse
from math import isfinite
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path

import stim

from literal_transfer import literal_signatures, output_index


def as_mask(values):
    mask = 0
    for index in values:
        mask ^= 1 << int(index)
    return mask


def bits(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low


def comparison(actual, expected):
    """Compare every nonzero direction and its independent parity-flip rate."""
    missing = sum(key not in actual for key in expected)
    extra = sum(key not in expected for key in actual)
    worst = 0.0
    for key, p in actual.items():
        if key in expected:
            difference = abs(p - expected[key])
            if not isfinite(difference):
                raise ValueError("Non-finite error probability")
            worst = max(worst, difference)
    result = {
        "literal_unique": len(actual),
        "reference_unique": len(expected),
        "missing_from_literal": missing,
        "only_literal": extra,
        "max_abs_rate_difference": worst,
    }
    if missing or extra or worst > 1e-12:
        raise ValueError(f"Error-signature comparison failed: {result}")
    return result


def projected_original(circuit, order, num_observables):
    """Flatten Stim's original detector-error model and keep selected outputs."""
    detmap = {int(old): 1 << (num_observables + j) for j, old in enumerate(order)}
    model = circuit.detector_error_model(decompose_errors=False, approximate_disjoint_errors=False)
    probabilities = {}
    for instruction in model.flattened():
        if instruction.type in ("detector", "logical_observable"):
            continue
        if instruction.type != "error":
            raise ValueError("Unexpected detector-model instruction")
        mask = 0
        for target in instruction.targets_copy():
            if target.is_relative_detector_id():
                mask ^= detmap.get(target.val, 0)
            elif target.is_logical_observable_id():
                mask ^= 1 << target.val
            elif not target.is_separator():
                raise ValueError("Unexpected detector-model target")
        if mask:
            old = probabilities.get(mask, 0.0)
            probabilities[mask] = old + (1 - 2 * old) * instruction.args_copy()[0]
    return probabilities


def append_final_observables(circuit, record_indices, observable_rows):
    """Add terminal Pauli parity products to a copy of the literal circuit."""
    if circuit.num_observables:
        raise ValueError("The input circuit already contains observables")
    output = circuit.copy()
    for i, row in enumerate(observable_rows):
        targets = [stim.target_rec(record_indices[q] - circuit.num_measurements) for q in row]
        output.append("OBSERVABLE_INCLUDE", targets, i)
    return output


def toy_controls():
    cases = [
        (
            "two_sectors",
            stim.Circuit("""
                R 0
                RX 1
                CX 0 1
                DEPOLARIZE2(0.008) 0 1
                M(0.004) 0
                DETECTOR rec[-1]
                MX(0.013) 1
                DETECTOR rec[-1]
            """),
            ["Z", "X"],
            [1, 0],
        ),
        (
            "repeated_measurements_and_resets",
            stim.Circuit("""
                R 0
                X_ERROR(0.012) 0
                M(0.003) 0
                X_ERROR(0.02) 0
                M(0.005) 0
                DETECTOR rec[-1] rec[-2]
                RX 1
                Z_ERROR(0.014) 1
                MX 1
                R 1
                Y_ERROR(0.026) 1
                M 1
                DETECTOR rec[-1]
            """),
            ["Z", "Z"],
            [1, 0],
        ),
        (
            "four_independent_pauli_components",
            stim.Circuit("""
                RX 0 1
                R 2 3
                CX 0 2 1 3
                DEPOLARIZE1(0.036) 0
                DEPOLARIZE2(0.043) 0 1
                CX 0 2 1 3
                MX 0 1
                M 2 3
                DETECTOR rec[-1] rec[-4]
                DETECTOR rec[-2] rec[-3]
            """),
            ["X", "X", "Z", "Z"],
            [0, 1],
        ),
    ]
    results = {}
    for name, circuit, axes, order in cases:
        n = len(axes)
        literal, _, ranks = literal_signatures(circuit, order, n, axes, return_counts=True)
        records = output_index(circuit, order, n, axes).data_measurement_records
        # All individual raw outcomes in these controls are deterministic in
        # the ideal circuit, so each can be exposed directly to Stim.
        original = append_final_observables(circuit, records, [[q] for q in range(n)])
        result = comparison(literal, projected_original(original, order, n))
        result["depolarizing_input_bits_and_output_rank"] = ranks
        results[name] = result
    return results


def data_model_comparison(circuit, order, n, basis, reference):
    literal, counts, ranks = literal_signatures(circuit, order, n, basis, return_counts=True)
    forward = reference(circuit, order, n, basis)
    packed = {
        (as_mask(detectors) << n) | as_mask(data): p
        for (detectors, data), p in forward.items()
    }
    del forward
    result = comparison(literal, packed)
    result.update(
        literal_physical_operands=counts,
        depolarizing_input_bits_and_output_rank=ranks,
        retained_detectors=len(order),
        terminal_data_axes=n,
    )
    return result


def echelon(rows):
    pivot_rows = {}
    for word in rows:
        while word:
            pivot = word.bit_length() - 1
            if pivot not in pivot_rows:
                pivot_rows[pivot] = word
                break
            word ^= pivot_rows[pivot]
    return pivot_rows


def canonical_observables(n, checks, stabilizers):
    """Build all k terminal parity products for the CSS logical quotient.

    Forgetting the pivot columns of the checks is an isomorphism from the
    check kernel onto its free coordinates. Mod out the projected stabilizer
    span in these coordinates. The resulting standard coordinates label errors.
    """
    check_pivots = echelon(as_mask(row) for row in checks)
    stab_rows = [as_mask(row) for row in stabilizers]
    keep = ((1 << n) - 1) ^ as_mask(check_pivots)
    projected = echelon(row & keep for row in stab_rows)
    if len(projected) != len(echelon(stab_rows)):
        raise ValueError("Stabilizer projection is not injective")

    logical_sites = keep ^ as_mask(projected)
    independent = {q: index for index, q in enumerate(bits(logical_sites))}
    labels = [0] * n
    for q in range(n):
        if q in independent:
            labels[q] = 1 << independent[q]
        elif q in projected:
            # Every other set bit in a pivot row is smaller than q.
            for j in bits(projected[q] ^ (1 << q)):
                labels[q] ^= labels[j]
    for row in stab_rows:
        parity = 0
        for q in bits(row):
            parity ^= labels[q]
        if parity:
            raise ValueError("A logical parity is nonzero on a stabilizer")
    observables = [[] for _ in independent]
    for q, label in enumerate(labels):
        for j in bits(label):
            observables[j].append(q)
    return labels, observables


def true_logical_comparison(circuit, order, n, basis, hx, hz):
    checks, stabilizers = (hx, hz) if basis == "X" else (hz, hx)
    labels, observables = canonical_observables(n, checks, stabilizers)
    k = len(observables)
    records = output_index(circuit.flattened(), order, n, basis).data_measurement_records
    original = append_final_observables(circuit, records, observables)
    expected = projected_original(original, order, k)

    full = literal_signatures(circuit, order, n, basis)
    projected = {}
    data_mask = (1 << n) - 1
    for signature, p in full.items():
        logical = 0
        for q in bits(signature & data_mask):
            logical ^= labels[q]
        packed = ((signature >> n) << k) | logical
        if packed:
            old = projected.get(packed, 0.0)
            projected[packed] = old + (1 - 2 * old) * p
    result = comparison(projected, expected)
    result.update(n=n, logical_axes=k, detectors=len(order))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("model_audit_receipt.json"))
    args = parser.parse_args()

    # The public study distributes these two modules beside this file.
    from parallel_circuit import memory
    from physical_dem import physical_signatures

    rounds = 4
    schedules = ("parallel", "serial", "padded")
    cases = (
        ("forward_calibration_all_raw_data", (1, 10), schedules, 0.001),
        ("original_stim_all_logicals", (1, 5, 6, 10), schedules, 0.008),
        ("original_stim_all_logicals_all_detectors", (1,), ("parallel",), 0.008),
    )
    receipt = {
        "stim": version("stim"),
        "rounds": rounds,
        "absolute_probability_tolerance": 1e-12,
        "passed": False,
        "missing_signatures": 0,
        "extra_signatures": 0,
        "toy_controls": toy_controls(),
        "row_columns": [
            "period", "memory_basis", "schedule", "physical_data_qubits",
            "retained_detectors", "labeled_logical_axes", "distinct_nonzero_signatures",
            "maximum_absolute_probability_difference", "physical_stim_circuit_sha256",
        ],
        "comparisons": {},
    }

    def save():
        args.output.write_text(json.dumps(receipt, indent=2) + "\n")

    for name, periods, schemes, p in cases:
        group = {"noise_probability": p, "rows": []}
        receipt["comparisons"][name] = group
        for t in periods:
            for schedule in schemes:
                for basis in ("X", "Z"):
                    circuit, order, hx, hz = memory(t, basis, p, rounds, schedule)
                    n = 5 * len(hx) // 2
                    if name == "forward_calibration_all_raw_data":
                        result = data_model_comparison(circuit, order, n, basis, physical_signatures)
                        num_logicals = 0
                    else:
                        if name == "original_stim_all_logicals_all_detectors":
                            order = list(range(circuit.num_detectors))
                        result = true_logical_comparison(circuit, order, n, basis, hx, hz)
                        num_logicals = result["logical_axes"]

                    group["rows"].append([
                        t, basis, schedule, n, len(order), num_logicals,
                        result["literal_unique"], result["max_abs_rate_difference"],
                        sha256(str(circuit).encode()).hexdigest(),
                    ])
                    print(name, t, schedule, basis, result["literal_unique"],
                          result["max_abs_rate_difference"], flush=True)
                    save()
    receipt["passed"] = True
    save()


if __name__ == "__main__":
    main()
