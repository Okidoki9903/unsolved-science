"""Reverse propagation of physical Stim faults to detector and terminal readout flips.

The low n bits of an output mask are flips of the n chosen final data measurements.
Bit n+j is a flip of the jth selected detector. No code geometry is required.
The supported Clifford instructions are the preparation, measurement, and CNOT
instructions used by the memories below, plus deterministic Pauli insertions.
"""

from collections import Counter
from dataclasses import dataclass
from math import expm1, log1p


@dataclass
class OutputIndex:
    masks: list
    data_measurement_records: list


def output_index(flat, order, n, basis, data_qubits=None):
    """Assign output masks to absolute measurement records in one forward pass."""
    order = list(map(int, order))
    if len(set(order)) != len(order) or any(d < 0 or d >= flat.num_detectors for d in order):
        raise ValueError("Invalid or repeated detector ID")
    if data_qubits is None:
        data_qubits = list(range(n))
    if len(data_qubits) != n or len(set(data_qubits)) != n:
        raise ValueError("Each terminal data coordinate needs a unique physical wire")
    basis = [basis] * n if isinstance(basis, str) else list(basis)
    if len(basis) != n or any(b not in ("X", "Z") for b in basis):
        raise ValueError("Every terminal measurement must select X or Z")

    qubit_to_data = {int(q): j for j, q in enumerate(data_qubits)}
    final = [None] * n
    masks = [0] * flat.num_measurements
    marked = {detector: 1 << (n + j) for j, detector in enumerate(order)}
    measured = 0
    detector = 0

    for op in flat:
        if op.name in ("M", "MX"):
            axis = "X" if op.name == "MX" else "Z"
            for target in op.targets_copy():
                if not target.is_qubit_target:
                    raise ValueError("Unsupported measurement operand")
                if target.value in qubit_to_data:
                    final[qubit_to_data[target.value]] = (measured, axis)
                measured += 1
        elif op.name == "DETECTOR":
            if detector in marked:
                for target in op.targets_copy():
                    record = measured + target.value
                    if not target.is_measurement_record_target or not 0 <= record < measured:
                        raise ValueError("Detector refers to an invalid measurement record")
                    masks[record] ^= marked[detector]
            detector += 1

    if measured != flat.num_measurements or detector != flat.num_detectors:
        raise ValueError("Unsupported measurement-producing instruction")
    for j, result in enumerate(final):
        if result is None or result[1] != basis[j]:
            raise ValueError("Terminal data measurement missing or in the wrong basis")
        masks[result[0]] ^= 1 << j
    return OutputIndex(masks, [record for record, _ in final])


def _nonzero_image(generators):
    """Enumerate the nonzero outputs of at most four possibly dependent inputs."""
    pivots = {}
    for word in generators:
        while word:
            leading = word.bit_length() - 1
            if leading not in pivots:
                pivots[leading] = word
                break
            word ^= pivots[leading]
    directions = [0]
    for pivot in pivots.values():
        directions += [old ^ pivot for old in directions]
    return directions[1:], len(pivots)


class ParityEvents:
    def __init__(self):
        self.probabilities = {}
        self.factors = Counter()
        self.local_rank_counts = Counter()

    def add(self, signature, probability):
        if signature and probability:
            old = self.probabilities.get(signature, 0.0)
            self.probabilities[signature] = old + (1.0 - 2.0 * old) * probability

    def depolarize(self, p, axes):
        """Use equal independent parity factors on the local projected Pauli image."""
        m = len(axes)
        directions, rank = _nonzero_image(axes)
        self.local_rank_counts[(m, rank)] += 1
        if not rank or not p:
            return

        # Each nontrivial binary character has bias 1-total. It sees
        # 2**(rank-1) independent factors, each with bias 1-2*rate.
        total = (1 << m) * p / ((1 << m) - 1)
        if rank == 1:
            rate = total / 2
        elif total == 1:
            rate = 0.5
        elif 0 <= total < 1:
            rate = -0.5 * expm1(log1p(-total) / (1 << (rank - 1)))
        else:
            raise ValueError("Depolarizing probability has no shared real independent-factor bias")
        for mask in directions:
            self.add(mask, rate)


def literal_signatures(circuit, order, n, basis, *, data_qubits=None, return_counts=False):
    """Return each nonzero output mask and its independent parity-flip probability."""
    flat = circuit.flattened()
    records = output_index(flat, order, n, basis, data_qubits)
    events = ParityEvents()
    sx = [0] * flat.num_qubits
    sz = [0] * flat.num_qubits
    record_at = flat.num_measurements
    annotations = {"DETECTOR", "OBSERVABLE_INCLUDE", "QUBIT_COORDS", "SHIFT_COORDS", "TICK"}

    for op in reversed(list(flat)):
        gate = op.name
        if gate in annotations or gate in ("X", "Y", "Z", "I"):
            continue
        targets = op.targets_copy()
        if any(not target.is_qubit_target for target in targets):
            raise ValueError("Classical control or unsupported target on " + gate)
        wires = [target.value for target in targets]
        args = op.gate_args_copy()
        p = args[0] if args else 0.0

        if gate in ("M", "MX"):
            # A classical readout fault changes its record only. A premeasurement
            # anticommuting Pauli changes the outcome and continues acting on the
            # projected state. The commuting Pauli becomes an eigenphase.
            for q in reversed(wires):
                record_at -= 1
                output = records.masks[record_at]
                events.add(output, p)
                if gate == "M":
                    sx[q] ^= output
                    sz[q] = 0
                else:
                    sz[q] ^= output
                    sx[q] = 0
        elif gate in ("R", "RX"):
            for q in wires:
                sx[q] = sz[q] = 0
        elif gate == "CX":
            for i in range(len(wires) - 2, -1, -2):
                control, target = wires[i : i + 2]
                sx[control] ^= sx[target]
                sz[target] ^= sz[control]
        elif gate in ("X_ERROR", "Y_ERROR", "Z_ERROR"):
            for q in wires:
                if gate == "X_ERROR":
                    signature = sx[q]
                elif gate == "Z_ERROR":
                    signature = sz[q]
                else:
                    signature = sx[q] ^ sz[q]
                events.add(signature, p)
        elif gate == "DEPOLARIZE1":
            for q in wires:
                events.depolarize(p, (sx[q], sz[q]))
        elif gate == "DEPOLARIZE2":
            for q, r in zip(wires[::2], wires[1::2]):
                events.depolarize(p, (sx[q], sz[q], sx[r], sz[r]))
        else:
            raise ValueError("Unsupported physical gate " + gate)
        arity = 2 if gate in ("CX", "DEPOLARIZE2") else 1
        events.factors[gate] += len(wires) // arity

    if record_at:
        raise ValueError("Forward and backward measurement counts disagree")
    if return_counts:
        ranks = {f"{m}:{r}": count for (m, r), count in events.local_rank_counts.items()}
        return events.probabilities, dict(events.factors), ranks
    return events.probabilities
