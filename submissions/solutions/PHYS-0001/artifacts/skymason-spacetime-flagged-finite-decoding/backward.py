"""Project a four-round flagged CSS memory by propagating Pauli signatures backwards.

The retained axes are all same-basis syndrome differences, the two flags of each
spreading check, and every final physical data bit. Final data supports are kept
before taking any stabilizer quotient.
"""
from math import expm1, log1p

import numpy as np
from scipy.sparse import csc_matrix

from flag_memory import gate_layers, positions


class Signatures:
    def __init__(self, data_count, check_count, rounds, counts):
        self.n = data_count
        self.checks = check_count
        self.rounds = rounds
        self.ndet = (3 * rounds + 1) * check_count
        self.counts = counts

    @staticmethod
    def rate(counts, p):
        """XOR-combine independent factors with the same complete output."""
        reset_or_readout, idle, pair = counts
        log_bias = (
            reset_or_readout * log1p(-2 * p)
            + idle * log1p(-4 * p / 3)
            + 0.5 * pair * log1p(-16 * p / 15)
        )
        return -0.5 * expm1(log_bias)

    def iter_signatures(self, p):
        """Yield (projected detector IDs, actual data IDs, parity-event rate)."""
        data_mask = (1 << self.n) - 1
        for signature, counts in self.counts.items():
            detectors = tuple(positions(signature >> self.n))
            data = tuple(positions(signature & data_mask))
            yield detectors, data, self.rate(counts, p)

    def matrices(self, p):
        detector_indices, detector_offsets = [], [0]
        data_indices, data_offsets = [], [0]
        rates = []
        for detectors, data, rate in self.iter_signatures(p):
            detector_indices.extend(detectors)
            detector_offsets.append(len(detector_indices))
            data_indices.extend(data)
            data_offsets.append(len(data_indices))
            rates.append(rate)

        def sparse_column_matrix(height, indices, offsets):
            return csc_matrix(
                (
                    np.ones(len(indices), dtype=np.uint8),
                    np.asarray(indices, dtype=np.int32),
                    np.asarray(offsets, dtype=np.int32),
                ),
                shape=(height, len(rates)),
            )

        return (
            sparse_column_matrix(self.ndet, detector_indices, detector_offsets),
            sparse_column_matrix(self.n, data_indices, data_offsets),
            np.asarray(rates),
        )


def build_signatures(rows, geom, basis, rounds=4):
    """Mirror the operations and idle locations of flag_memory.build, in reverse."""
    if basis not in ("X", "Z") or rounds < 1:
        raise ValueError("Select an X or Z memory with at least one round")
    check_count = len(rows["X"])
    n = 5 * check_count // 2
    frame = "Z" if basis == "X" else "X"
    wire_count = n + 3 * check_count

    def detector_bit(time, row):
        return 1 << (n + time * check_count + row)

    def flag_bit(time, plane, row):
        return 1 << (n + (rounds + 1 + 2 * time + plane) * check_count + row)

    counts = {}
    reset_or_readout, idle, pair = range(3)

    def add(signature, kind):
        if signature:
            if signature not in counts:
                counts[signature] = [0, 0, 0]
            counts[signature][kind] += 1

    # The low n bits are actual flips of the final physical data readouts.
    # Each flip also changes its incident terminal same-basis check parities.
    sig = [1 << q for q in range(n)] + [0] * (3 * check_count)
    for row_index, row in enumerate(rows[basis]):
        terminal = detector_bit(rounds, row_index)
        for q in positions(row):
            sig[q] ^= terminal
    for q in range(n):
        add(sig[q], reset_or_readout)

    layers = {}
    for side in ("X", "Z"):
        layers[side] = []
        for _, gates in gate_layers(side, 2, geom[side]):
            used = {wire for operands in gates for wire in operands}
            idle_wires = [q for q in range(wire_count) if q not in used]
            layers[side].append((gates, idle_wires))

    for time in reversed(range(rounds)):
        for side in ("Z", "X"):
            # Data idle during ancilla readout. Ancillas are reset between
            # phases, so a new pair of measurement signatures replaces the old.
            for q in range(n):
                add(sig[q], idle)
            for row in range(check_count):
                ancilla = n + row
                same_syndrome = detector_bit(time, row) ^ detector_bit(time + 1, row)
                sig[ancilla] = same_syndrome if side == basis else 0
                add(sig[ancilla], reset_or_readout)
                for plane in range(2):
                    flag = n + (1 + plane) * check_count + row
                    sig[flag] = flag_bit(time, plane, row) if side == frame else 0
                    add(sig[flag], reset_or_readout)

            for gates, idle_wires in reversed(layers[side]):
                for q in idle_wires:
                    add(sig[q], idle)
                for control, target in gates:
                    # Each nonzero two-bit marginal mask has probability 4p/15.
                    # Three independent XOR factors with bias sqrt(1-16p/15)
                    # on these three masks give precisely this distribution.
                    add(sig[control], pair)
                    add(sig[target], pair)
                    add(sig[control] ^ sig[target], pair)
                for control, target in gates:
                    if frame == "X":
                        sig[control] ^= sig[target]
                    else:
                        sig[target] ^= sig[control]

            for q in range(n):
                add(sig[q], idle)  # data idle during ancilla preparation
            if side == basis:
                for q in range(n, n + check_count):
                    add(sig[q], reset_or_readout)
            else:
                for q in range(n + check_count, wire_count):
                    add(sig[q], reset_or_readout)

    for q in range(n):
        add(sig[q], reset_or_readout)  # initial product data preparation
    return Signatures(n, check_count, rounds, counts)


def exact_model(rows, geom, basis, p, rounds=4):
    model = build_signatures(rows, geom, basis, rounds)
    return (*model.matrices(p), model)
