"""Paired four-round CSS decoder pilot with exact local two-flag posteriors.

Run with backward.py, family.py, flag_memory.py, block_readout.py and physical_dem.py
in the same directory. The default report includes the exploratory primary samples
and fixed held-out samples. Pass --low-control to add the separate p=0.0001 samples.

For each spreading-check gadget, exactly convolve its independent physical factors
that can trigger flags on the 5-bit local data quotient and 2 flag bits. Condition
on the observed pair, subtract the frame that minimizes expected quotient weight,
and retain the individual residual bit probabilities. For the blind comparator,
sum over the four possible flag pairs before computing this frame. Elementary
factors with no flags are assigned to a data-increment slice and the fewest
necessary meter flips; this assignment reproduces their temporal signatures.
The final compact decoder factors the residual data and meter marginals, thereby
discarding within-source correlations. Both methods use all same-basis syndrome
differences and BP+OSD-0, with identical shots from the original physical circuit.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
from math import log1p
from pathlib import Path
import json

import ldpc
import numpy as np
from scipy.sparse import csr_matrix, eye, hstack, kron

from backward import build_signatures
from block_readout import BlockReadout
from family import check_matrices
from flag_memory import build, from_sparse, positions
from physical_dem import detector_coordinates


GRID = (0.0005, 0.001, 0.002, 0.008, 0.0001)


def packed_check_matrix(rows, width):
    indices = []
    offsets = [0]
    for row in rows:
        indices.extend(positions(row))
        offsets.append(len(indices))
    return csr_matrix(
        (np.ones(len(indices), np.uint8), np.array(indices, np.int32), np.array(offsets, np.int32)),
        shape=(len(rows), width),
    )


def minimum_support(mask):
    """Choose a minimum-weight representative modulo the weight-six check."""
    return min((mask, mask ^ 63), key=lambda value: (value.bit_count(), value))


def conditional_frame(distribution):
    """Minimize expected quotient Hamming weight, then compute six residual marginals."""
    law = distribution / distribution.sum()
    cost = [
        sum(prob * minimum_support(word ^ frame).bit_count() for word, prob in enumerate(law))
        for frame in range(32)
    ]
    best = min(range(32), key=lambda frame: (cost[frame], minimum_support(frame).bit_count(), frame))
    residual = np.zeros(6, dtype=float)
    for word, probability in enumerate(law):
        for j in positions(minimum_support(word ^ best)):
            residual[j] += probability
    return minimum_support(best), 1 - 2 * residual


class SoftFlags:
    def __init__(self, model, rows, geometry, basis, p):
        n, c, rounds = model.n, model.checks, model.rounds
        self.n, self.c, self.rounds = n, c, rounds
        self.shift = int(basis == "X")
        opposite = "Z" if basis == "X" else "X"
        self.check = packed_check_matrix(rows[basis], n)
        self.order = np.array(
            [[pair[1] if opposite == "X" else pair[0] for pair in layer] for layer in geometry[opposite]],
            dtype=np.int32,
        ).T.copy()

        # Each data qubit has a bit mask of incident same-basis checks.
        incident = [0] * n
        for r, row in enumerate(rows[basis]):
            for q in positions(row):
                incident[q] |= 1 << r
        shortened = {}
        for row in rows[opposite]:
            shortened[row] = 0
            for q in positions(row):
                shortened[row ^ (1 << q)] = 1 << q

        data_mask = (1 << n) - 1
        check_mask = (1 << c) - 1
        temporal_width = (rounds + 1) * c
        temporal_mask = (1 << temporal_width) - 1
        data_log_bias = np.zeros((rounds + 1, n), dtype=float)
        meter_log_bias = np.zeros((rounds, c), dtype=float)
        templates = [{} for _ in range(rounds * c)]

        for signature, counts in model.counts.items():
            factor_log_bias = log1p(-2 * model.rate(counts, p))
            physical = signature & data_mask
            output = signature >> n
            temporal = output & temporal_mask
            flag_bits = output >> temporal_width

            if flag_bits:
                # A spreading check is completed wholly before or wholly after
                # the other type's extraction. Its data hook therefore enters a
                # single known temporal difference block.
                labels = list(positions(flag_bits))
                plane_time, r = divmod(labels[0], c)
                t = plane_time // 2
                if not all(label % c == r and label // (2 * c) == t for label in labels):
                    raise ValueError("A fault spans flags belonging to different gadgets")
                tag = sum(1 << (label // c % 2) for label in labels)
                local = syndrome = 0
                for j, q in enumerate(self.order[r]):
                    q = int(q)
                    if (physical >> q) & 1:
                        local |= 1 << j
                        syndrome ^= incident[q]
                if local.bit_count() != physical.bit_count() or temporal != syndrome << ((t + self.shift) * c):
                    raise ValueError("Hook support or round boundary does not match physical propagation")
                # This fixed five-bit quotient is linear, unlike minimum-weight
                # selection. Use it for XOR convolution, then choose low-weight
                # representatives on each posterior outcome.
                if local & 32:
                    local ^= 63
                template = templates[t * c + r]
                key = tag, local
                template[key] = template.get(key, 0.0) + factor_log_bias
                continue

            # An elementary zero-flag data frame is equivalent to weight 0 or 1.
            if physical.bit_count() > 1:
                physical = shortened[physical]
            if physical.bit_count() > 1:
                raise ValueError("Unexpected zero-flag projected data weight")
            q = physical.bit_length() - 1 if physical else None
            final_syndrome = incident[q] if q is not None else 0
            cumulative = []
            previous = 0
            for u in range(rounds + 1):
                previous ^= (temporal >> (u * c)) & check_mask
                cumulative.append(previous)
            if previous != final_syndrome:
                raise ValueError("Physical terminal syndrome does not telescope")

            def meter_flips_at(t):
                return sum(
                    (cumulative[u] ^ (final_syndrome if u >= t else 0)).bit_count()
                    for u in range(rounds)
                )

            t = min(range(rounds + 1), key=meter_flips_at) if physical else rounds + 1
            if q is not None:
                data_log_bias[t, q] += factor_log_bias
            for u in range(rounds):
                flips = cumulative[u] ^ (final_syndrome if u >= t else 0)
                for row in positions(flips):
                    meter_log_bias[u, row] += factor_log_bias

        prototype = templates[0]
        for template in templates[1:]:
            if template.keys() != prototype.keys() or any(abs(value - prototype[key]) > 1e-12 for key, value in template.items()):
                raise ValueError("Local hook channels differ across gadgets")
        # Distribution on the five data quotient bits and two observed flag bits.
        indices = np.arange(128)
        law = np.zeros(128)
        law[0] = 1
        for (tag, word), factor_log_bias in sorted(prototype.items()):
            rate = -0.5 * np.expm1(factor_log_bias)
            increment = (tag << 5) | word
            law = law * (1 - rate) + law[indices ^ increment] * rate
        law = law.reshape(4, 32)
        self.flag_masses = law.sum(axis=1)
        fitted = [conditional_frame(posterior) for posterior in [*law, law.sum(axis=0)]]
        self.frames = np.array([item[0] for item in fitted], dtype=np.uint8)
        self.biases = np.array([item[1] for item in fitted])
        self.base_bias = np.exp(data_log_bias)
        self.meter_prior = -0.5 * np.expm1(meter_log_bias)
        time_incidence = csr_matrix(
            np.eye(rounds + 1, rounds, dtype=np.uint8) + np.eye(rounds + 1, rounds, k=-1, dtype=np.uint8)
        )
        self.h = hstack(
            [kron(eye(rounds + 1, dtype=np.uint8), self.check), kron(time_incidence, eye(c, dtype=np.uint8))],
            format="csr", dtype=np.uint8,
        )

    def priors(self, tags):
        bias = self.base_bias.copy()
        frame = np.zeros_like(bias, dtype=np.uint8)
        for t, tag in enumerate(tags):
            data_time = t + self.shift
            local_frames, local_biases = self.frames[tag], self.biases[tag]
            for j in range(6):
                qubits = self.order[:, j]
                np.multiply.at(bias[data_time], qubits, local_biases[:, j])
                np.bitwise_xor.at(frame[data_time], qubits, (local_frames >> j) & 1)
        probabilities = np.concatenate((0.5 * (1 - bias.ravel()), self.meter_prior.ravel()))
        return frame, probabilities.clip(1e-10, 1 - 1e-10)

    def decoder(self, prior):
        return ldpc.BpOsdDecoder(
            self.h, error_channel=prior.tolist(), max_iter=24, bp_method="minimum_sum",
            ms_scaling_factor=0.75, schedule="parallel", omp_thread_count=1,
            osd_method="OSD_0", osd_order=0,
        )

    def decode(self, detector_row, frame, prior, decoder):
        temporal_width = (self.rounds + 1) * self.c
        temporal = detector_row[:temporal_width].reshape(self.rounds + 1, self.c)
        rhs = (temporal ^ ((self.check @ frame.T).T & 1)).astype(np.uint8).ravel()
        decoder.update_channel_probs(prior)
        error = decoder.decode(rhs) if rhs.any() else np.zeros(self.h.shape[1], np.uint8)
        if not np.array_equal((self.h @ error) & 1, rhs):
            raise ValueError("Decoder left an unmatched spacetime syndrome")
        increments = error[:frame.size].reshape(frame.shape)
        return np.bitwise_xor.reduce(frame ^ increments, axis=0)

    def tags(self, detector_row):
        width = (self.rounds + 1) * self.c
        planes = detector_row[width:].reshape(self.rounds, 2, self.c)
        return planes[:, 0] + 2 * planes[:, 1]


def score_bank(tower, basis, p, bank, shots, seed, circ, order, readout, fit):
    raw = circ.compile_sampler(seed=seed).sample(shots)
    detections, _ = circ.compile_m2d_converter(skip_reference_sample=True).convert(
        measurements=raw, separate_observables=True
    )
    selected = detections[:, order].astype(np.uint8)
    observable_matrix = readout.obs_csr()
    terminals = raw[:, -fit.n:]
    truth = ((observable_matrix @ terminals.astype(np.uint8).T).T & 1).astype(bool)
    blind_frame, blind_prior = fit.priors(np.full((fit.rounds, fit.c), 4, np.uint8))
    decoders = [fit.decoder(blind_prior), fit.decoder(blind_prior)]
    cells = Counter()
    bit_errors = [0, 0]
    for detectors, reference, terminal in zip(selected, truth, terminals):
        soft_frame, soft_prior = fit.priors(fit.tags(detectors))
        failures = []
        for i, (frame, prior) in enumerate(((blind_frame, blind_prior), (soft_frame, soft_prior))):
            predicted = fit.decode(detectors, frame, prior, decoders[i])
            misses = int(np.count_nonzero(((observable_matrix @ predicted) & 1) != reference))
            closed_word = int.from_bytes(np.packbits(terminal ^ predicted.astype(bool), bitorder="little").tobytes(), "little")
            if not readout.closed(closed_word) or readout.in_stabilizer(closed_word) != (misses == 0):
                raise ValueError("Terminal stabilizer membership disagrees with full logical scoring")
            bit_errors[i] += misses
            failures.append(bool(misses))
        cells[tuple(failures)] += 1
    return {
        "T": tower, "n": fit.n, "k": readout.k, "basis": basis, "p": p,
        "bank": bank, "seed": seed, "shots": shots,
        "blind_block_failures": cells[True, False] + cells[True, True],
        "soft_block_failures": cells[False, True] + cells[True, True],
        "saved": cells[True, False], "harmed": cells[False, True],
        "blind_wrong_bits": bit_errors[0], "soft_wrong_bits": bit_errors[1],
        "raw_measurements_sha256": sha256(raw.tobytes()).hexdigest(),
        "postselected": 0, "unmatched_spacetime_syndromes": 0, "terminal_rowspace_mismatches": 0,
    }


def run(periods, bases, low_control):
    cells = []
    for tower in periods:
        n, hx, hz = check_matrices(tower)
        rows, geometry = from_sparse(n, hx, hz)
        for basis in bases:
            frame = "X" if basis == "Z" else "Z"
            readout = BlockReadout(n, rows[basis], rows[frame])
            model = build_signatures(rows, geometry, basis)
            rates = GRID if low_control else GRID[:-1]
            for index, p in enumerate(rates):
                fit = SoftFlags(model, rows, geometry, basis, p)
                circuit, flags, regular = build(rows, geometry, [], basis, 2, p)
                order = detector_coordinates(flags, regular, model.checks, model.rounds, basis)
                if p == 0.0001:
                    banks = [("additional_low_noise", 11290000, 32)]
                else:
                    banks = []
                    if p in (0.0005, 0.001, 0.008):
                        banks.append(("exploratory", 7310000, 64 if tower == 1 else 8))
                    banks.append(("held_out", 9470000, 32))
                for bank, offset, shots in banks:
                    seed = offset + 1000 * tower + 100 * int(basis == "Z") + index
                    cell = score_bank(tower, basis, p, bank, shots, seed, circuit, order, readout, fit)
                    cells.append(cell)
                    print(tower, basis, p, bank, cell["blind_block_failures"], cell["soft_block_failures"], flush=True)
    return {
        "study": "Secondary four-round, paired compact spacetime decoder pilot",
        "methods": "All same-basis syndrome differences, terminal data and all encoded logicals. Exact two-flag local posterior versus the same model integrating out flags. Both replace residual correlations by individual axis marginals and use min-sum BP with OSD-0.",
        "sampling": "Original noisy Stim circuit; bank offset + 1000*T + 100*int(basis=='Z') + index in [0.0005,0.001,0.002,0.008,0.0001]. No shot filtering.",
        "scope": "The smaller exploratory and larger held-out banks are reported separately. The p=0.0001 follow-up was chosen after the exploratory runs. Four finite memory rounds do not establish a threshold.",
        "versions": {name: version(name) for name in ("stim", "numpy", "scipy", "ldpc")},
        "cells": cells,
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--periods", type=int, nargs="+", default=[1, 10], choices=[1, 10])
    parser.add_argument("--bases", nargs="+", choices=["X", "Z"], default=["X", "Z"])
    parser.add_argument("--low-control", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.write_text(json.dumps(run(args.periods, args.bases, args.low_control), indent=2) + "\n")
