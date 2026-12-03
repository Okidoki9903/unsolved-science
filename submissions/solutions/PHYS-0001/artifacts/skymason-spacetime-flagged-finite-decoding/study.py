"""Pair finite decoder outcomes on the same physical Stim measurement records.

Run this file once per period, basis, and physical noise probability. The
two seed banks, shot counts and slower LSD prefix are defined in design.json.
"""
import argparse
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
from time import monotonic

import ldpc
import numpy as np

from block_readout import BlockReadout
from flag_decoder import local_modes, sparse
from flag_memory import positions, reduce_row
from physical_dem import build_model


ROUNDS = 4
HERE = Path(__file__).resolve().parent
ALGORITHMS = ["terminal", "terminal_flags", "physical_bp", "physical_lsd"]


def pack(word):
    return int.from_bytes(np.packbits(word, bitorder="little").tobytes(), "little")


class Terminal:
    def __init__(self, model, basis, p):
        self.n = model.n
        self.c = model.checks
        self.h = sparse(model.rows[basis], model.n)
        frame = "Z" if basis == "X" else "X"
        self.order = np.asarray([
            [gate[1] if frame == "X" else gate[0] for gate in layer]
            for layer in model.geometry[frame]
        ]).T
        self.modes = local_modes()[1]
        m = self.n // 5
        degrees = np.asarray([4] * (4 * m) + [8] * m)
        prior = (1 - (1 - 2*p)**2 * (1 - 16*p/15)**(ROUNDS*degrees)
                 * (1 - 4*p/3)**(ROUNDS*(24-degrees))) / 2
        self.solver = ldpc.BpOsdDecoder(
            self.h, error_channel=prior.tolist(), max_iter=30,
            bp_method="minimum_sum", ms_scaling_factor=0.75, schedule="parallel",
            omp_thread_count=1, osd_method="OSD_0", osd_order=0)

    def total(self, y):
        history = y[:(ROUNDS+1)*self.c].reshape(ROUNDS+1, self.c)
        return np.bitwise_xor.reduce(history, axis=0)

    def with_flags(self, y, *, use=True):
        guess = np.zeros(self.n, dtype=np.uint8)
        if use:
            flags = y[(ROUNDS+1)*self.c:].reshape(ROUNDS,2,self.c)
            patterns = flags[:,0] + 2*flags[:,1]
            for flag, sites in self.modes.items():
                if sites:
                    active = np.flatnonzero(np.count_nonzero(patterns == flag, axis=0) % 2)
                    for q in positions(sites):
                        np.bitwise_xor.at(guess, self.order[active,q], 1)
        syndrome = self.total(y) ^ ((self.h @ guess) % 2)
        if syndrome.any():
            guess ^= self.solver.decode(syndrome)
        return guess


def run_cell(period, basis, p, design):
    begin = monotonic()
    pi = design["probabilities"].index(p)
    model = build_model(period, basis, p, rounds=ROUNDS)
    terminal = Terminal(model, basis, p)
    frame = "Z" if basis == "X" else "X"
    scorer = BlockReadout(model.n, model.rows[basis], model.rows[frame])
    bp_parameters = dict(error_channel=model.priors.tolist(), max_iter=15,
                         bp_method="minimum_sum", ms_scaling_factor=.75,
                         schedule="parallel", omp_thread_count=1)
    bp = ldpc.BpDecoder(model.H, **bp_parameters, input_vector_type="syndrome")
    lsd = ldpc.BpLsdDecoder(model.H, **bp_parameters, lsd_method="lsd_0",
                            lsd_order=0, bits_per_step=1)
    converter = model.circuit.compile_m2d_converter(skip_reference_sample=True)
    banks = []
    for offset in design["bank_offsets"]:
        seed = offset + 1000*period + 100*int(basis == "Z") + pi
        shots = design["shots_per_bank"][pi]
        prefix = design["lsd_prefix_per_bank"][pi]
        raw = model.circuit.compile_sampler(seed=seed).sample(shots)
        detections, _ = converter.convert(measurements=raw, separate_observables=True)
        selected = detections[:, model.order].astype(np.uint8)
        score_lines = []
        used_fallback = []
        for i, y in enumerate(selected):
            # The predictors below receive only this shot's selected detectors.
            unflagged = terminal.with_flags(y, use=False)
            flagged = terminal.with_flags(y)
            bg = bp.decode(y).copy() if y.any() else np.zeros(model.H.shape[1], dtype=np.uint8)
            left = y ^ ((model.H @ bg) % 2)
            proposal = (model.F @ bg) % 2
            used_fallback.append(bool(left.any()))
            if left.any():
                proposal ^= terminal.with_flags(left)
            predictions = [unflagged, flagged, proposal]
            if i < prefix:
                g = lsd.decode(y).copy() if y.any() else np.zeros_like(bg)
                if not np.array_equal((model.H @ g) % 2, y):
                    raise AssertionError("LSD fault list fails to explain the selected detectors")
                predictions.append((model.F @ g) % 2)
            # Terminal data enter only the evaluator. Report all k logical bits.
            final_bits = raw[i,-model.n:].astype(np.uint8)
            target_syndrome = terminal.total(y)
            if not np.array_equal((terminal.h @ final_bits) % 2, target_syndrome):
                raise AssertionError("raw final syndrome disagrees with the detector telescope")
            counts = []
            for predicted in predictions:
                if not np.array_equal((terminal.h @ predicted) % 2, target_syndrome):
                    raise AssertionError("prediction has the wrong terminal syndrome")
                residual = pack(final_bits ^ predicted)
                wrong = scorer.logical_mask(residual).bit_count()
                if bool(reduce_row(residual, model.stabilizers)) != bool(wrong):
                    raise AssertionError("logical readout and stabilizer membership disagree")
                counts.append(wrong)
            score_lines.append(counts)
        banks.append(dict(seed=seed, shots=shots, lsd_prefix=prefix,
                          input_sha256=hashlib.sha256(np.packbits(selected,axis=1,bitorder="little").tobytes()).hexdigest(),
                          fallback=used_fallback, wrong_bits=score_lines))
    return dict(period=period, basis=basis, p=p, rounds=ROUNDS,
                n=model.n, k=scorer.k, checks=model.checks, detectors=model.H.shape[0],
                fault_columns=model.H.shape[1], physical_signatures=len(model.signatures),
                merged=model.merged_terms, silent_stabilizers=model.silent_terms,
                algorithms=ALGORITHMS, banks=banks, elapsed_seconds=round(monotonic()-begin,3),
                versions={s:version(s) for s in ("numpy","scipy","stim","ldpc")})


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--period",required=True,type=int)
    ap.add_argument("--basis",choices=("X","Z"),required=True)
    ap.add_argument("--p",required=True,type=float)
    ap.add_argument("--design",type=Path,default=HERE/"design.json")
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args()
    design=json.loads(a.design.read_text())
    if a.period not in design["periods"] or a.p not in design["probabilities"] or design["rounds"] != ROUNDS:
        raise ValueError("cell is outside the specified design")
    result=run_cell(a.period,a.basis,a.p,design)
    a.out.parent.mkdir(parents=True,exist_ok=True)
    tmp=a.out.with_suffix(".partial")
    tmp.write_text(json.dumps(result,separators=(",",":"))+"\n")
    tmp.replace(a.out)
    totals=[sum(row[j]>0 for bank in result["banks"] for row in bank["wrong_bits"] if len(row)>j)
            for j in range(len(ALGORITHMS))]
    print(a.period,a.basis,a.p,"block failures",totals,"elapsed",result["elapsed_seconds"],flush=True)


if __name__=="__main__":
    main()
