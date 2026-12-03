"""Compare a terminal-syndrome decoder with a flag-aware decoder on paired shots."""
import json
from pathlib import Path
import numpy as np
import flag_decoder
import flag_memory

def verify_telescope():
    rows,geometry=flag_memory.build_checks()
    for basis in ("X","Z"):
        circuit,flags,regular=flag_memory.build(rows,geometry,[],basis,2,0)
        rng=np.random.default_rng(552916+int(basis=="Z"))
        records=rng.integers(0,2,(32,circuit.num_measurements),dtype=np.int8).astype(bool)
        converter=circuit.compile_m2d_converter(skip_reference_sample=True)
        detections=converter.convert(measurements=records,separate_observables=True)[0]
        observed=flag_decoder.final_synd(detections[:,regular],basis)
        checks=flag_decoder.sparse(rows[basis],flag_memory.N)
        expected=(checks@records[:,-flag_memory.N:].T.astype(np.uint8)%2).T.astype(bool)
        if not np.array_equal(observed,expected):
            raise ValueError("Temporal detectors did not telescope to the terminal data syndrome.")

def run():
    verify_telescope()
    design=(("sweep",128,(.00025,.0005,.001,.008),843913),("fresh",512,(.0005,),2380171))
    reports={}
    for name,shots,probabilities,seed in design:
        report=flag_decoder.runs(shots,probabilities,seed)
        for basis in ("X","Z"):
            for row in report["results"][basis]:
                if (row["syndrome_mismatches"]!=0 or row["postselected_shots"]!=0
                        or row["terminal_only_block_failures"]-row["flag_aware_block_failures"]!=
                           row["saved_by_flag_correction"]-row["harmed_by_flag_correction"]):
                    raise ValueError("Paired decoder counts failed their consistency check.")
        reports[name]=report
    return reports

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    reports=run()
    if args.out: args.out.write_text(json.dumps(reports,indent=2)+"\n")
