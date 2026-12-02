"""Replay unpostselected four-round CSS memories and exact local fault checks."""
from pathlib import Path
import json
import tempfile

import flag_memory
import flag_transfer
import large_memory
import local_dynamic

HERE=Path(__file__).resolve().parent

def require(test,message):
    if not test: raise ValueError(message)

def read(name):
    return json.loads((HERE/name).read_text())

def local():
    order=flag_transfer.optimal_order(6)
    forward=flag_transfer.solve(order)
    backwards=local_dynamic.count_matrix(order)
    require(forward["distance_table_sha256"]==backwards["distance_table_sha256"],"local transfer mismatch")
    require(forward["all_states"]==8192 and forward["zero_flag_states"]==2048,"unexpected state count")
    require(forward["sector_violations"]==0 and forward["full_pauli_violations"]==84,
            "incorrect sector or joint result")
    for weight in range(1,6):
        require(flag_transfer.solve(flag_transfer.optimal_order(weight))["sector_violations"]==0,"shorter gadget failed")
    single=flag_transfer.solve("D1 F1 D2 D3 D4 D5 F1 D6".split())
    require(single["sector_violations"]>0,"one-flag counterexample missing")
    return forward["distance_table_sha256"]

def check_small(directory):
    result=flag_memory.run(directory/"small.json")
    previous=read("memory_receipt.json")
    for name, row in result["experiments"].items():
        known=previous["experiments"][name]
        for key in ("width","entangling_layers_per_round","CNOTs_per_round","all_detectors","observables",
                    "physical_locations","circuit_sha256","complete_Clifford_transfer_pass","Stim_ideal_determinism_pass",
                    "ten_terminal_readout_witness","eight_fault_bare_control"):
            require(row[key]==known[key],"deterministic mismatch: "+name+" "+key)
        require(row["unpostselected_noisy_samples"]["shots"]==32 and
                row["unpostselected_noisy_samples"]["postselected_shots"]==0,"unexpected shot handling")
    return {s:result["experiments"][s+"2"]["all_detectors"] for s in ("X","Z")}

def check_large(label):
    result=large_memory.run(label,HERE/"static_matrices.py",rounds=4,shots=16)
    previous=read(label+"_four_rounds.json")
    require(result["matched_independent_matrix_builder"] and result["complete_Clifford_transfer_pass"],"matrix or schedule mismatch")
    for basis,row in result["bases"].items():
        known=previous["bases"][basis]
        for k,v in known.items():
            if k!="depolarizing_sanity":
                require(row[k]==v,"deterministic mismatch: "+label+" "+basis+" "+k)
        require(row["detector_flips"]==0 and row["observed_logical_flips"]==1,"physical terminal witness failed")
        require(row["depolarizing_sanity"]["shots"]==16 and row["depolarizing_sanity"]["postselected_shots"]==0,"unexpected large run shot handling")
    return {s:result["bases"][s]["terminal_weight"] for s in ("X","Z")}

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O to keep all circuit assertions active.")
    tables=local()
    with tempfile.TemporaryDirectory(prefix="phys-0001-flags-") as temp:
        print("Small-code detector counts",check_small(Path(temp)),flush=True)
    for label in ("d11","d12"):
        print(label,"terminal witness weights",check_large(label),flush=True)
    import decoder_controls
    paired=decoder_controls.run()
    for sector,items in paired["fresh"]["results"].items():
        row=items[0]
        print(sector,"fresh paired block failures",row["terminal_only_block_failures"],row["flag_aware_block_failures"],"of",row["shots"])
    print("PASS. Exact local transfer table SHA-256",tables)
