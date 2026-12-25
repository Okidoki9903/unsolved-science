"""Sensitivity of the dispersion contribution to the reaction NaAlCl4 + AlOCl -> NaAl2OCl5, on FIXED geometries
(MACE-OMat-D3 relaxed): D3 with BJ vs zero damping, with and without the three-body (ATM) term.
Runs on the GPU (the CPU version with a 95 bohr cutoff exhausted the RAM on 2026-11-30).
"""
import pathlib

import torch
from ase.io import read
from torch_dftd.torch_dftd3_calculator import TorchDFTD3Calculator

ROOT = pathlib.Path(__file__).resolve().parent.parent
G = {"AlOCl": ("structures/relaxed_mace-omat-d3_AlOCl.cif", 3),
     "NaAlCl4": ("structures/relaxed_mace-omat-d3_NaAlCl4.cif", 6),
     "NaAl2OCl5": ("structures/relaxed_mace-omat-d3_NaAl2OCl5.cif", 9)}
dev = "cuda" if torch.cuda.is_available() else "cpu"
for damp in ("bj", "zero"):
    for abc in (False,):   # three-body ATM on GPU needs cupy (not installed); ATM is usually a few % of D3
        e = {}
        for k, (f, napf) in G.items():
            at = read(ROOT / f)
            at.calc = TorchDFTD3Calculator(atoms=at, device=dev, damping=damp, xc="pbe", abc=abc)
            e[k] = at.get_potential_energy() / (len(at) / napf)
            del at
            torch.cuda.empty_cache()
        d = (e["NaAl2OCl5"] - e["NaAlCl4"] - e["AlOCl"]) * 1000 / 9
        print(f"D3({damp}{'+ATM' if abc else ''}): dispersion part of dE_rxn = {d:+.1f} meV/atom", flush=True)
