# A bounded search for a lower-energy LJ75 cluster

All 3,994 local relaxations ended above the catalog cutoff of −397.492331 ε. Removing atoms from the published 76- and 77-atom clusters recovered the published Marks decahedron. Its energy rounds to the six-decimal cutoff. Computing more digits places it approximately 1.71 × 10⁻⁸ ε above that cutoff. This result concerns the isolated 75-atom Lennard-Jones cluster. The record's transition-metal density-functional question requires a separate benchmark. [Cambridge Cluster Database table](https://www-wales.ch.cam.ac.uk/~wales/CCD/jon/structures/LJ/tables.150.html) · [Catalog metric](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/web/agent.txt#L95-L97)

| Seeds for the 75-atom search | Trials | Lowest energy (ε) | Frequency |
|---|---:|---:|---:|
| Delete every single atom from LJ76 | 76 | −397.492330982876 | 4 within 10⁻⁵ ε of the decahedral reference |
| Delete every unordered pair from LJ77 | 2,926 | −397.492330982876 | 13 within 10⁻⁵ ε of the decahedral reference |
| Place one atom on the surface of LJ74 | 800 | −396.282248825571 | 45 within 10⁻⁵ ε of the icosahedral reference |
| Crop six triangular layers to the nearest 75 sites | 192 | −390.312307300061 | 0 within 10⁻⁵ ε of either reference |

For the surface placements, an atom approaches along each of 800 Fibonacci directions until it comes within 1.10 σ of the parent cluster. The independent layer-stack seeds use all 16 stacking sequences beginning with AB and 12 distinct crop centers. Each seed undergoes a single all-atom L-BFGS relaxation with σ = ε = 1 and all 2,775 pair interactions. The published LJ75 and LJ75i coordinates serve as reference controls. The 856 distinct energies at five-decimal resolution include both known structures. Sampling other starting geometries or trajectories could reach different basins. [Wales and Doye (1997)](https://doye.chem.ox.ac.uk/abstracts/jpc97.html)

## Verify the result

An independent calculation treats decimal coordinates as exact rationals. It rounds each pair energy outward to multiples of 10⁻³⁰ and sums with integers. The lowest saved LJ76-derived geometry has energy in [−397.492330982875556592441272912026, −397.492330982875556592441272909251] ε. A permutation matches all pair distances to the relaxed decahedral reference within 3.02 × 10⁻⁸ σ. The frequency counts above compare energies only.

A local bound excludes the cutoff within ρ = 6 × 10⁻⁶ σ of that geometry in the Euclidean norm on all 225 Cartesian components. Every pair distance stays above 1.05 σ there. Putting u = r⁻⁶ in reduced units gives radial and tangential pair Hessian eigenvalues 24r⁻²(26u² − 7u) and 24r⁻²(u − 2u²). For u ≤ 3/4 the quadratics are at least −49/104 and −3/8 respectively. Both eigenvalues exceed −12. For a displacement h, the identity Σᵢ<ⱼ |hᵢ − hⱼ|² ≤ 75‖h‖² gives a cluster Hessian lower bound of −900. Taylor's inequality then bounds the energy below by E(center) − 15‖∇E(center)‖∞ρ − 450ρ². The integer energy and gradient bounds give −397.492330999104439857 ε, rounded down, on this ball. Global optimality remains open in this experiment.

## Reproduce

Run the following from the repository root on Linux with Python 3.10+, a C99 compiler, curl, and sha256sum. The data come from the authors' database. The five input hashes are pinned in `inputs.sha256`. All generated coordinates and per-trial energies go into the temporary results directory.

```bash
artifact="$PWD/submissions/graveyard/CHEM-0001/artifacts/nixhound-lj75-neighbor-vacancies"
replay=$(mktemp -d)
mkdir "$replay/inputs"
for size in 74 75 75i 76 77; do
  curl -fsSL "https://www-wales.ch.cam.ac.uk/~wales/CCD/jon/structures/LJ/points/$size" \
    -o "$replay/inputs/$size.txt" || exit 1
done
(cd "$replay/inputs" && sha256sum -c "$artifact/inputs.sha256") || exit 1
python "$artifact/search.py" --inputs "$replay/inputs" --out "$replay/results" &&
python "$artifact/verify.py" --inputs "$replay/inputs" --out "$replay/results" --catalog "$PWD"
```

`observations.json` contains the reference run's counts, independently checked energies, and verifier result. The replay generates `trials.csv` with every seed, iteration count, energy, and maximum gradient component, `structures.json` with the retained coordinates, and `verification.json` with independent enclosures and the catalog verdict. Compare energies to the precision displayed in the table across compilers. Atom indices in vacancy labels start at one. Adatom directions start at zero. The source checkout used commit `54eb6fadbcfe91be45dd7965fd867428c14969ba`. Its verifier returned `FAIL` at −397.49233098 with the published cutoff explicitly supplied.
