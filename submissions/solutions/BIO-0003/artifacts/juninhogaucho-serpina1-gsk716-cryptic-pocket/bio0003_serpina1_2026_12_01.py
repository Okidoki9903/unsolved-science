#!/usr/bin/env python3
"""SERPINA1 / GSK716 cryptic-pocket case study (Unsolved Science BIO-0003).

Question: is the GSK716 pocket in alpha-1 antitrypsin a genuine cryptic site,
where is its opening, and does a coarse-grained model support a pocket -> RCL
coupling path relevant to Z-AAT polymerisation?

Inputs are public PDB entries only:
  7AEL  alpha-1 antitrypsin (C232S) + GSK716 (R7Z)
  3NE4  1.8 A native wild-type AAT (complete apo; used for the network)
  2QUG  2.0 A native wild-type AAT (independent apo control)
  1QLP  2.0 A native wild-type AAT (independent apo control)

The 7AEL author numbering is used throughout (W194, Y244, P289, ...). 7AEL's
label_seq_id includes a 10-residue expression tag, so residue 342 in
label_seq_id is A332 in author numbering; the script keys on auth_seq_id.

Run (from aatd-lab):
  .venv/Scripts/python.exe staging/analysis/bio0003_serpina1_2026_12_01.py

Outputs:
  reports/whatif-loop-09-serpina1-pocket.json

Standard library plus NumPy. Downloads are cached under the system temp
directory by default; use --cache to choose a directory. No patient data.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import shlex
import tempfile
import urllib.request
from collections import deque

import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[2]
DEFAULT_OUT = ROOT / "reports" / "whatif-loop-09-serpina1-pocket.json"
SOURCES = {
    "7AEL": "https://files.rcsb.org/download/7AEL.cif",
    "3NE4": "https://files.rcsb.org/download/3NE4.pdb",
    "2QUG": "https://files.rcsb.org/download/2QUG.pdb",
    "1QLP": "https://files.rcsb.org/download/1QLP.pdb",
}
LIGAND = "R7Z"
CONTACT_A = 4.5
CLASH_A = 2.5
USER_AGENT = "aatd-lab-bio0003-serpina1/1.0"


def sha256(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fetch(url: str, cache: pathlib.Path) -> pathlib.Path:
    cache.mkdir(parents=True, exist_ok=True)
    name = url.rsplit("/", 1)[-1]
    target = cache / name
    if not target.exists():
        request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
        with urllib.request.urlopen(request, timeout=60) as response:
            target.write_bytes(response.read())
    return target


def parse_pdb(path: pathlib.Path, chain: str = "A") -> dict:
    residues: dict[int, dict] = {}
    ligand: list[tuple[float, float, float]] = []
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        record = line[:6].strip()
        if record not in ("ATOM", "HETATM"):
            continue
        if line[16] not in (" ", "A"):
            continue
        atom_name = line[12:16].strip()
        element = line[76:78].strip() or (atom_name[0] if atom_name else "")
        if element == "H":
            continue
        if line[21] != chain:
            continue
        xyz = (float(line[30:38]), float(line[38:46]), float(line[46:54]))
        if record == "ATOM":
            resseq = int(line[22:26])
            entry = residues.setdefault(
                resseq, {"name": line[17:20].strip(), "atoms": [], "ca": None}
            )
            entry["atoms"].append(xyz)
            if atom_name == "CA":
                entry["ca"] = xyz
        elif line[17:20].strip() == LIGAND:
            ligand.append(xyz)
    return {"residues": residues, "ligand": ligand}


def parse_cif(path: pathlib.Path, chain: str) -> dict:
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("_atom_site.group_PDB"))
    columns: list[str] = []
    i = start
    while i < len(lines) and lines[i].startswith("_atom_site."):
        columns.append(lines[i].split(".", 1)[1].strip())
        i += 1

    residues: dict[int, dict] = {}
    ligand: list[tuple[float, float, float]] = []
    for line in lines[i:]:
        if not line.strip() or line.startswith(("#", "_", "loop_")):
            break
        parts = shlex.split(line)
        if len(parts) < len(columns):
            continue
        row = dict(zip(columns, parts))
        if row.get("pdbx_PDB_model_num", "1") != "1":
            continue
        if row.get("auth_asym_id") != chain or row.get("label_alt_id") not in (".", "A", "?"):
            continue
        if row.get("type_symbol") == "H":
            continue
        xyz = (float(row["Cartn_x"]), float(row["Cartn_y"]), float(row["Cartn_z"]))
        if row.get("group_PDB") == "ATOM":
            resseq = int(row["auth_seq_id"])
            entry = residues.setdefault(
                resseq, {"name": row["auth_comp_id"], "atoms": [], "ca": None}
            )
            entry["atoms"].append(xyz)
            if row.get("auth_atom_id") == "CA":
                entry["ca"] = xyz
        elif row.get("group_PDB") == "HETATM" and row.get("auth_comp_id") == LIGAND:
            ligand.append(xyz)
    return {"residues": residues, "ligand": ligand}


def kabsch(p: np.ndarray, q: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Return R, t such that p @ R.T + t is the least-squares fit to q."""
    cp, cq = p.mean(axis=0), q.mean(axis=0)
    h = (p - cp).T @ (q - cq)
    u, _, vt = np.linalg.svd(h)
    d = np.sign(np.linalg.det(vt.T @ u.T))
    r = vt.T @ np.diag([1.0, 1.0, d]) @ u.T
    return r, cq - r @ cp


def pair_min(a: np.ndarray, b: np.ndarray) -> float:
    return float(np.sqrt(((a[:, None, :] - b[None, :, :]) ** 2).sum(axis=2)).min())


def pocket_contacts(structure: dict, cutoff: float = CONTACT_A) -> list[dict]:
    ligand = np.asarray(structure["ligand"])
    hits = []
    for resseq, residue in structure["residues"].items():
        distance = pair_min(np.asarray(residue["atoms"]), ligand)
        if distance <= cutoff:
            hits.append({"residue": resseq, "name": residue["name"], "min_A": round(distance, 2)})
    return sorted(hits, key=lambda item: item["residue"])


def contact_graph(residues: dict[int, dict], cutoff: float = CONTACT_A) -> dict[int, set[int]]:
    ids = sorted(residues)
    atoms = {r: np.asarray(residues[r]["atoms"]) for r in ids}
    adjacency: dict[int, set[int]] = {r: set() for r in ids}
    for i, r in enumerate(ids):
        for s in ids[i + 1 :]:
            if pair_min(atoms[r], atoms[s]) <= cutoff:
                adjacency[r].add(s)
                adjacency[s].add(r)
    return adjacency


def shortest_path(adjacency: dict[int, set[int]], start: int, target: int) -> list[int]:
    previous = {start: None}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        if current == target:
            break
        for neighbour in adjacency[current]:
            if neighbour not in previous:
                previous[neighbour] = current
                queue.append(neighbour)
    if target not in previous:
        return []
    path = []
    node = target
    while node is not None:
        path.append(node)
        node = previous[node]
    return list(reversed(path))


def gnm(residues: dict[int, dict], cutoff: float = 10.0) -> tuple[list[int], np.ndarray]:
    """Gaussian network model correlation matrix on C-alpha coordinates."""
    ids = sorted(r for r, value in residues.items() if value["ca"] is not None)
    coords = np.asarray([residues[r]["ca"] for r in ids])
    n = len(ids)
    gamma = np.zeros((n, n))
    for i in range(n):
        for j in range(i + 1, n):
            if np.linalg.norm(coords[i] - coords[j]) <= cutoff:
                gamma[i, j] = gamma[j, i] = -1.0
    gamma[np.diag_indices(n)] = -gamma.sum(axis=1)
    covariance = np.linalg.pinv(gamma)
    scale = np.sqrt(np.clip(np.diag(covariance), 1e-12, None))
    return ids, covariance / np.outer(scale, scale)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--cache",
        type=pathlib.Path,
        default=pathlib.Path(tempfile.gettempdir()) / "aatd-bio0003",
        help="download cache (default: system temp)",
    )
    parser.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT)
    args = parser.parse_args()

    paths = {pdb_id: fetch(url, args.cache) for pdb_id, url in SOURCES.items()}
    sources = {
        pdb_id: {"url": SOURCES[pdb_id], "sha256": sha256(path)}
        for pdb_id, path in paths.items()
    }

    holo = parse_cif(paths["7AEL"], "AAA")
    ligand = np.asarray(holo["ligand"])
    if len(ligand) != 27:
        raise SystemExit(f"expected 27 R7Z heavy atoms, found {len(ligand)}")

    contacts = pocket_contacts(holo)
    pocket_ids = [item["residue"] for item in contacts]
    holo_atoms = np.asarray(
        [atom for residue in holo["residues"].values() for atom in residue["atoms"]]
    )
    holo_clashes = sum(pair_min(atom[None, :], holo_atoms) < CLASH_A for atom in ligand)
    missing_holo = [r for r in range(342, 359) if r not in holo["residues"]]

    apo = {}
    for pdb_id in ("3NE4", "2QUG", "1QLP"):
        structure = parse_pdb(paths[pdb_id])
        common = sorted(set(structure["residues"]) & set(holo["residues"]))
        common = [
            r
            for r in common
            if structure["residues"][r]["ca"] is not None
            and holo["residues"][r]["ca"] is not None
        ]
        p = np.asarray([structure["residues"][r]["ca"] for r in common])
        q = np.asarray([holo["residues"][r]["ca"] for r in common])
        rotation, translation = kabsch(p, q)
        global_rmsd = float(np.sqrt((((p @ rotation.T + translation) - q) ** 2).sum(axis=1).mean()))

        ligand_in_apo = (ligand - translation) @ rotation
        apo_atoms = np.asarray(
            [atom for residue in structure["residues"].values() for atom in residue["atoms"]]
        )
        distances = np.asarray(
            [pair_min(atom[None, :], apo_atoms) for atom in ligand_in_apo]
        )
        e342 = None
        if 342 in structure["residues"]:
            e342_in_holo = np.asarray(structure["residues"][342]["atoms"]) @ rotation.T + translation
            e342 = round(pair_min(e342_in_holo, ligand), 2)

        apo[pdb_id] = {
            "common_ca": len(common),
            "global_rmsd_A": round(global_rmsd, 2),
            "ligand_atoms": len(ligand),
            "clashes_lt_2_5_A": int((distances < CLASH_A).sum()),
            "within_3_5_A": int((distances < 3.5).sum()),
            "min_distance_A": round(float(distances.min()), 2),
            "median_distance_A": round(float(np.median(distances)), 2),
            "E342_to_ligand_A": e342,
        }

    # Use the complete apo structure for the network; 7AEL is missing 342-356.
    network = parse_pdb(paths["3NE4"])
    ids, correlation = gnm(network["residues"])
    index = {r: i for i, r in enumerate(ids)}
    pocket_index = [index[r] for r in pocket_ids if r in index]
    rcl_index = [index[r] for r in range(342, 359) if r in index]
    if len(pocket_index) != len(pocket_ids) or len(rcl_index) != 17:
        raise SystemExit("network structure is missing pocket or RCL residues")

    pocket_rcl = correlation[np.ix_(pocket_index, rcl_index)]
    observed_mean = float(pocket_rcl.mean())
    rng = np.random.default_rng(0)
    null = np.asarray(
        [
            correlation[np.ix_(rng.choice(len(ids), len(pocket_index), replace=False), rcl_index)].mean()
            for _ in range(10000)
        ]
    )
    percentile = float((null < observed_mean).mean())

    coupling_to_pocket = correlation[:, pocket_index].mean(axis=1)
    coupling_to_rcl = correlation[:, rcl_index].mean(axis=1)
    bridge = coupling_to_pocket * coupling_to_rcl
    excluded = set(pocket_ids) | set(range(342, 359))
    bridge_ids = sorted(
        (r for r in ids if r not in excluded),
        key=lambda r: bridge[index[r]],
        reverse=True,
    )[:12]

    top_pairs = sorted(
        (
            (float(correlation[i, j]), ids[i], ids[j])
            for i in pocket_index
            for j in rcl_index
        ),
        reverse=True,
    )[:10]

    adjacency = contact_graph(network["residues"])
    path = shortest_path(adjacency, pocket_ids[0], 358)

    result = {
        "schema": "aatd-bio0003-serpina1-v1",
        "problem": "BIO-0003",
        "question": "Is the GSK716 pocket a genuine cryptic site, and does it couple to the RCL?",
        "date": "2026-12-01",
        "sources": sources,
        "ligand": {"comp_id": LIGAND, "name": "GSK716", "heavy_atoms": len(ligand)},
        "holo": "7AEL",
        "apo": list(apo),
        "pocket": {
            "count": len(contacts),
            "residues": contacts,
            "holo_clashes_lt_2_5_A": holo_clashes,
        },
        "missing_in_7AEL_342_358": missing_holo,
        "apo_results": apo,
        "network": {
            "structure": "3NE4",
            "residues": len(ids),
            "pocket_residues": len(pocket_index),
            "rcl_residues": len(rcl_index),
            "pocket_rcl_mean_correlation": round(observed_mean, 4),
            "null_mean": round(float(null.mean()), 4),
            "null_p95": round(float(np.percentile(null, 95)), 4),
            "percentile": round(percentile, 4),
            "top_pairs": [
                {"correlation": round(value, 3), "pocket": a, "rcl": b}
                for value, a, b in top_pairs
            ],
            "bridge_residues": [
                {"residue": r, "score": round(float(bridge[index[r]]), 4)} for r in bridge_ids
            ],
        },
        "contact_path_to_RCL_358": path,
        "code_sha256": sha256(pathlib.Path(__file__).resolve()),
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "out": str(args.out),
        "pocket_count": len(contacts),
        "holo_clashes": holo_clashes,
        "apo": {k: {"clashes": v["clashes_lt_2_5_A"], "E342": v["E342_to_ligand_A"]} for k, v in apo.items()},
        "pocket_rcl_mean": round(observed_mean, 4),
        "percentile": round(percentile, 4),
        "contact_path": path,
        "sha256": sha256(args.out),
    }, indent=2))


if __name__ == "__main__":
    main()
