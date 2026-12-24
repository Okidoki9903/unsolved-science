"""Ranking docking poses by graph matching of protein–ligand interactions: lessons learned from the D3R Grand Challenge 2

The source establishes measured pose-selection accuracy for five GRIM variants and Surflex on one target's agonist series in a blinded challenge; it does not establish a validated scoring threshold, a ranking guarantee, or transfer to other targets.

Using Table 2 (p. 22: GRIMscore, Npol, Tc, template PDB entry and rmsd for 35 ligands), whose rmsd column reproduces the GRIM-1 column of Table 1 (p. 21) for every overlapping ligand (FXR_1 4.00, FXR_2 7.31, FXR_3 7.76, FXR_4 3.89, FXR_5 0.48, FXR_6 0.75, FXR_7 1.11, FXR_8 3.88, FXR_9 1.19), test whether any fixed threshold or monotone rule on GRIMscore alone classifies a top-ranked GRIM pose as near-native (rmsd <= 2 A) versus not near-native (rmsd > 2 A). Success = a stated rule reported with its false-positive and false-negative counts on exactly those ligands, or a demonstration from the tabulated pairs that no single-score threshold separates the two classes.

FXR_3 and FXR_9 carry the identical GRIMscore 0.93 yet rmsd 7.76 A and 1.19 A (Table 2, p. 22), so no threshold or monotone rule on GRIMscore alone can separate near-native from misplaced poses on this set; a usable rule must bring in further Table 2 fields, which do differ for that pair (Npol 0 vs 3, Tc 0.55 vs 0.59). A cutoff argument resting on FXR_8 (GRIMscore 0.94, rmsd 3.88 A) is not decisive, since 3.88 A is neither near-native nor a gross failure under a 2 A / 4 A split.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://hal.science/hal-02158149/document'
PDF_SHA256 = 'c0eac7a70fade898a64477f0b308b2dbef1ca9c4aff9f36367e415710772c357'
EVIDENCE = [(22, 'Characteristics of GRIM top-ranked docking poses'), (21, 'Accuracy of pose selection')]

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unicodedata
from urllib.request import Request, urlopen


def normalized(text):
    return "".join(ch.lower() for ch in unicodedata.normalize("NFKC", text) if ch.isalnum())


def verify(path):
    actual = sha256(path.read_bytes()).hexdigest()
    if actual != PDF_SHA256:
        raise ValueError("The PDF differs from the edition cited in the submission.")
    result = subprocess.run(["pdftotext", "-layout", str(path), "-"], capture_output=True, check=True)
    pages = result.stdout.decode("utf-8").split("\f")
    for page, anchor in EVIDENCE:
        if not 1 <= page <= len(pages) or normalized(anchor) not in normalized(pages[page-1]):
            raise ValueError(f"Source passage missing from PDF page {page}")
    print("Verified the PDF fingerprint and both page-specific source passages.")


if __name__ == "__main__":
    parser = ArgumentParser(description="Check the cited passages using Poppler pdftotext.")
    parser.add_argument("pdf", nargs="?", type=Path, help="local copy of the cited PDF")
    args = parser.parse_args()
    if args.pdf:
        verify(args.pdf)
    else:
        request = Request(PDF_URL, headers={"User-Agent": "Scientific catalog source check/1.0"})
        with urlopen(request, timeout=45) as response, tempfile.TemporaryDirectory() as tmp:
            local = Path(tmp) / "source.pdf"
            local.write_bytes(response.read())
            verify(local)
