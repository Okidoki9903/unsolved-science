"""Some open problems on the envelope of holomorphy

Open: both finite sheetedness and schlichtness for general Bochner tubes at infinity. Known, via [3]: the positive answer for exact Bochner tubes G + iℝ^n, with any boundary regularity.

Let n ≥ 2 and let D ⊂ ℂ^n be a domain. Assume there are a domain G relatively compact in ℝ^n and r > 0 such that D and G + iℝ^n agree on the region {‖y‖ > r} (Definition 2.2). Assume the boundary bG is connected and smooth. Per Open question 2.3, decide whether the envelope of holomorphy of D is always finitely sheeted, and whether it is always schlicht; a proof or a counterexample to either part counts as success.

The pure tube D = G + iℝ^n satisfies Definition 2.2 for every r, and [3] already shows its envelope is schlicht even when bG is non-smooth, so treating only that case reproduces a known theorem; a real answer must handle D that differ from G + iℝ^n inside the slab ‖y‖ ≤ r. A spherical shell G = {r1 < ‖x‖ < r2} has a disconnected boundary (two spheres) and lies outside the question's hypothesis.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://miun.diva-portal.org/smash/get/diva2:2043979/FULLTEXT01'
PDF_SHA256 = '7d290ce334d1f753b3723f8d37848d0bd44d153de4f5533588ae1a1e8b4762fa'
EVIDENCE = [(2, 'said to be a Bochner tube at infinity'), (2, 'If the boundary bG is connected and smooth')]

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
