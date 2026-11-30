"""Hilbert–Smith conjecture

The preprint claims every positive finite dimension; dimension zero is noted as trivial. The proof goes through Theorem 1.2 (p-adic exclusion), with the classical reduction from the full group theorem recalled at the end of the proof. The stated hypotheses do not cover manifolds with boundary, disconnected manifolds, or non-second-countable groups or manifolds. The source shows no peer review or independent verification.

Attributed to the preprint (Theorem 1.1): let n ≥ 1 and let G be a locally compact, second-countable Hausdorff group acting faithfully and jointly continuously on a connected Hausdorff second-countable topological n-manifold without boundary; show G is a Lie group. Compactness, orientability, and triangulability are not required. Success goes through Theorem 1.2: every jointly continuous Z_p-action on such a manifold has nonzero kernel. Manifolds with boundary and non-second-countable settings are not treated in the excerpt.

Faithful is not the same as free. The paper states that faithfulness requires only that no nonidentity element fixes every point; point stabilizers need not be trivial, and fixed points and arbitrary stabilizers are allowed. A submission that rules out Z_p actions only when they are free, or only when every point stabilizer is trivial, therefore does not establish Theorem 1.2 or the card's statement. Theorem 1.2 asserts nonzero kernel for every jointly continuous Z_p action on a connected boundaryless n-manifold.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Hilbert-Smith-conjecture-in-every-finite-dimension-September-23-2026/paper.pdf'
PDF_SHA256 = 'e55fa13f40b4c35a98414519ca90d85c17bdd77c9a0b92aa6369eae8046782eb'
EVIDENCE = [(2, 'acting faithfully and jointly continuously on a connected Hausdorff'), (2, 'Faithfulness does not require point stabilizers to be trivial')]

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
