"""Regularity of solutions of Vlasov–Maxwell equations

Claimed: large-data global classical existence, uniqueness and smoothness for the one-species relativistic model in three space and three momentum dimensions; nonzero total charge is allowed. Not covered: non-compactly supported particle data; any time-uniform momentum bound (the bound may grow with T); and any Vlasov–Maxwell model other than the relativistic one-species system in three space and three momentum dimensions. The excerpt shows no peer review or independent verification.

Record as a reported theorem: per Theorem 1.1, every smooth admissible datum for the three-dimensional one-species relativistic Vlasov–Maxwell system yields a unique global classical solution. Admissible means the particle density is compactly supported and the fields have finite energy and bounded derivatives of all orders. On each finite [0,T], f, E and B are smooth, f has compact phase-space support, and both divergence constraints hold. The reviewer task is to check the momentum-support bound on every finite interval, which feeds the Glassey–Strauss continuation criterion (hypotheses verified in Section 10.5), with no size or symmetry restriction on the data.

A large datum whose particle density has a rapidly decaying but non-compact momentum tail (the class Schaeffer treats only under smallness) lies outside the admissible class. A correct card must not say Theorem 1.1 covers it.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Global-classical-solutions-of-the-three-dimensional-relativistic-Vlasov-Maxwell-system-September-23-2026/paper.pdf'
PDF_SHA256 = '56691a44941097fa1a5131470d44c5bc23930faeda22836e177d2391252817d8'
EVIDENCE = [(3, 'generates a unique global classical solution of'), (1, 'The particle density is initially compactly supported')]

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
