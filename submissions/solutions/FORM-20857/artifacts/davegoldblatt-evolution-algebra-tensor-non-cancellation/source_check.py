"""Evolution algebras: a survey of results and a list of open problems

Per the survey, [1] proves one implication (the excerpt does not say which) and the full equivalence for direct sums of cyclic algebras. The remaining implication for general non-degenerate A is open.

Following Question 1 (Section 2.2.1), let A be a non-degenerate finite-dimensional evolution algebra over a field k. Decide whether non-isomorphic non-degenerate finite-dimensional evolution algebras B and C with A tensor B isomorphic to A tensor C exist if and only if every indecomposable direct summand of A has balance greater than 1, with balance as defined in [1]. Equivalently, decide whether the class of A is a zero-divisor in the Grothendieck ring of non-degenerate evolution algebras exactly in that case. Success is a proof of the implication not yet proved in [1] for general A, or an explicit A violating the equivalence.

Proving the equivalence only when A is a direct sum of cyclic algebras is insufficient, because [1] already covers that case and one implication in general. A counterexample must use non-degenerate B and C that are genuinely non-isomorphic. The balance condition is on every indecomposable summand of A, not just one.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2610.22248'
PDF_SHA256 = '8a81490420b35f7f25c19c7c2a8b21265619b3987f8b471b9449d51946717d05'
EVIDENCE = [(20, 'each indecomposable direct summand of A has'), (20, 'the case of direct sums of cyclic algebras')]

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
