"""Invitation to $H$-systems in higher dimensions: known results, new facts, and related open problems

The authors report that the answer to Problem 2.4 is positive for n = 2 (Bethuel) and state Problem 3.4, the case where only some coordinate functions are bounded, as still open. They add that they do not know whether the weak-closedness results for the solution spaces of (2.4) and (2.5) could be used to construct counterexamples.

Per Problem 3.4 on PDF page 9, let u = (u_1, ..., u_{n+1}) in W^{1,n}(Omega, R^{n+1}) be a weak solution of the H-system (2.5) with H: R^{n+1} -> R bounded and Lipschitz, in the higher-dimensional setting n > 2 of Problem 2.4. Assume that k of the coordinate functions u_i are bounded, for some k in {1, ..., n}. Decide whether u must be continuous: success is a proof for a stated k and n, or a discontinuous weak solution meeting all hypotheses.

The case n = 2 is excluded as already settled: the paper says the answer to Problem 2.4 is positive there by Bethuel, with no boundedness assumption needed. An argument that needs all n+1 coordinates bounded also falls outside the question, since k ranges only up to n.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1606.07891'
PDF_SHA256 = '8f0fac28847dbe83b926a62c81acb66840e51a426bcf504744f0fecf6e4219b1'
EVIDENCE = [(9, 'that only some coordinate functions are bounded'), (4, 'the answer is positive, see Bethuel')]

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
