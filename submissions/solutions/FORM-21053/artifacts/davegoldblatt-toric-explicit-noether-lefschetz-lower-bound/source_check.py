"""Some open problems in Noether-Lefschetz theory for toric varieties

The author, surveying earlier work, establishes the lower bound n+1 (Theorem 4.1) and the upper bound h^{k−1,k+1}(X_f) (Theorem 4.3). The open problems of Section 6 (Oda and Hodge conditions; constructing components of a given codimension) are named but not stated in the excerpt, so none is asserted here.

This is a reproduction task, not an open problem: verify Theorem 4.1 (p. 3). Inputs are a Gorenstein projective simplicial toric variety P_Sigma of dimension 2k+1 with anticanonical class beta_0, a 0-regular primitive ample Cartier class eta, and a Cartier class beta with k*beta − beta_0 = n*eta for some n > 0. Assume the multiplication map S_beta ⊗ S_{n eta} → S_{beta + n eta} is surjective and H^q(P_Sigma, O(beta − q*eta)) = 0 for q = 1..2k. Success is a proof that codim Z ≥ n+1 for every irreducible component Z of NL_beta.

An argument that only places the Noether-Lefschetz locus inside a countable union of closed subschemes of positive codimension (the Theorem 3.8-type conclusion, p. 2) is insufficient, since it gives codimension at least 1 rather than the explicit n+1. The upper bound codim Z ≤ h^{k−1,k+1}(X_f) of Theorem 4.3 is a different inequality and does not establish Theorem 4.1.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.21711/231766362024/rmc608'
PDF_SHA256 = '408e9df5b69343e1661b9cb66a41856dee2bc089fe101a86573bd3c93ab417f4'
EVIDENCE = [(3, 'for every irreducible component Z of the Noether-Lefschetz locus'), (2, 'complement of a countable union of closed subschemes')]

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
