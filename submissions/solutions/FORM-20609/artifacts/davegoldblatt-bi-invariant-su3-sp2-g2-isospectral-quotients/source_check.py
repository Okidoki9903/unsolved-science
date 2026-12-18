"""The spectral geometry of hyperbolic and spherical manifolds: analogies and open problems

The authors prove existence for every compact connected simple Lie group of dimension at least 4 other than these three. The excerpt does not say whether the three are true exceptions. Symmetric spaces of non-group type are deferred to Section 7.

Residual of Question 1.15 and Theorem 1.16 (p. 5): for each G among SU(3), Sp(2) and G2 with a bi-invariant metric g0, decide whether (G, g0) covers two manifolds that are isospectral (equal Laplace spectra, with multiplicities) and non-isometric. Success for a given group is an explicit pair of such quotient manifolds with the spectral equality and the non-isometry both proved, or a proof that no such pair exists. The three groups may be settled separately.

Theorem 1.16 (PDF page 5) proves existence for every compact connected simple Lie group of dimension at least 4 with a bi-invariant metric except possibly SU(3), Sp(2) and G2, so exactly these three groups are undecided and a construction for any other group does not answer the question. Existence cannot be assumed by analogy with the non-compact type, where Theorem 1.14 (McReynolds) gives isospectral non-isometric quotients for every irreducible space: the same page notes that many compact irreducible symmetric spaces do not cover any manifold at all. Question 1.15 asks for manifolds, so isospectral orbifold quotients do not count.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2305.10950'
PDF_SHA256 = 'e6a66b59575ab59a0695b5f57fe9b31e20f3940261660be7596cfd02c7dfc63d'
EVIDENCE = [(5, 'exception of G = SU(3), Sp(2), and G2'), (5, 'any manifold at all')]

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
