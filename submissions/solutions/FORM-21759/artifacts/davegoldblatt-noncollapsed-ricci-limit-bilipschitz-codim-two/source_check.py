"""Conjectures and Open Questions on the Structure and Regularity of Spaces with Lower Ricci Curvature Bounds

The survey poses this as open and calls it subtle. On this question it records Example 2.3 only as an obstruction to bi-Lipschitz charts built from harmonic or distance functions on B_1(p). It gives no answer either way.

Following Open Problem 2.2 (p. 3): let pointed Riemannian n-manifolds (M_i, g_i, p_i) converge to (X, d, p) with Ric_i >= -lambda and Vol(B_1(p_i)) > v > 0. Decide whether there is a subset of X of codimension two outside of which X is bi-Lipschitz to a manifold. Success is a proof under exactly these two hypotheses, or a limit space satisfying them for which no such subset exists.

A topological answer does not meet the criterion. In Example 2.3 (Colding–Naber [7]) the limit space X is homeomorphic to R^n and every tangent cone is R^n. Yet no homeomorphism of B_1(p) onto its image that is harmonic or a collection of distance functions is bi-Lipschitz. A homeomorphism to a manifold off a codimension-two set, or a chart of that type on a ball around such a point, therefore does not supply the bi-Lipschitz structure the question asks for. The example is a single distinguished point and does not settle the question either way.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2010.10031'
PDF_SHA256 = '25ba498d016fbcede448b0f44eb0ebc96bcebf801851211f75c6fb72ecce8042'
EVIDENCE = [(3, 'to a manifold away from a set of codimension two'), (3, 'harmonic or a collection of distance functions')]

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
