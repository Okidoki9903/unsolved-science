"""The Borel Conjecture for hyperbolic and CAT(0)-groups

Established: topological rigidity in dimension ≥ 5 for closed aspherical manifolds with fundamental group in B (Theorem A). Also established, for G ∈ B with coefficients in any additive G-category: K-theoretic assembly bijective in degrees m ≤ 0 and surjective in degree 1, and L-theoretic assembly an isomorphism (Theorem B). Dimension 4 is covered only under the additional assumption that the fundamental group is good in Freedman's sense. Reported, not proved here: Proposition 2.2, on which Theorem B for CAT(0) groups depends, is proved in reference [6]. Not established in this paper: injectivity of the K-theoretic assembly map in degree 1, or any statement about higher K-theory.

Reproduce Theorem A (packet page 2). Let M be a closed aspherical manifold of dimension ≥ 5 whose fundamental group lies in the authors' class B, which contains word-hyperbolic groups and groups acting properly, isometrically and cocompactly on a finite-dimensional CAT(0) space. Show that every homotopy equivalence from a closed manifold to M is homotopic to a homeomorphism. A valid route is the reduction in Proposition 0.3 (packet page 3) from the assembly-map statements of Theorem B: K-theory bijective in degrees ≤ 0 and surjective in degree 1, L-theory an isomorphism.

Davis constructed, for every n ≥ 4, closed aspherical manifolds whose universal cover is not homeomorphic to Euclidean space, so they support no metric of non-positive sectional curvature (PDF page 4). Their fundamental groups are finite-index subgroups of Coxeter groups and therefore lie in B. The Farrell–Jones result for non-positively curved Riemannian manifolds does not reach these examples. Theorem A does yield their topological rigidity when the dimension is at least 5. A submission that only covers manifolds supporting non-positive sectional curvature does not establish Theorem A.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/0901.0442'
PDF_SHA256 = 'd7b6804ddea5a5f0d05ce873bd922c2715aeae428c7aaccf7302c3affde9c2f7'
EVIDENCE = [(2, 'Let M be a closed aspherical manifold of dimension'), (4, 'cover is not homeomorphic to Euclidean space')]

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
