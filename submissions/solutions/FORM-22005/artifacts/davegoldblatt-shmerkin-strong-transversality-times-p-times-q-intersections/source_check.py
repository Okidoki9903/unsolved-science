"""On Furstenberg's intersection conjecture, self-similar measures, and the $L^q$ norms of convolutions

The author proves the strong (affine-image, box-dimension) version, which implies Conjecture 1.1. A proof only for g the identity with Hausdorff dimension on the left recovers the conjecture but not Theorem 1.2.

Reproduce Theorem 1.2 (packet page 5). Let p, q ≥ 2 be multiplicatively independent integers, A and B closed subsets of the circle [0,1) invariant under multiplication by p and by q modulo 1 respectively, and g any invertible affine map of the line. Show that the upper box-counting dimension of A ∩ g(B) is at most max(dimH A + dimH B − 1, 0). Success requires the bound for every such g and for upper box dimension, with Hausdorff dimensions on the right-hand side.

Take p = 2, q = 4 and B = A, a closed ×2-invariant set with Hausdorff dimension strictly between 0 and 1. A is also ×4-invariant and A ∩ B = A has dimension dim A > 2 dim A − 1, so the inequality fails. The correct statement excludes this pair because 2 and 4 are multiplicatively dependent.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1609.07802'
PDF_SHA256 = 'be918d5906a02c1ff17bedcc2cdb15c1c2559c6da2198bf0818b251157d824dd'
EVIDENCE = [(5, 'and for any invertible affine map'), (3, 'with p and q multiplicatively independent')]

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
