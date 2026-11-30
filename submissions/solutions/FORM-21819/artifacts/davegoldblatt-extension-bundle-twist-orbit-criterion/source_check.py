"""On two open questions for extension bundles

Authors establish the orbit criterion, the exact orbit number (Theorem A) and tilting objects of Auslander bundles for weight type (2,a,b) (Theorem B). The excerpt leaves no residual open question.

Reproduce Proposition 2.3 (p. 4) for a weighted projective line with weight triple (p1,p2,p3). Take x = sum of l_i x_i with 0 <= l_i <= p_i - 2, and y, z in the grading group L. Show that the extension bundle E<x> is isomorphic to the twist E<y>(z) if and only if either y = x and z = 0, or for some j in {1,2,3}, y = l_j x_j + sum over i != j of (p_i - 2 - l_i) x_i and z = sum over i != j of (l_i + 1) x_i - c. Success is a proof of both directions (the paper compares classes in K_0); this verifies a proved result, not an open problem.

Case (ii) returns y = x only if p_i - 2 - l_i = l_i for both indices i != j, which forces two even weights. So with at most one even weight every x has three distinct partners, matching the factor 1/4 times the product of (p_i - 1) in Theorem A for m <= 1; a count ignoring case (ii) only recovers the earlier upper bound.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2401.02179'
PDF_SHA256 = '58e162b60866b83f9f1c37ee96810600f10408f284c91f67ef501a6bfc411d35'
EVIDENCE = [(4, 'describe which extension bundles are in the same orbit'), (2, 'via a Klein four-group action on certain set')]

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
