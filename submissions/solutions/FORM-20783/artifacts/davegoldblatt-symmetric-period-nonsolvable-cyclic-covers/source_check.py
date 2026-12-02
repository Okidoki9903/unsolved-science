"""On the Number and the Geometry of Hyperbolic Knots and Links with a Common Cyclic Branched Covering: Known Results and Open Problems

Established: a complete solution when G is solvable (Theorem 2.2), and restrictions coming from involutions with connected fixed point set, e.g. lifts of strong inversions (Theorem 2.8 for simple G). Open: the bound and group classification of Problem 2.9 in the non-solvable case where every quotient knot has symmetric period only.

Input: a closed orientable hyperbolic 3-manifold M whose finite isometry group G is non-solvable, such that every knot K in S³ for which M is a p-fold cyclic branched covering (p prime) is not strongly invertible but has symmetric period p. Task (Problem 2.9): find an upper bound on the number of such knots K and primes p, and determine which finite groups occur as isometry groups of such M. Success means a proved bound and/or a classification of the possible G. Problem 2.9 does not say whether the bound may depend on M, so a bound independent of M is the strongest form; exhibiting a single example M settles neither part.

A manifold with solvable isometry group is out of scope, because Theorem 2.2 (p.4) already gives a complete answer to Problem 2.1 when G is solvable. An argument whose reduction or examples rely on solvability therefore does not address Problem 2.9.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://rendiconti.dmi.units.it/volumi/38/08.pdf'
PDF_SHA256 = '448995f8b9575cd60acda0bbfed5e15c955b81feb605af47fefd4d6fa2379107'
EVIDENCE = [(8, 'Suppose that every knot K such that M is a p-fold'), (4, 'For solvable isometry groups, the following result implicit in')]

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
