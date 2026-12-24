"""A List of Open Problems in Number Theory Posed by Ibn al-Khawwām (13th Century): Historical and Arithmetic Analysis

The author records that the equation reduces to a quartic solvable by Ferrari's method and that Abdeljaouad reduces it further to a cubic. Nothing in the excerpt presents Problem 28 as unsolved.

Reproduce the Resolution of Problem 28 (PDF page 8): solve 10*sqrt(x^2 - (x^2/3 + x)) = x^2/3 + x. Square both sides and clear denominators to get the quartic x^4 + 6x^3 - 591x^2 + 900x = 0, that is x*(x^3 + 6x^2 - 591x + 900) = 0. Solve it by radicals (Ferrari's method, as the Resolution states), then test every root against the unsquared equation. Success is the complete root list, each root checked for x^2/3 + x >= 0; the radicand is then automatically nonnegative, since 100 times it equals the square of the right side.

x = 0 is a genuine but degenerate root (both sides vanish). The cubic factor x^3 + 6x^2 - 591x + 900 changes sign on (1,2), (20,21) and (-29,-28), with values 316/-250, -520/396 and 200/-1304, so all four roots of the quartic are real. The three nonzero roots are irrational, since a rational root would be an integer divisor of 900. The right side x^2/3 + x is negative only for -3 < x < 0, where the cubic stays positive (2700 at -3, decreasing to 900 at 0). Squaring therefore introduces no extraneous root: a submission that discards the negative root as extraneous, or that reports non-real roots, must be rejected. The excerpt breaks off before Abdeljaouad's cubic is displayed, so no identification with it is claimed.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2511.08400'
PDF_SHA256 = '9f0d3d47608e347b70dd60d79ef4e30a0a9d2f1e01a658f828953af4895fa54a'
EVIDENCE = [(8, 'the root of the result is equal to one third of the square plus its root'), (8, 'the problem reduces to a quartic equation')]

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
