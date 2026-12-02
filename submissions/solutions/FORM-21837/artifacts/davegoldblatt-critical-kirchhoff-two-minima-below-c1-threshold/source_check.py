"""On an Open Question of Ricceri Concerning a Kirchhoff-Type Problem

The authors prove existence of two global minima for N ≥ 4 at the critical exponent when a^((N-4)/2)·b ≥ C1(N), via weak lower semicontinuity (Lemma 2.1) and Ricceri's minimax theorem (Theorem 2.3). The complementary parameter range of Question 1.2 is not addressed in the excerpt.

Following Question 1.2 (PDF p.3), take a bounded domain Ω in R^N with N > 4, the critical exponent 2*, and a ≥ 0, b > 0 with a^((N-4)/2)·b < C1(N), the regime not covered by Theorem 1.1(a). Decide whether, for all sufficiently large λ and every convex C ⊆ L²(Ω) whose L²-closure contains H¹₀(Ω), some v* in C makes u ↦ (a/2)∫|∇u|² + (b/4)(∫|∇u|²)² − (1/2*)∫|u|^{2*} − (λ/2)∫|u−v*|² have at least two global minima on H¹₀(Ω). Success is a proof, or a counterexample for explicitly specified (N, a, b) in that regime.

The pair a = 0, b > 0 lies in the range quoted for Ricceri's subcritical result (every a ≥ 0, b > 0) but outside Theorem 1.1, which assumes a, b positive and the product inequality. An argument resting on Lemma 2.1's weak lower semicontinuity, proved only under that inequality, does not reach this case, and re-deriving Theorem 1.1(a) is not an answer.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journalmta.com/index.php/jmta/article/download/65/63'
PDF_SHA256 = '64dcca7ad2426723406ffba43d0030442bc38ff543fb12f7a08a3cddef5ac1a5'
EVIDENCE = [(3, 'Does the conclusion of Proposition 1 hold if'), (3, 'provided that a and b satisfies a suitable crucial inequality')]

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
