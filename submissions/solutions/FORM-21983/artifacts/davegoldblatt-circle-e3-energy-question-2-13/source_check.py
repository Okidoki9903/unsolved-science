"""The proof of the l^2 Decoupling Conjecture

The authors prove decoupling (Theorem 1.1) and state that the separated case of the E_3 bound follows from Theorem 2.2. They pose the unrestricted bound (Question 2.13) as open. Its lattice-point case (Question 2.14) is reported as a question previously posed in reference [7], not as a new question of this paper.

Scope the task to Question 2.13 (page 10): for S the unit circle S^1 or the truncated parabola P^1, decide whether every finite Λ ⊂ S satisfies E_3(Λ) ≤ C_ε |Λ|^(3+ε) for each ε > 0, where E_3 is the additive energy defined in the paper's Section 2 (the excerpt does not restate the definition, so take it from there). Success is a proof valid for arbitrary finite Λ with a constant depending only on ε, or an explicit family of point sets that violates the bound.

A proof covering only sets whose points are |Λ|^(-C)-separated is insufficient, because page 10 says that case already follows from Theorem 2.2. The test case is Question 2.14, lattice points on the circle of radius N^(1/2): after rescaling they are only N^(-1/2)-separated while their number is far smaller than any power of N, so Theorem 2.2 does not reach them.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1403.5335'
PDF_SHA256 = 'd4240e5d8f6d42e7e0085241dd2de7b0e896a9546e1f7eba87cf376186d0a2f5'
EVIDENCE = [(10, 'seems to be harder than its three dimensional analogue'), (10, 'Theorem 2.2 is too weak to answer this question')]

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
