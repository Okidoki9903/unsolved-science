"""The Third Boundary Value Problem of Potential Theory for the Exterior Ball and the Approximation behaviour of the solution; a Novel Open Problem

The paper states six-fold equivalences of approximation rates as Theorem 1.1 and Theorem 2.1, in the setting the abstract describes as exterior Dirichlet and Neumann problems for the unit ball treated by semigroup theory; the excerpt shows no proofs. The open problem concerns Robin's problem, and its exact statement is not in the excerpt.

Reproduce Theorem 1.1(a), (i)⇔(ii) (PDF p. 4). For α in (0,1] and h on the sphere S, put w_A(r,φ,θ;h) = V_A(t)h(φ,θ) with r = e^t. Show that ‖w_A(·,r;h) − h‖ in L^2(S) is O((log r)^α) as r→1+ if and only if ‖r_A(·;λ;h) − h‖ in L^2(S) is O(λ^(-α)) as λ→∞, and likewise o(log r) ⇔ o(λ^(-1)). The excerpt writes r_A out as λR(λ;A)h only in Theorem 2.1 (PDF p. 6); take V_A, A and r_A for Theorem 1.1 from the source's own definitions. The Robin problem is not part of this task; its formulation is not in the excerpt.

The rates pair row by row and only for α in (0,1]: o(log r) in (i) corresponds to o(λ^-1) in (ii), while O((log r)^α) corresponds to O(λ^-α). A claim pairing o((log r)^α) with o(λ^-α) for α < 1 is not what the theorem states. Robin's problem is excluded: the abstract says its solution is not a semigroup of operators.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1901.04450'
PDF_SHA256 = '7e8eb4d073ff4867f45cab3718ef439f2cb8164d101dd6378534f2f59ff89b7b'
EVIDENCE = [(4, 'the following six assertions are equivalent'), (1, 'the solution of which is not a semigroup of operators')]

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
