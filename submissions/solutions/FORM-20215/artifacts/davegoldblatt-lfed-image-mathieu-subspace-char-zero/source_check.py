"""Some open problems on locally finite or locally nilpotent derivations and ℰ-derivations

The author proposes the conjecture, gives examples showing its hypotheses are needed, and proves it for algebraic locally finite or locally nilpotent derivations and E-derivations of characteristic-zero integral domains. The statement for arbitrary K-algebras is left open.

Target Conjecture 1.5 (page 4): let K be a field of characteristic zero, A a K-algebra, and δ either a locally finite K-derivation or a locally finite K-E-derivation, meaning δ = I − φ for a K-algebra endomorphism φ. Prove that Im δ = δ(A) is a two-sided Mathieu subspace of A in the sense of the paper's Definition 1.1, or exhibit a characteristic-zero pair (A, δ) meeting all hypotheses whose image fails that definition. Re-deriving the case the abstract reports as proved (algebraic derivations and E-derivations of integral domains of characteristic zero) is a reproduction, not a resolution.

Example 2.7 takes δ = I − φ with φ the Frobenius endomorphism of F_p[x] and shows the radical of Im δ is {0}, so δ maps every F_p-subspace to a Mathieu subspace. It neither supports nor refutes Conjecture 1.5, because the base field has characteristic p, where the paper says the conjectures do not extend to all algebras.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1701.05992'
PDF_SHA256 = 'a0d919844c804308f195a84f0dc921730f8bbdb283c8bb8cceed6553ddc7948f'
EVIDENCE = [(4, 'the following two conjectures seem to be more plausible'), (7, 'can not be extended to all the algebras')]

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
