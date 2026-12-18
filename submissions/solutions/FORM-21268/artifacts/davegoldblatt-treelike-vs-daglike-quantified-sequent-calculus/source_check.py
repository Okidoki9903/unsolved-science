"""Some open problems in bounded arithmetic and propositional proof complexity (research proposal paper)

Known per the paper: G_0 =p G*_0, G_i =p G*_{i+1} for TAUT_i with i > 0, G*_1 =p extended Frege, and BPLK =p G. Same-level G_i versus G*_i for i > 0 is stated as unknown as of 2005.

Consider Gentzen-style quantified propositional sequent calculi. G_i restricts cuts to formulas with at most i quantifier alternations (Σ^q_i), and G*_i is its treelike version. For a fixed i ≥ 1, viewed as proof systems for the same tautology class, determine whether G_i and G*_i are polynomially equivalent (p. 4). Success means either a polynomial simulation of G_i by G*_i, or a family of tautologies with polynomial-size G_i proofs but superpolynomial-size G*_i proofs.

Proving that Frege is polynomially equivalent to treelike Frege (G_0 =p G*_0) only reproduces the known i = 0 case. Likewise, citing G_i =p G*_{i+1} for TAUT_i compares adjacent levels and does not settle the same-level question.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.cs.toronto.edu/~alan/papers/alanorp.pdf'
PDF_SHA256 = '26812cfe35d9e134cc2a9c11ca607bed06cab7dd0fd1f94b13e100deb33c631d'
EVIDENCE = [(4, 'but this is unknown for i > 0'), (4, 'Frege is p-equivalent to treelike Frege')]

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
