"""Ordered Banach algebras and multi-norms: some open problems

The source is a workshop problem list and proves nothing here. It records that universal representability appears to be open, and it treats representation on a Dedekind complete E as a separate question (Problem 3) because T → T** need not be a lattice homomorphism.

Take a Banach lattice algebra A, meaning a Banach lattice that is also a Banach algebra in which products of positive elements are positive. Following Problem 2 (page 2), decide whether every such A admits, for some Banach lattice E, an injective algebra homomorphism into the regular operators L^r(E) that preserves finite suprema and infima. Success is either a construction of E and the homomorphism valid for all A, or one explicit A for which no such E and homomorphism exist. Whether the representation can be made isometric for the regular or operator norm is a separate follow-up.

Showing that for some A the left regular representation a → L_a into L^r(A) fails to preserve suprema is not a counterexample. Problem 2 quantifies existentially over E and over the homomorphism, and the paper notes (citing [20]) that such a representation can exist without the left regular one having these properties.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s11117-017-0488-7.pdf'
PDF_SHA256 = '91dae694aa3fdf66e0ab1d89734151c1adac5d4fdf425492af72ba141297bb8c'
EVIDENCE = [(2, 'whether or not every Banach lattice algebra can be'), (2, 'not imply that the left regular representation possesses these properties')]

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
