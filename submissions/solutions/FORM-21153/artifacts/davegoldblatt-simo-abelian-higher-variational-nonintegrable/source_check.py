"""Open Problem 3: On the Integrability of Hamiltonian Systems

The author establishes nothing here; both questions are posed as open, with background and related questions deferred to reference [1], section 7.

Following Open Problem 3 (p. 1): take a complex analytic Hamiltonian system with a particular solution γ(t) such that, for every order k, the Galois group of the k-th variational equation along γ has abelian identity component, while the system is not Liouville–Arnold integrable with meromorphic first integrals. Task (a): give a characterization of such systems. Task (b): decide whether formal first integrals exist in a neighbourhood of γ. Success is a proved characterization or a proved existence or non-existence statement for formal integrals under exactly these hypotheses.

A system checked only at k = 1 (abelian identity component for the first variational equation) does not qualify, because the hypothesis is uniform over all k. Exhibiting a complete set of meromorphic first integrals also fails, since it contradicts the non-integrability assumption; question (b) asks only for formal integrals near γ.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://link.springer.com/content/pdf/10.1007/s12346-015-0172-x.pdf'
PDF_SHA256 = '9ffc7a609266753cde275580a07d21c732253904afe2f5143d902c9a393d0d7f'
EVIDENCE = [(1, 'complex analytical Hamiltonian system has a solution'), (1, 'Galois groups associated to the')]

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
