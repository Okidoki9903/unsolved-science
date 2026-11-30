"""Dilute Bose gas with three-body interaction: Recent results and open questions

Established in the authors' cited work: a grand canonical upper bound with error of order N^(1/2) and a canonical upper bound with error of order N^(2/3). Conjectured and open: the two-term expansion with O(1) remainder, in particular its lower bound.

Take the N-boson Hamiltonian with three-body interaction in the Gross-Pitaevskii scaling of equation (16), under the assumptions on the potential attached to (16) in the paper. Let E_GP(N) be its ground state energy at fixed particle number N and e_GP the Gross-Pitaevskii energy per particle. Prove Conjecture 5 (page 12): E_GP(N) = N e_GP + C N^(1/2) + O(1) for a constant C independent of N. Success requires a lower bound and an upper bound with the same coefficient C of N^(1/2) and an O(1) remainder.

An upper bound E_GP(N) <= N e_GP + C N^(1/2) with an unidentified constant C is insufficient. The paper already has that order over the whole Fock space, has N^(2/3) at fixed N, and says a refinement of its method would reach N^(1/2) at fixed N; what is missing is the lower bound and the identification of the coefficient.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2202.13967'
PDF_SHA256 = 'f3f4a7851d3ba6778bfc2cef53a72947c2110d225d8db37d95164a5bfc98017c'
EVIDENCE = [(12, 'The main question is to get the matching lower bound'), (12, 'grand canonical energy (the infimum over the whole')]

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
