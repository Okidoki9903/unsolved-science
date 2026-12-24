"""Stability of homomorphisms, coverings and cocycles II: Examples, applications and open problems

The authors prove Theorem 6.4 (Conjecture 6.1 implies non-sofic groups exist, using work of Gohla-Thom cited as in preparation); Conjecture 6.1 itself and the existence of non-sofic groups (Problem 6.3) remain open.

Per Conjecture 6.1 on PDF page 22, let G be a simple p-adic Lie group of rank d >= 3 with p >= p(d) sufficiently large, B its Bruhat-Tits building, and Gamma any lattice of G. Prove that the cocycle Cheeger constant with permutation coefficients satisfies h_1(Gamma\B, Sym) > 0. The paper notes that much less suffices for Theorem 6.4: inequality (6.1) for a single suitable lattice Gamma_0 in Sp(2n, Q_p), with n and p fixed, would already count as a significant partial result.

Conjecture 6.1 concerns the cocycle Cheeger constant h_1 with Sym coefficients, which the paper keeps distinct from the coboundary constant h^B_1 (compare Problems 6.5 and 6.6 on PDF page 23). In the F2 setting of Problem 1.3, PDF page 3 notes that a quotient Gamma\B by a cocompact lattice can have a vanishing coboundary Cheeger constant (see [Lub87]), so a coboundary-expansion statement is a different claim from (6.1) and can fail there. An expansion result with F2 coefficients, as in [KKL16] and [EK16], also does not establish (6.1), which is stated for Sym coefficients and which the authors say they cannot currently prove.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2311.06706'
PDF_SHA256 = '52626b17269b1dd3e55f566eb6ea91424f01c19587a6ed12fa70c1b695321ed3'
EVIDENCE = [(22, 'we are currently not able to prove the above'), (3, 'can have a vanishing coboundary Cheeger constant')]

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
