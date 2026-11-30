"""On two open problems of the theory of permutable subgroups of finite groups

Proved: the sublattice property (Theorem A) and the distributivity characterization (Theorem B, Corollaries 1.5–1.7). Open per the authors: conditions for modularity.

Input: a partition σ of the primes and a finite σ-full group G, meaning G has a complete Hall σ-set. Task: find necessary and sufficient conditions on G under which the lattice of all σ-permutable subgroups of G, a sublattice of L(G) by Theorem A, is modular. This is the open first part of Question 1.4. Success means a proved criterion that is consistent with Theorem B, since every distributive lattice is modular.

Take the one-block partition σ = {P}. Every finite group G is then σ-full, because its complete Hall σ-set is {G}. It is also σ-nilpotent (G = H1 with t = 1), so by Example 1.3(i) every subgroup of G is σ-permutable and Lσper(G) = L(G). In this case a proposed criterion must therefore decide exactly when the full subgroup lattice L(G) is modular, and a criterion that gets this case wrong is invalid. A submission that only restates Theorem B's distributivity conditions answers the other half of Question 1.4, not this one.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://doi.org/10.5486/pmd.2019.8473'
PDF_SHA256 = '1d34ab6f3d628a5a0d2cee5a7f21694a08759dd15e52731ddc98eb5db3452d95'
EVIDENCE = [(3, 'We do not know under which conditions on G'), (2, 'if and only if every subgroup of G is')]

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
