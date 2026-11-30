"""Finite lattice representation problem

The preprint claims a representability criterion (Theorem 2.2), undecidability of representability, and nonrepresentable finite lattices. By part (iii) every finite lattice with at most 7 elements is representable. It does not compute the least counterexample size, the Busy Beaver constant, or L0's order table. Corollary 2.3 (PDF page 8) shows that a decider exists exactly when every representable lattice has a graph witness of computably bounded size, so combined with part (ii) no such computable bound exists. The source does not show peer review.

Status audit of Theorem 1.1 (PDF page 4), where 'representable' means isomorphic to the entire congruence lattice of a finite algebra. The preprint reports, without independent verification here: (i) representability is equivalent to the colored-graph criterion of Theorem 2.2; (ii) no Turing machine decides representability from a finite lattice's order table, which forces a negative answer because otherwise the constant 'yes' algorithm would decide it; (iii) a nonrepresentable lattice L0 of minimum cardinality exists, with |L0| > 7; (iv) recognizing full subgroup intervals [H, G] of finite groups is undecidable. Left unevaluated by the stated theorem are the minimum cardinality itself and the entries of L0's order table, whose description uses a Busy Beaver constant.

A finite algebra whose congruence lattice merely contains a copy of L as a proper sublattice does not represent L. The page-4 convention requires an isomorphism onto the whole congruence lattice, so such an embedding neither confirms representability nor conflicts with the negative answer.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Finite-Congruence-Lattices-Characterization-and-Undecidability-September-24-2026/paper.pdf'
PDF_SHA256 = 'd26d6cd6285de4f24158d37d1583bdee84a6426190e1b6df67853128e57d80f9'
EVIDENCE = [(4, 'Part (ii) resolves the finite lattice representation problem negatively'), (4, 'An embedding into a proper sublattice is not a representation')]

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
