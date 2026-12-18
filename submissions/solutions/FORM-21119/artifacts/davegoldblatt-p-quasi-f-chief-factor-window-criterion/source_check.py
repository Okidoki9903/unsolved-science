"""On an open problem about $\pi$-quasi-$\mathfrak{F}$-groups

Authors prove the characterisation for π-quasi-F-groups (Theorem 1.3) and its p-case (Corollary 1.4) when F is a saturated formation containing the nilpotent groups. The excerpt states no remaining open question, including for formations outside that hypothesis.

Reproduce Corollary 1.4 (PDF p. 3). Let G be a finite group, p a prime and F a saturated formation containing all nilpotent groups. Let F_p(G) be the maximal normal p-nilpotent subgroup and F*_p(G) the product of all normal p-quasinilpotent subgroups. Prove G is a p-quasi-F-group if and only if every F-eccentric G-chief factor H/K between Φ(F_p(G)) and F*_p(G) of order divisible by p has all G-induced automorphisms inner.

An F-eccentric G-chief factor of order not divisible by p imposes no condition in Corollary 1.4, even if some element of G induces a non-inner automorphism on it. Dropping the divisibility restriction changes the statement: Theorem 1.2 ([5, Theorem B]) tests every F-eccentric chief factor, but between Φ(F(G)) and F*(G), and it characterises quasi-F-groups, not p-quasi-F-groups.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.numdam.org/item/10.4171/RSMUP/139-6.pdf'
PDF_SHA256 = '8298ea12322c8cdbdc593e1d7dcbddde647ef4dc86407544f2b7e2a8e8c54f15'
EVIDENCE = [(3, 'then we directly obtain the following corollary'), (3, 'is the product of all normal')]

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
