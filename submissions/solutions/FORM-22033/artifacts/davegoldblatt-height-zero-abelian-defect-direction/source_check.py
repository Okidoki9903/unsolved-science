"""Quasi-isolated blocks and Brauer's height zero conjecture

Proved: (HZC1) for all finite groups (Thm 1.1). Also proved: the parametrisation of ℓ-blocks in the Lusztig series of quasi-isolated ℓ′-elements s ≠ 1 of simple simply connected exceptional groups for bad primes ℓ ≠ p (Thm 1.2); preservation of abelian defect groups under Bonnafé–Rouquier correspondence (Thm 1.3); an e-Harish-Chandra theory in that setting (Thm 1.4); and the characterisation of blocks of quasi-simple groups all of whose height zero characters have the same degree (Thm 1.5). The converse direction of Brauer's conjecture is not treated.

Reproduce Theorem 1.1 (p.1): for every finite group G, prime p and p-block B of G with abelian defect groups, every ordinary irreducible character in B has height zero. The source's route has two steps. First, the Berger–Knörr reduction (an alternative proof is due to Murai) shows this direction holds for all groups provided it holds for all quasi-simple groups. Second, the quasi-simple case uses the earlier results the paper cites: Olsson for covering groups of alternating groups, Broué–Malle–Michel and Broué–Michel for unipotent blocks, Cabanes–Enguehard for most blocks of finite reductive groups, and Blau–Ellers for central quotients of special linear and special unitary groups. It adds Theorem 1.3 (preservation of abelian defect groups for Bonnafé–Rouquier corresponding blocks). The remaining steps are in Section 8, Theorem 8.9. Success is the implication for all finite groups, not only one family.

The converse (every ordinary irreducible character of B has height zero implies B has abelian defect groups) is outside Theorem 1.1. The introduction says the paper is concerned with one direction only. Among the prior results the excerpt reports, both directions are stated for p-solvable groups (Gluck–Wolf). A statement that claims the full equivalence for all finite groups on the basis of this paper is rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1112.2642'
PDF_SHA256 = '157461eb4f08e995fe034493b17cf145338fb31c52333cc03930d901feb4df0e'
EVIDENCE = [(1, 'provided that it holds for all quasi-simple'), (1, 'both directions of the height zero conjecture for p-solvable groups')]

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
