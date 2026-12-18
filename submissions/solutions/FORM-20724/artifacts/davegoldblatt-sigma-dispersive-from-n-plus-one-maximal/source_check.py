"""On an open problem of σ-soluble groups

Source excerpts are from arXiv:1805.05097v1, 'On an open problem of Skiba' (Wu, Zhang, Guo); the catalog title differs and the numbering is that of the arXiv version. The authors state Theorem 1.3 and Corollary 1.4 as their results, answering Skiba's problem positively, and recover Mann's known result as Corollary 1.5; the proof of Theorem 1.3 is not in the excerpts. This is a solved problem to be reproduced, and the excerpt states nothing as remaining open.

Reproduce Theorem 1.3 on page 3. Let σ be a partition of the primes and G a finite σ-soluble group with |σ(G)| = n in which every (n+1)-maximal subgroup is σ-subnormal. Prove G is σ-dispersive: it has a normal series 1 = G_1 < ... < G_{t+1} = G and a complete Hall σ-set {H_1, ..., H_t} with G_i H_i = G_{i+1} for all i. A complete proof should also give Corollary 1.4, where |σ(G)| ≥ n.

Corollary 1.4 covers |σ(G)| ≥ n, and for the partition into single primes it must reduce to Mann's Corollary 1.5 (n-maximal subgroups subnormal and |π(G)| ≥ n − 1 give a Sylow tower). A group with |σ(G)| < n whose (n+1)-maximal subgroups are σ-subnormal is outside both statements, so a proof that never uses the count |σ(G)| against the maximality depth claims more than the paper does.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1805.05097'
PDF_SHA256 = 'ae679bf8cb296a5e894b07b769f98df014b822fbd9ab4d809dc9842df5a6bf5c'
EVIDENCE = [(3, 'we give a positive answer to the above problem'), (3, 'then G has a Sylow tower')]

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
