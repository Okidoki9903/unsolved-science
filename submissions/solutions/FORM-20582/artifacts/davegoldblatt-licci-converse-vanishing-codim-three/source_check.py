"""Complete intersection liaison and Gorenstein liaison: new results and open problems

Quoted as established: the modules H^i_m(K ⊗ I) are CI-liaison invariants and vanish for licci X in codimension 3. Posed as open: the converse. Whether all ACM subschemes are glicci (Question 6.3) is a separate open question.

Following Question 6.1 (p. 16): let X ⊂ P^(n+3), n > 0, be an arithmetically Cohen–Macaulay closed subscheme of codimension 3 with homogeneous ideal I in the polynomial ring R and canonical module K of R/I. Decide whether vanishing of the local cohomology modules H^i_m(K ⊗_R I) for every 0 ≤ i ≤ n forces X to be licci, i.e. in the complete intersection liaison class of a complete intersection. Success is a proof for all such X, or one explicit non-licci ACM codimension 3 subscheme with all n+1 modules zero.

In Remark 6.2 the curves D_t ⊂ P^4, cut out by the maximal minors of a t×(t+2) matrix of linear forms, are glicci, yet H^0_m(K ⊗ I) changes with t. So these modules are not Gorenstein-liaison invariants, and an argument that only produces Gorenstein links to a complete intersection does not answer the question, which concerns complete intersection links.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://lematematiche.dmi.unict.it/index.php/lematematiche/article/download/275/252'
PDF_SHA256 = 'c9b4e175d24f08dc97a7264b3f7b7a1cdc0ba6c8bdd024bd6785e48c328168c3'
EVIDENCE = [(16, 'which, to my knowledge, is still open'), (16, 'is not a G-liaison invariant')]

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
