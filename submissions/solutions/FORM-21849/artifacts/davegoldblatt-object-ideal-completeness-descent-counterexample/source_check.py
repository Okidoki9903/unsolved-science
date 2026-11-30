"""A Counterexample to the Open Question on Object Ideals

Established: a negative answer in arbitrary exact categories via Theorem 1; the abstract notes a finite-dimensional instance from a radical-square-zero algebra on the two-cycle. Not settled by the excerpt: weakly idempotent complete exact categories, since the construction is stated to be intrinsically non-weakly-idempotent-complete and the positive results under extra hypotheses are not listed here.

Reproduce Theorem 1 (PDF page 1): let B be an abelian category with enough projectives and λ an isomorphism-invariant integer-valued function on objects, additive on short exact sequences, with λ(P)=0 for every projective P and λ(S)>0 for some S. Let A be the full subcategory of objects M with λ(M)≥0 under the induced exact structure, and P=Proj(A). Success is a proof that (I(P), I(A)) is a complete ideal cotorsion pair of object ideals, that the object pair (Ob(I(P)), Ob(I(A)))=(P, A) is not complete (exhibit an object lacking one of the required special conflations), and that A is not weakly idempotent complete.

Drop the hypothesis λ(S)>0, for example λ identically 0: then A=B and the object pair (Proj(B), B) is complete, since enough projectives gives a conflation K→P→M and M→M→0 serves as the special preenvelope. A correct proof must therefore use the positivity of λ somewhere to produce the failure.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2609.14382'
PDF_SHA256 = 'd1d11997534c1caf0828f2ac3bea813683d5984a9cdbf238cceb241b371bb857'
EVIDENCE = [(1, 'is a complete ideal cotorsion pair of object ideals'), (1, 'invariant under isomorphisms and additive on short exact sequences')]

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
