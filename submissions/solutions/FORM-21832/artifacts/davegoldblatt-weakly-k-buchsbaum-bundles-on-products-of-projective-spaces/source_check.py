"""25 open questions about vector bundles and their moduli

The authors establish nothing new here. They recall that A(X) is all ample line bundles on products of projective spaces and that bundles in A(P^n, r) split, and they state that no complete classification of k-Buchsbaum bundles exists. Question 8 is open.

Following Question 8 and the authors' suggested starting point (PDF page 5): let X be P^a x P^(n-a) with 1 <= a <= n-1, or (P^1)^n, with n >= 2; here A(X) is the set of all ample line bundles. Fix a positive integer k and a nonempty subset Sigma of A(X), either a single ample L or all of A(X). Give necessary and sufficient conditions for a vector bundle E on X to be weakly k-Buchsbaum with respect to Sigma, meaning that for every L in Sigma and every natural t the multiplication map H^0(L^k) tensor H^0(E tensor L^t) -> H^0(E tensor L^(t+k)) is injective or surjective. Success is a complete characterization for at least one of the two families with k and the nonempty Sigma stated, plus a comparison between the two families.

Checking the maximal-rank condition for one ample L does not establish it for Sigma = A(X), since Definition 2.7 quantifies over every L in Sigma. Likewise, the Horrocks splitting criterion for A(P^n, r) characterizes vanishing intermediate cohomology, a different condition, so restating it does not answer Question 8.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2106.06434'
PDF_SHA256 = 'b5c9db31ec32b0adbba1443b66919121cbdadee7e63b5cbea6f8f7a989fcab8d'
EVIDENCE = [(5, 'We suggest starting with the cases of'), (5, 'it is either injective or surjective')]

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
