"""On the Ramanujan conjecture over number fields

Proved: Theorems 1 and 2 (bounds with explicit δ > 0 over any number field). Open: the Ramanujan conjecture itself, i.e. the bound with no loss; the excerpt poses no new open problem.

Reproduce Theorem 2 (page 3). Let K be a number field with adele ring A and π a cuspidal automorphic representation of GL_n(A) with unitary central character, such that L(s, π, sym^2) converges absolutely for Re s > 1; with m = n(n+1)/2, prove the bound (1.1) toward Ramanujan with δ = 1/2 − 1/(m+1). Success is a proof valid for every number field, including those with infinite unit group. Over Q at a prime p this is equivalent to estimate (1.2): the sym^2 Dirichlet coefficient at p^ℓ is O(p^{ℓ(1 − 2/(m+1) + ε)}) for arbitrarily large ℓ.

Substituting n = 3 and n = 4 gives 5/14 and 9/22, matching Theorem 1, but n = 2 gives m = 3 and δ = 1/4, not 7/64. So δ_2 is not a direct substitution and needs the deduction the paper attributes to its reference [12]. An argument that works only over Q or imaginary quadratic fields adds nothing, since the paper's improvement concerns all other fields.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1003.0559'
PDF_SHA256 = '6a64f1c4dd5c0847f8874ec7ab8b46758891ee410e9ac4ab446aab29f3bce963'
EVIDENCE = [(3, 'Theorem 1 follows as a consequence of the next'), (2, 'all fields other than Q and imaginary')]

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
