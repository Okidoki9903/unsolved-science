"""Open problems in the theory of completely positive and copositive matrices

The authors pose this as an open question and prove nothing about it in the excerpt. They note that a rational factorization would be a membership certificate and that a polynomial coding-length bound would be a further, separate requirement.

Following Section 4.1 (PDF p.7): let A be an n×n matrix with integer entries that is completely positive, i.e. A = BB^T for some entrywise nonnegative real B, not necessarily square. Decide whether A always has a rational cp-factorization, i.e. a representation A = Σ_{i=1}^k α_i b_i b_i^T with every α_i rational and every b_i in Q^n, where, as required for a cp-factorization (B ≥ 0 in the source's definition) and for it to certify A ∈ CP_n, the α_i are nonnegative and the b_i are entrywise nonnegative. The display as printed in the excerpt shows only the rationality conditions. Success is a proof for all n, or one explicit integer completely positive matrix with a proof that no rational cp-factorization exists.

A decomposition A = Σ α_i b_i b_i^T with rational data but some negative α_i or some b_i with a negative entry does not count: it is not a cp-factorization in the source's sense (B ≥ 0) and would not certify A ∈ CP_n. A nonnegative real B with irrational entries and BB^T = A is the hypothesis, not an answer. A rational cp-factorization whose coding length is not polynomially bounded in that of A would settle existence but, per the source, would still not give NP-membership.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://journals.uwyo.edu/index.php/ela/article/download/1477/1477'
PDF_SHA256 = 'bcf9a3c5a7fba7081280677666fde8038a84928b1637f98cae030e3b764042de'
EVIDENCE = [(7, 'all of whose entries are integral'), (7, 'such a factorization would be a certificate for')]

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
