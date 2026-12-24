"""Some consequences of Caristi's fixed point theorem, partial answers to some known open problems and its applications

Corollary 2.3 is proved, so this is a reproduction task. Open Problem 2 (set-valued weak contractions into CB(X)) is answered only under extra conditions in Theorem 2.1, whose hypotheses are cut off in the excerpt; the compact-valued case is attributed to Amini-Harandi.

Reproduce Corollary 2.3 (p. 3): let (X,d) be a complete metric space and T: X → X satisfy d(Tx,Ty) ≤ η(d(x,y)) for all x, y, where η: [0,∞) → [0,∞) is lower semicontinuous, η(t) < t for every t > 0, and η(t)/t is non-decreasing. Prove that T has exactly one fixed point, deriving existence from Caristi's Theorem 1.1 via a function φ(x,y) built from d(x,y) and η(d(x,y)) as the paper's proof indicates. Success requires both existence and uniqueness, with each hypothesis on η used explicitly.

T(x) = x + 1/x on [1,∞) satisfies |Tx − Ty| = |x − y|(1 − 1/(xy)) < |x − y| but has no fixed point. For each distance t the ratio tends to 1 as x, y → ∞, so no single η with η(t) < t bounds it; the corollary correctly excludes this map, showing pointwise strict contraction is insufficient.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1506.05060'
PDF_SHA256 = '28846ac2647d132d44b9007c3cdb1e26be543c9e16d139bf34ecb86ad8154099'
EVIDENCE = [(3, 'be a lower semi continuous mapping such that'), (3, 'a non-decreasing map. Then T has a unique fixed point')]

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
