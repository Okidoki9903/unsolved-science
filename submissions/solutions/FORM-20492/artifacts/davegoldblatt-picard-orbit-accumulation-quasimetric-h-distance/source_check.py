"""Two open problems in the fixed point theory of contractive type mappings on quasimetric spaces

The excerpt establishes fixed-point conclusions under the extra H-distance and orbit hypotheses. The abstract claims a complete answer to Problem 1 and a partial one to Problem 2, but their content is not in the excerpt.

Reproduce Corollary 2.4 (page 5): let d be both a quasimetric and an H-distance on X, both in the paper's sense (the introduction identifies quasimetric spaces with b-metric spaces; the definitions of quasimetric and H-distance lie outside the excerpt), and let phi: X -> X be continuous or lambda-Lipschitzian, i.e. d(phi(x), phi(y)) <= lambda*d(x, y) for all x, y (page 3). Assume that for some e the Picard orbit e_n = phi^n(e) has an accumulation point and d(e_n, e_{n+1}) -> 0. Success is a proof of conclusion 1 (Fix(phi) is nonempty and every accumulation point of the orbit is a fixed point) and conclusion 3 (if d(phi^n(y), phi^{n+1}(y)) -> 0 for every y in X, then every periodic point is a fixed point).

A contraction on a complete quasimetric space where d is not an H-distance, or where no orbit is shown to have an accumulation point, lies outside Corollary 2.4, so the corollary cannot be cited as settling Problem 1. Conclusion 3 needs the limit condition at every point y, not only at the single point e of hypothesis (ii).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1701.00519'
PDF_SHA256 = '82f16a43c56f9a8d66a2c1e3f066354af68aff7ad6c6d901fdd2c675bb027827'
EVIDENCE = [(5, 'simultaneously a quasimetric and an H-distance'), (1, 'be a contraction on a complete')]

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
