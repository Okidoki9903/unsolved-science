"""The cubic case of the main conjecture in Vinogradov's mean value theorem

Proved here: Theorem 1.1 (k=3, all s, with X^ε loss) and the asymptotic formula of Theorem 8.1 for s ≥ 7. Theorem 1.2 for k ≥ 3, s ≥ k(k−1) is only announced, with proof deferred to a forthcoming paper.

Reproduce Theorem 1.1 (p.1). Let J_{s,3}(X) count integral solutions of x_1^j+…+x_s^j = y_1^j+…+y_s^j (1 ≤ j ≤ 3) with 1 ≤ x_i, y_i ≤ X. Show that for each ε>0, J_{s,3}(X) ≪ X^ε(X^s + X^{2s−6}). Per p.18, Corollary 7.3's bound J(X) ≪ X^{6+ε} establishes the main conjecture in full for J_{s,3}(X), which completes the proof of Theorem 1.1. Success is this bound for every natural number s. Removing the X^ε factor is not claimed.

Reject any single-term claim J_{s,3}(X) ≪ X^{2s−6+ε} for all s. For 1 ≤ s ≤ 3 the paper records J_{s,3}(X) = s!X^s + O(X^{s−1}) from diagonal solutions, and s exceeds 2s−6 there, so the X^s term is needed. Every one-term form in the paper is limited to a restricted range: the asymptotic formula of Theorem 8.1 holds only for s ≥ 7, and the announced Theorem 1.2 requires s ≥ k(k−1).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1401.3150'
PDF_SHA256 = '1081831ccb57e628676da98d2198d91e247b2934e28acaecc01f584af90e748c'
EVIDENCE = [(1, 'the first proof of the main conjecture'), (1, 'simply the diagonal ones with')]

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
