"""Note on an Open Problem for Algebraic Inequality

The note establishes (3) for r>1 and the reversed chain (4) for 0<r<4/5, refining Qi's lower bound b/(b+delta); it establishes nothing in 4/5<=r<=1, and Qi's inequality (2) was already a proved theorem.

For real b>a>0, delta>0 and r in the band left uncovered by Theorem 1 on page 1 (4/5 <= r <= 1), decide the direction of ((b+delta-a)/(b-a) * (b^(r+1)-a^(r+1))/((b+delta)^(r+1)-a^(r+1)))^(1/r) against [b^b/a^a]^(1/(b-a)) / [(b+delta)^(b+delta)/a^a]^(1/(b+delta-a)). Success = a proof valid for all admissible (a,b,delta) at each such r, or an explicit admissible (a,b,delta) with r in that band that violates the upper bound.

A submission that proves the upper bound at r=2 and concludes it 'therefore holds for all positive r' must be rejected, since Theorem 1(ii) asserts the opposite inequality for 0<r<4/5; only the band 4/5<=r<=1 is genuinely at issue.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://rgmia.org/papers/v7n4/algineq.pdf'
PDF_SHA256 = '1ef564ed4a979f09882fcb0a92f481c7e899dac48c99ecab6ed1ac987d072777'
EVIDENCE = [(1, 'The upper bound in (3) is best possible'), (1, 'The open problem should be stated as following')]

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
