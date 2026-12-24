"""A Note on an Open Problem for Integral Inequality

Established in this note: the sufficient conditions in Theorem 1, including the reverse inequality for 2 ≤ t ≤ 3 and Corollary 1. Reported from earlier work: Yu–Qi's sufficient condition ∫f ≥ (b−a)^{t−1}. Not given in this note: a characterization of when (2) holds.

Reproduction task: let f be continuous on [0,1] with f(0)=0, and assume its first derivative satisfies 0 ≤ f'(x) ≤ 1 on [0,1]. Prove ∫_0^1 f^3 ≤ (∫_0^1 f)^2, with equality exactly when f ≡ 0 or f(x) = x. This is Corollary 1, the case t = 3, a = 0, b = 1 of Theorem 1(iii). Success means a full proof including the equality case. The note gives no necessary-and-sufficient condition for Qi's inequality (2) when t > 1. Such a characterization is not part of this task, and the note makes no claim about whether one exists.

f(x) = 2x violates the bound f' ≤ 1, and the inequality fails for it: ∫_0^1 8x^3 = 2 while (∫_0^1 2x)^2 = 1. So the upper derivative bound is scope-critical. f(x) = x gives 1/4 on both sides, so a claimed strict inequality for every nonzero f is false.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://rgmia.org/papers/v7n3/integ.pdf'
PDF_SHA256 = '9244fd6123eeecf079ad7d544ecd723f2b7c67fc1bdcb4d3ec311bf6853b7d2e'
EVIDENCE = [(1, 'Under what conditions does the inequality'), (2, 'its derivative of the first order is bounded by')]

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
