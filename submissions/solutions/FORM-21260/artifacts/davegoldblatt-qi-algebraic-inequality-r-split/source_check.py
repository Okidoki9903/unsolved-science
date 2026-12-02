"""On an Open Problem for an Algebraic Inequality

The author establishes the r > 1 and 0 < r < 4/5 cases and refines Qi's lower bound (1.2). The excerpt does not show the behaviour for 4/5 ≤ r ≤ 1.

Reproduce Theorem 1.2 (PDF p. 2) for reals b > a > 0 and delta > 0. Let L(r) = ( ((b+delta-a)/(b-a)) * ((b^{r+1}-a^{r+1})/((b+delta)^{r+1}-a^{r+1})) )^{1/r}, where the exponent 1/r applies to the entire product, as the displayed formulas (1.1)-(1.3) show; and let U = [b^b/a^a]^{1/(b-a)} / [(b+delta)^{b+delta}/a^a]^{1/(b+delta-a)}. Part (i): prove L(r) < U for r > 1, with U best possible. Part (ii): prove L(r) > U > b/(b+delta) for 0 < r < 4/5.

Take r = 1/2, which lies in (0, 4/5). By Theorem 1.2(ii), Qi's proposed bound L(r) < U is reversed there, so any argument asserting (1.1) for every positive r is refuted. A submission must also use the whole-product exponent: the variant with 1/r on the ratio alone does not approach b/(b+delta) as r tends to infinity, so it is not the quantity whose lower bound (1.2) calls best possible.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://ripublication.com/cma_files/cma1006.pdf'
PDF_SHA256 = 'bc162281bf2f6641cdc991be9371383b8e771b38758bea7d18b85e04a03d21a4'
EVIDENCE = [(2, 'should be decomposed with variable r evaluation'), (1, 'The upper bound in (1.1) is best possible')]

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
