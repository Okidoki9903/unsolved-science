"""Some open questions about line arrangements in the projective plane

Known per the paper: density of slopes in [2, 2.375] from a family over Q. Open: the rest up to 5/2; the paper says only that infinitely many non-quasi-trivial simplicial arrangements over Q (Question 1) could in principle settle it.

For arrangements of lines in the projective plane defined over Q, consider the Chern slope, the ratio of the logarithmic Chern numbers c1-bar squared over c2-bar. Decide Question 7 (PDF page 12): is the set of accumulation points of these slopes exactly the interval [2, 5/2]? Success is either a proof that every point of (2.375, 5/2] is a limit of slopes of rational arrangements, or a proof that some point of that interval is not an accumulation point.

Reproving density in [2, 2.375] is not progress; the open content lies strictly above 2.375. A family of complex arrangements with slopes accumulating in ]5/2, 8/3] would not answer it either, since that zone is purely complex and the question is restricted to Q.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.revistaproyecciones.cl/index.php/proyecciones/article/download/5277/4010'
PDF_SHA256 = '8649e07f594d3337e155d83f894e6ebff9d33b00b807087878f54758fe007c7e'
EVIDENCE = [(12, 'Is the set of accumulation points of Chern slopes'), (12, 'the Chern slope is dense in')]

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
