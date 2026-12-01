"""08431 Open Problems – Moderately Exponential Time Algorithms

Recorded in the source: the inclusion-exclusion baseline and the exact count for 2n = 14. Posed as open: a 2^(o(n^2)) counting algorithm (Question 1) and, separately, the exact count for 2n = 16 (Question 2).

Following Kaski's Question 1 (page 3), the input is n and the output is the exact number of distinct colorings of the edges of K_2n with colors {1,...,2n-1} in which edges sharing an endvertex receive distinct colors. Give an algorithm computing this number in time 2^(o(n^2)), or give evidence that no such algorithm exists. The baseline in the remark is O*(2^(n(n-1)/2)), as printed, obtained by counting vertex-colorings of the line graph by inclusion-exclusion.

An algorithm running in time 2^(c*n^2) with a smaller constant c than the baseline is not a solution, because the question asks for an exponent that is o(n^2). Deciding whether a coloring exists is also beside the point, since the source notes K_2n always admits one.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol08431/DagSemProc.08431.3/DagSemProc.08431.3.pdf'
PDF_SHA256 = 'b2a7456cc2f8582af3ac5566aa3945e79acc86e9e2b0f4b138bd0d4490bde87a'
EVIDENCE = [(3, 'Can one count the number of distinct edge-colorings of'), (3, 'edges sharing an endvertex have distinct colors')]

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
