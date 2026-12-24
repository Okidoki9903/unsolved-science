"""Higher rank Brill—Noether theory and coherent systems open questions

The author proves nothing here; he records Question 2.7 as open to his knowledge in 2021. Connectedness in rank 1 for beta > 0 is classical and is cited, not new.

Let C be a smooth projective curve over the complex numbers and n >= 2, with the Brill-Noether locus B(n,d,k) and Brill-Noether number beta(n,d,k) as defined in Section 1 of the paper. Decide Question 2.7 (page 6): whenever B(n,d,k) is non-empty and beta(n,d,k) > 0, is B(n,d,k) connected? Success is either a proof covering every such (n,d,k), or one explicit curve and triple where B(n,d,k) is non-empty, beta(n,d,k) > 0, and the locus splits into two disjoint non-empty closed-and-open subsets.

The rank 1 statement (i) on page 6, that B(1,d,k) is connected for any C when beta(1,d,k) > 0, is already known and does not answer the question. Non-emptiness must remain a hypothesis: for n >= 2 the rank 1 implication from beta >= 0 to non-emptiness is among the properties the paper says fail for some (d,k), so an empty locus with beta > 0 is not a counterexample.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2108.08169'
PDF_SHA256 = '18dfc5d7ca5dbaaa112b121c800b061fd83f83f5c37ab386a49760ea45b0d0f3'
EVIDENCE = [(6, 'following question remains (to my knowledge) open'), (6, 'with the possible exception of connectedness')]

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
