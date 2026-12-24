"""Hamilton decompositions of regular expanders: A proof of Kelly’s conjecture for large tournaments

Proved: Hamilton decompositions for large regular robust outexpanders (Thm 1.2), hence Kelly's conjecture for n ≥ n0 (Thm 1.1). Unresolved in the source: optimality of 3n/8 and the regular case below (3n − 4)/8.

Reproduce Theorem 1.1 (p.2): for every ε > 0 there is n0 such that every r-regular oriented graph on n ≥ n0 vertices with r ≥ 3n/8 + εn has a decomposition into edge-disjoint Hamilton cycles. Regular tournaments on n ≥ n0 vertices are the special case. The residual question (p.2) is whether this lower bound on r is best possible. Success on it means one of two results. Either prove, for some constant c < 3/8, that every r-regular oriented graph on sufficiently many n vertices with r ≥ cn has a Hamilton decomposition. Or exhibit, for every ε > 0 and arbitrarily large n, an r-regular oriented graph on n vertices with r ≥ (3/8 − ε)n and no Hamilton decomposition. The paper adds that for r < (3n − 4)/8 it is not even known whether an r-regular oriented graph contains a single Hamilton cycle.

Regularity matters. The paper notes oriented graphs whose in- and outdegrees are all very close to 3n/8 but which contain no Hamilton cycle. These are not regular, so they do not show that 3/8 is optimal for regular oriented graphs, and any improvement below 3n/8 must use regularity rather than degree conditions alone. Also, n0 depends on ε and is only shown to exist. The theorem therefore does not settle Kelly's conjecture for regular tournaments of small order, and a submission claiming the conjecture for all n from this paper is rejected.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1202.6219'
PDF_SHA256 = '81239bb2033382930ca13c2564d7c63825d6747f019223194f25e1b99ecbbe1e'
EVIDENCE = [(2, 'It is not clear whether the lower bound on r'), (2, 'do not contain even a single Hamilton cycle')]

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
