"""Some open questions and conjectures about visibility and iteration in bounded convex domains in $$\mathbb {C}^N$$

The authors record (from [10, Lemma 3.1]) that a visible bounded convex domain has G_{z0} uniformly equicontinuous, and in particular all geodesic rays land. Whether the converse holds for bounded convex domains (landing alone implies visibility) is posed as open. The authors say they expect a negative answer to Question 3.10 but know no counterexample.

Following Question 3.10 (PDF p.6), decide whether there is a bounded convex domain Ω in C^N that is not visible (in the paper's sense) and yet every geodesic ray γ: [0,∞) → Ω lands, i.e. lim γ(t) exists as t → ∞. Success is either an explicit convex non-visible domain with a proof that all its geodesic rays land, or a proof that landing of all geodesic rays forces visibility for bounded convex domains.

A bounded simply connected planar domain in which every prime end has singleton principal part but some prime end has non-singleton impression is non-visible with all rays landing. It is excluded because it is not convex, which the paper notes explicitly. Re-deriving the known direction, that visibility of a bounded convex domain gives uniform equicontinuity of G_{z0} and hence landing of all rays ([10, Lemma 3.1]), does not count. Work on Conjecture 3.9 (complex visibility) or Conjecture 3.11 (equicontinuity) answers Question 3.10 only if it explicitly settles whether landing of all geodesic rays alone forces visibility.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/2507.19967'
PDF_SHA256 = '37d3a03df1962f2a6eed2726e3627030f0acaa60f21c037c4893ac27724704b6'
EVIDENCE = [(6, 'not visible and such that all geodesic rays land'), (6, 'the principal part of any prime end is a singleton')]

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
