"""A Personal List of Unsolved Problems Concerning Lattice Gases and Antiferromagnetic Potts Models

The source reports, with citations, the motivating fact that this value is the critical point of the complete rooted tree with branching factor Δ−1. It states the general bound as Conjecture 2.1 (with ε = 0 only as 'perhaps') and says the non-regular-tree, equal-fugacity case 'seems to be an open problem' as of 2000; the excerpt does not determine later status.

Let Δ ≥ 3 and let T be a countably infinite tree of maximum degree Δ, not necessarily regular, with the same fugacity w at every vertex. Following the remark after Conjecture 2.1 (PDF p.4), prove that the hard-core lattice gas on T has a unique Gibbs measure whenever 0 ≤ w ≤ (1−ε)(Δ−1)^(Δ−1)/(Δ−2)^Δ for some ε > 0. Success is one proof covering every such tree, with the ε = 0 endpoint reported separately because the source only says 'perhaps' there. Check literature after 2000 first, and present the work as a reproduction if the case is already settled.

The source reports that the complete rooted tree with branching factor Δ−1 (maximum degree Δ) has its critical point exactly at w = (Δ−1)^(Δ−1)/(Δ−2)^Δ, so a uniqueness range claimed beyond that value for all trees of maximum degree Δ is rejected. An argument that works only on that complete rooted tree does not address the non-regular case the source singles out.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/cond-mat/0004231'
PDF_SHA256 = '014e3900650eb38d07bbab5a5b60234d645c3825d2ae2722a18aa807d257ec3e'
EVIDENCE = [(4, 'It seems to be an open problem to prove'), (4, 'critical point for the complete rooted tree with branching factor')]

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
