"""Five open problems in compressible mathematical fluid dynamics

Established (cited in Section 4): forward-in-time global classical solutions for small density and suitably expanding velocity. Open: existence of any non-trivial solution smooth for all positive and negative times in odd dimension.

Following Problem #4 in Section 4, decide whether the compressible Euler system (isentropic or non-isentropic gas) in odd space dimension d has a non-trivial classical solution defined for every real time t, forward and backward, with finite total mass and energy. Success is either a construction whose smoothness and finite mass and energy are verified on the whole time line, or a non-existence proof in a stated regularity class such as the H^s, s > 1 + d/2, setting used in that section.

The forward-global classical solutions recalled in Section 4 (small initial density, initial entropy close to a constant, initial velocity close to x -> Ax with the spectrum of A disjoint from (-inf, 0]; Grassin's version assumes only that the Jacobian of the initial velocity has no non-positive eigenvalue, uniformly in x) do not answer the question, because the excerpt asserts them only for the forward Cauchy problem, t >= 0, while an entire solution must be smooth for all negative times as well. Solutions in even space dimension, or without finite mass and energy, are outside Problem #4.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.intlpress.com/site/pub/files/_fulltext/journals/maa/2013/0020/0002/MAA-2013-0020-0002-a006.pdf'
PDF_SHA256 = 'a87e71cacf459b822e12eb3fe802a10a1fa39659085b779476e100e25ef6ad35'
EVIDENCE = [(8, 'Does there exist a non-trivial smooth entire (eternal)'), (8, 'the initial velocity is close to a linear field')]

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
