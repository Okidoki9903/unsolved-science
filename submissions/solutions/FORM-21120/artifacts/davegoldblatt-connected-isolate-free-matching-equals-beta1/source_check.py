"""$P$-Matchings in Graphs: A Brief Survey with Some Open Problems

The survey quotes Theorem 3.3 as an established result from [7]. The excerpt shows no open problem, so this is a reproduction target only; the survey's actual open problems lie outside the supplied pages.

Reproduce Theorem 3.3 (page 4): for every connected graph G, prove beta_c(G) = beta_if(G) = beta_1(G). Here beta_1 is the maximum size of a matching, beta_c the maximum size of a matching M whose induced subgraph <M> is connected, and beta_if the maximum size of a matching M with |M| = 1 or <M> having no K2 component (Examples 3.3 and 3.4, page 3). Success is a proof valid for all connected G, presented as a reproduction of a known theorem and not as a new open question.

Take G to be two disjoint edges: beta_1 = 2, but the only matching of size 2 induces two K2 components, so it is neither connected nor isolate free and beta_c = beta_if = 1. Any formulation that drops the connectedness of G is therefore false.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://arxiv.org/pdf/1805.03334'
PDF_SHA256 = '37aa8adaca257f2973d9ef08a5366b7015527bddc41e945e0916401301571e91'
EVIDENCE = [(4, 'This next theorem is found in'), (3, 'A matching M is isolate free if')]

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
