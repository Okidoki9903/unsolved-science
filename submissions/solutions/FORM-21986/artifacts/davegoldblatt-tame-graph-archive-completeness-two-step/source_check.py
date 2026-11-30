"""A FORMAL PROOF OF THE KEPLER CONJECTURE

The authors establish archive completeness as a machine-checked theorem. The excerpt poses no open question, so this is reproduction of a proved result, not a new problem.

Reproduce the archive-completeness argument on PDF p. 18. Step (a): prove interactively that every tame plane graph lies in the executable enumeration TameEnum. Step (b): verify by evaluation the closed formula saying the image of TameEnum under fgraph is contained, up to graph isomorphism, in Archive. Success is a machine-checked derivation of both, giving that every tame plane graph is isomorphic to an archive member; the definition of 'tame' must be taken from the paper, as the excerpt does not give it.

Checking only step (b) is insufficient: if TameEnum missed some tame plane graph, the evaluated inclusion would still hold while completeness failed. The statement is a one-way inclusion, so an archive entry isomorphic to no enumerated graph does not violate it.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://www.cambridge.org/core/services/aop-cambridge-core/content/view/78FBD5E1A3D1BCCB8E0D5B0C463C9FBC/S2050508617000014a.pdf/div-class-title-a-formal-proof-of-the-kepler-conjecture-div.pdf'
PDF_SHA256 = '5780632e5f4f981d2eb6dc2d3c1a4fdf73f9e9e28cb9b1104f9ed719d9956541'
EVIDENCE = [(18, 'every tame plane graph is in TameEnum'), (18, 'Isabelle proves automatically by evaluating it')]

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
