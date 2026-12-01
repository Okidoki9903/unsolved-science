"""An Open Problem in Embedding

The authors establish s=0 when a BIBD(n,3,λ) exists (Observation 1, Corollary 1, Lemma 2) and embeddings with s=1 when a BIBD(n+1,3,λ) exists (Theorem 2, Corollary 2). They state that n≡5 (mod 6) with m≡1,3 (mod 6), m≥3 remains open. The abstract names the open case by n and m only. The restriction to λ≡1,5 (mod 6) is inferred from Lemma 1, under which these are the GDD existence conditions for that residue class, and from the parallel conditions in Corollary 3 (PDF p.4); the excerpt does not state it verbatim. The case λ≡0 (mod 6) is settled by Lemma 2 (PDF p.3).

Residual open question (abstract; problem posed on PDF p.2): for n≡5 (mod 6), m≡1,3 (mod 6), m≥3 and λ≡1,5 (mod 6), determine the smallest non-negative integer s such that a group divisible design GDD(m,n,3;0,λ) (m groups of size n, block size 3, same-group pairs in no block, cross-group pairs in λ blocks) can be embedded into a BIBD(mn+s,3,λ). By Lemma 1 (PDF p.2), for n≡5 (mod 6) and λ≡1,5 (mod 6) the conditions m≡1,3 (mod 6), m≥3 are exactly the existence conditions of the GDD. Success means an explicit BIBD on mn+s points containing all blocks of the GDD, together with a proof that no smaller non-negative s admits such an embedding.

For λ=1, the general theorem quoted on PDF p.2 embeds any partial Steiner triple system on u=mn points into an STS(v) for v≡1,3 (mod 6), v≥2u+1. Citing it is insufficient: it yields only an upper bound with s at least mn+1, with no minimality proof, and the paper says the GDD structure allows a much smaller v.

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://combinatorialpress.com/article/jcmcc/volume%20120/an-open-problem-in-embedding-2.pdf'
PDF_SHA256 = '3c42b4a158eb985ce4175eeac3e76f4bbf084738015702d6e1b65f92b30965c7'
EVIDENCE = [(2, 'the problem to find the smallest nonnegative integer s'), (2, 'we can reduce the bound on v significantly')]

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
