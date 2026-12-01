"""Evaluation of current algorithms for segmentation of scar tissue from late Gadolinium enhancement cardiovascular magnetic resonance of the left atrium: an open-access grand challenge

Empirical benchmarking framework. The excerpt establishes how the reference standard and several submitted algorithms were constructed, not a performance ranking, an evaluation metric, or the rule for combining observers.

Per the reference-standard description (PDF p. 8): for pre- and post-ablation late gadolinium enhancement CMR images of the left atrium, output a volumetric scar segmentation. The reference standard derives from the volumetric scar segmentations of three observers from different centres, blinded to scanner manufacturer and to the challenge results, who analysed each axial slice with the LA endocardial segmentation overlaid, labelled pixels enhanced along the endocardial border as scar, and corrected in coronal and sagittal slices where necessary. The excerpt gives neither the rule for combining the three observers nor the evaluation metric; both must be taken from the full paper before a method is scored.

Labelling every bright pixel in the volume by an intensity threshold differs from the reference protocol, in which observers labelled enhanced pixels along the endocardial border with the LA endocardial segmentation overlaid. The submitted methods in the excerpt confine their search near the endocardium: a 6 mm band around the endocardial segmentation surface (PDF pp. 5-6) or a region 3 mm inside and outside the LA endocardium (PDF p. 7). The paper also notes that thresholding considers intensity only, so the pixels it identifies are not guaranteed to be contiguous (PDF p. 7).

The page numbers count PDF pages from 1. The script verifies the edition and the two passages that support this specification.
"""

PDF_URL = 'https://jcmr-online.biomedcentral.com/counter/pdf/10.1186/1532-429X-15-105'
PDF_SHA256 = '8846a970521c1dca5958bc44ed60be37fb61b7ecaf9f9350e8f97c2f565cd4bd'
EVIDENCE = [(8, 'segmentations of scars were obtained from three separate'), (8, 'pixels enhanced along the endocardial border were')]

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
