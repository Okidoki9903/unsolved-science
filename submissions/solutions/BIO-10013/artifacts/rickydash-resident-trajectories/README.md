# Timing of Golgi resident replacement in living budding yeast

In all eight structures archived for Figure 7A of Krahn et al., the late Golgi resident Sec7 reached its peak after the early resident Vrg4. The median delay was 70 seconds, ranging from 42 to 90 seconds. A stronger criterion requiring a bounded rise and fall for both markers and a sustained switch from early-only to late-only signal was sensitive to processing. At 25% of each marker’s peak scale, three of eight tracks met it with unsmoothed intensities and seven met it after a three-frame median filter. The corresponding counts were two and five at a 15% threshold, and three and six at 35%. The archive contains author-selected structures, with unresolved dependence across cells. These counts describe those tracks. [Original imaging study](https://doi.org/10.1038/s44318-026-00951-5) · [BioImage Archive data](https://doi.org/10.6019/S-BIAD4138)

The workbook contains 601 time points spaced two seconds apart. Each channel was scaled by the mean of its three largest intensities. The full results record each threshold, direction, smoothing choice and censored crossing. For two structures, an audit of the accompanying edited image projections independently summed the three channels on every frame. Correlations with the archived traces exceeded 0.99995. At the time of the later Sec7 peak, the local Vrg4 signal, normalized to its surrounding field, was 0.156 and 0.00105 times its value at the Vrg4 peak. These are processed projections of tracked objects. They constrain resident-marker dynamics while leaving possible changes in three-dimensional compartment identity unresolved. [Source movies and measurements](https://doi.org/10.6019/S-BIAD4138)

Two earlier observations put that result in context. In a separate synchronized cargo assay, the Axl2 fluorescence averaged 1.62 times its reference value (SEM 0.22, six selected cisternae) 22.4 seconds after disappearance of the early marker Mnn9. Fluorescence at that later time includes any newly arriving molecules. In four other cells, Losev et al. reported 80 early-to-late events over four ten-minute recordings, against a model-expected total of 100–152. The expected range supplies no denominator for the proportion of tracked compartments that matured. These samples and markers differ across the three studies. [Kurokawa et al., Figure 4C](https://doi.org/10.1083/jcb.201807194) · [Losev et al., Supplementary Table S2](https://doi.org/10.1038/nature04717)

## Reproduction

Install the pinned versions in requirements.txt using Python 3.13, then run the following command from this directory. The first argument is a local source cache. The second receives aggregate results, trajectories, figures and an independent verification receipt.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

The program checks every source against its archive hash and downloads roughly 227 MB when the cache is empty. It reconstructs the embedded source figure and published table directly from the source PDFs. A second implementation reads the worksheet XML and checks all 601 time points, all 48 transition scores, six pixel-derived intensity traces and the contextual measurements. Source metadata and licenses appear in sources.json. The figures and original PDFs are fetched directly from their archives.
