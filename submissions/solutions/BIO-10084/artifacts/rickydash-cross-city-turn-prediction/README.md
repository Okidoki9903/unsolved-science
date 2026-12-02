# Does nearby pigeons’ motion help predict which way a bird will turn?

Yes, in two independent GPS campaigns. Knowing where nearby pigeons were and how the focal bird had been moving gave a baseline prediction. Adding the companions’ previous directions, turns and speeds reduced mean angular error by **2.01° across 15 Oxford flights** and **1.07° across nine Budapest flights**. Each model was trained entirely on the other campaign. Together the datasets contributed 99,784 eligible bird–time windows.

| Held-out city | Flights | Eligible windows | Focal history and flock geometry | Add nearest bird’s motion | Add average companion motion | Time-shifted companion control |
|---|---:|---:|---:|---:|---:|---:|
| Oxford | 15 | 93,153 | 26.92° | 26.03° | **24.92°** | 26.92° |
| Budapest | 9 | 6,631 | 19.86° | 19.12° | **18.79°** | 19.93° |

The table shows the mean absolute error in the direction the bird traveled during a one-second window beginning two seconds after the final predictor timestamp. Each flight receives equal weight. The aligned group-motion model improved 15 of 15 Oxford flights and eight of nine Budapest flights. Its mean gains in the three Oxford flocks were 1.98°, 2.07° and 1.98°. The statistics describe these repeated flights of four nonoverlapping flocks. [Per-flight results](results/per-flight.csv)

![One paired angular-error reduction per held-out flight, with aligned and time-shifted companion motion](results/held-out-flight-gains.png)

At a four-second gap the average gains were 1.11° in Oxford and 0.92° in Budapest. Shifting the social features by at least 20 seconds within each bird and flight erased the average improvement at the primary horizon. Removing the Budapest flight with a duplicated timestamp block gave gains of 1.99° and 1.04° in the two directions of transfer. [Complete results and sensitivity analysis](results/summary.json)

## What the comparison measures

The models use earlier horizontal displacements from a common 5-Hz grid. The focal baseline includes past headings, speeds, two turn extrapolations, relative positions of companions, flock spread, and group size. The companion model additionally uses each nearby bird’s current and previous movement over 0.8-second windows. Companions must be airborne, within 100 m, and include at least three other birds. Target eligibility requires sustained flight and adequate GPS coverage. Repeated windows overlap. The sample sizes in the table count windows, and the paired comparison uses whole held-out flights.

The original researchers showed that fore–aft position and the timing of turns are related. Here the measured quantity is the extra information about a later trajectory window that transfers across cities after including focal history and geometry. Coordinated routes, wind and responses to shared landmarks can also create this information. The archive contains preprocessed trajectories. Budapest coordinates were smoothed by the source team with a two-sided Gaussian filter of 0.4-second standard deviation. The prediction gaps refer to timestamps in those released coordinates. Individual sensory reaction times and the cause of an individual turn remain open. [Earlier kinematic analysis](https://doi.org/10.1371/journal.pone.0140558) · [Protocol and features](protocol.md)

## Source and verification

Nagy, Ákos, Biro and Vicsek (2010) supplied the Budapest data. Nagy, Vásárhelyi, Pettit, Roberts-Mariani, Vicsek and Biro (2013) supplied the Oxford data. Yomosa, Mizuguchi, Vásárhelyi and Nagy (2015) publish both archives together. We screened all 26 archived free flights. Two Budapest flights yielded no focal bird with 40 eligible windows. All 15 Oxford free flights qualified. [Budapest paper](https://doi.org/10.1038/nature08891) · [Oxford paper](https://doi.org/10.1073/pnas.1305552110) · [Authors’ trajectory archive](https://coordinatedflock.elte.hu/)

The source audit restored eight first rows joined to a file header, aligned 83 clock entries by one centisecond, and retained the longer of two overlapping recordings in one bird file. The shorter block repeated 13,877 timestamps. Every source object is checksum-pinned. A separate row-by-row calculation verified headings, geometric features, neighbor selection, and future directions in 288 windows. Reversing all future positions in two actual flights reversed the targets and left their earlier model inputs identical. An independent QR fit and wrapped-angle score reproduced every one of 240 held-out flight/model/horizon errors within 0.00000001°. [Source audit](results/source-audit.csv) · [Verification](results/verification.json)

With Python 3.11 and the pinned dependencies, run the following commands from this directory. The analyses use published data and deterministic holdouts. The two source archives total about 153 MB.

```sh
python -m pip install -r requirements.txt
python tracks.py data
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python analyze.py data replay
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python verify.py data replay
python display.py replay
```
