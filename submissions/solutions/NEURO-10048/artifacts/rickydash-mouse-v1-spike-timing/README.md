# Spike timing reveals the speed of a moving grating

In 31 mice, a decoder using spike counts from 16 primary visual cortex neurons identified the temporal frequency of a drifting grating with **43.86% balanced accuracy**. Adding the spacing of spikes within the same second raised accuracy to **56.18%** on 6,634 later trials. The paired gain was **12.33 percentage points**, with a 95% mouse-bootstrap interval of **8.85 to 15.81 points**. Timing helped in 28 mice and lowered accuracy in three. Chance accuracy for five frequencies is 20%. [Original Neuropixels study](https://doi.org/10.1038/s41586-020-03171-x) · [Allen stimulus description](https://observatory.brain-map.org/visualcoding/stimulus/drifting_gratings)

![Accuracies by mouse and controls that randomize spike times](spike-timing.png)

| Test on the final stimulus block | Mean balanced accuracy | Interpretation |
|---|---:|---|
| Spike counts | 43.86% | A neuron contributes its total spike count over one second. |
| Counts and recorded spike times | 56.18% | Each neuron also contributes how regularly its spikes recur at each candidate frequency. |
| Times randomized within 20 ms windows | 53.63% | Preserving each 20 ms count retains most of the measured timing benefit. |
| Times randomized within 100 ms windows | 43.91% | Accuracy approaches the counts-only result. |
| Times randomized across the whole second | 37.17% | Uninformative timing features can reduce accuracy on new trials with this estimator. |
| Training labels shuffled within block and orientation | 20.80% | The trained timing decoder scores close to chance. |

Randomizing times within 20 ms windows reduced accuracy by **2.55 points** (paired 95% interval 1.77 to 3.31). The analogous loss at 100 ms was **12.27 points** (9.96 to 14.68). These manipulations preserve the exact spike count of every neuron on every trial. Each control used five independent refits. The 100 ms and 1,000 ms results therefore reflect both information loss and the cost of estimating weights for noisy features.

## What was measured

The [analysis specification](protocol.md) preceded scoring. We audited all 32 distinct mice in the Allen Brain Observatory 1.1 session type and included 31. One had 14 eligible V1 neurons and the design required 16. A deterministic draw selected 16 neurons per qualifying mouse using only unit IDs, session IDs and published quality measures. Stimulus conditions covered eight orientations, five temporal frequencies (1, 2, 4, 8, 15 Hz), and 80% contrast. We used spike times from 0.5 to 1.5 seconds after onset. Excluding 249 presentations overlapping invalid intervals in the included sessions left 11,709 training trials and 6,634 test trials. The analysis includes 1,624,969 spikes.

Models were fit separately for each animal and tested on its final entire grating block. Frequency and orientation labels from the final block were withheld during fitting. The timing features used pairwise phase consistency at **all five** candidate frequencies on every trial. This measures regularity within a single neuron's spike train and is invariant to an arbitrary circular shift in the one-second window. The model never receives the true frequency as an input. Gains were largest at 2 and 4 Hz, where per-class recall rose from 33.9% to 53.7% and from 32.1% to 50.6%, respectively.

The result shows that spike timing carries information a fixed decoder can use about periodic visual stimuli in these recordings. Grating frequency is imposed by the display. Behavioral use, the response of any particular downstream neuron, and a universal timing resolution require different evidence. The interval describes across-mouse variation under the fixed unit draw, cohort and decoder.

## Reproduce the result

Allen Brain Observatory – Visual Coding AWS Public Data Set, accessed December 2, 2026. The source manifest pins the 32 original NWB objects by URL, object size and storage-provider ETag. The ETags are version checks. Independent SHA-256 hashes cover the extracted trial-level arrays. The extractor reads only required NWB byte ranges from the public server. The results archive includes held-out predictions for every model and metadata for every screened mouse. [Data registry and terms](https://registry.opendata.aws/allen-brain-observatory/) · [Allen recording documentation](https://allensdk.readthedocs.io/en/stable/visual_coding_neuropixels.html)

Use Python 3.11 and run from this directory.

```sh
python -m pip install -r requirements.txt
python extract.py extracted
python analyze.py extracted replay
python verify.py extracted replay
```

Two local analysis runs reproduced the result files byte-for-byte under the pinned environment. An independent download reproduced the first mouse's extracted spike archive. The verification script rescores all 682 fitted decoders and evaluates 800 timing features directly from spike pairs. The intended contribution is a measured constraint on catalog question NEURO-10048.
