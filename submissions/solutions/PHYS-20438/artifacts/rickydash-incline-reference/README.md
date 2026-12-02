# Predicting knee and ankle motion on an unseen incline

In ten walkers, interpolating between the reference curves for adjacent slopes reduced mean ankle-angle error from **5.437° to 4.262°** and knee-angle error from **8.688° to 6.402°** at ±5°. Each calculation withheld the entire test participant and excluded the target incline from the interpolation training data for every participant. The benefit was less consistent at the steeper grades. For knee motion at ±10°, extrapolation gave **8.126°** error, compared with **6.784°** when reference walks from that grade were available. The data were collected by Reznick and colleagues at the University of Michigan. [Original study](https://doi.org/10.1038/s41597-021-01057-9) · [Original gait archive](https://doi.org/10.6084/m9.figshare.14558184.v1)

![Participant-level ankle and knee reference errors at intermediate and outer slopes](figures/reference_errors.png)

## The prediction task

Take one walker and one nonlevel treadmill grade. Predict the whole sagittal knee or ankle angle curve for that person's walking strides using recordings from nine other people. Every curve has 150 time points from heel strike to heel strike using the study's phase normalization. The incline and nominal speed are given. The test subject supplies no calibration labels. We use the original study's common middle speed label of 1.0. The authors adjusted absolute speed for leg length, so the nominal label need not imply the same belt speed in every person.

We used the first ten eligible left and ten right strides in each person/condition, covering 1,000 distinct leg strides in 50 cells. The four nonzero slopes provide 800 distinct test strides in total. The ±5° and ±10° comparisons each use 400. Both legs remain in the same participant-level test fold. Predictions at ±5° interpolate between 0° and the corresponding 10° grade. Predictions at ±10° linearly extrapolate from 0° and the corresponding 5° grade. A level-walking reference uses only 0°. A same-condition reference uses the target grade from other people. A final control uses only the opposite signed grade.

The original three-speed analysis stopped after a check of stride availability. Several extreme-speed and incline combinations lacked the required number of strides for both legs. The common-speed amendment and the sparse-reference comparison were frozen before calculating prediction errors. The initial and amended protocols and their time-stamped hash receipts are included.

## Errors, data budgets and uncertainty

| Source of reference curve | Ankle at ±5° | Knee at ±5° | Ankle at ±10° | Knee at ±10° |
| --- | ---: | ---: | ---: | ---: |
| Level walking | 5.437° | 8.688° | 8.841° | 16.267° |
| Adjacent grades, linear interpolation or extrapolation | 4.262° | 6.402° | 4.914° | 8.126° |
| Target grade from other participants | 4.228° | 6.343° | 4.700° | 6.784° |

The table averages ten participant-specific root-mean-square errors (RMSE). Each person's error uses all selected leg strides, both inclines in that test and all 150 phase points. The four main reference methods have equal per-prediction budgets of 180 training strides. Across the entire reference library the linear model uses more distinct conditions and strides than the level model. Reducing the linear reference to one stride per leg and adjacent grade per training participant left interpolation errors almost unchanged at **4.267°** and **6.384°**. It used ten distinct strides per training participant across all targets, compared with 20 for the level reference, and required data at five grades.

In ten participants, nine had lower ankle error and eight had lower knee error at ±5°. Mean reductions were 1.174° (participant-bootstrap 95% interval 0.371–1.915) and 2.286° (0.414–3.963). The prespecified engineering threshold was a mean reduction of at least 1° with at least eight people improving. Both outcomes exceeded that threshold. The two-sided sign-flip probabilities were 0.0293 and 0.0469 respectively, and both were **0.0586** after Holm adjustment. These are small-sample, descriptive comparisons. The reference estimates for the participant folds share training subjects.

The source recorded healthy adult treadmill walking. It includes no assisted-device intervention or rehabilitation outcome in this analysis. Reference-curve accuracy depends on the phase alignment available in the archive. Real-time phase estimation, clinical benefit and application to a new patient population remain open. [Catalog contribution on assistance and recovery](https://github.com/Okidoki9903/unsolved-science/pull/3546)

## Reproduction

```sh
python -m pip install -r requirements.txt
python reproduce.py cache/Normalized.mat rerun
```

The entry point fetches the versioned 1.53 GB source HDF5 file or verifies an existing copy against its published MD5 and a pinned SHA-256. It regenerates the stride selection, condition and participant scores, references and figures locally. The independent audit compares 300,000 joint-angle samples with the original file, reconstructs 480 joint reference curves, and checks the participant-level error comparison and exact sign enumeration. The public package contains aggregate benchmark values and the participant-level error figure. [Reznick et al. data release](https://doi.org/10.6084/m9.figshare.14558184.v1)
