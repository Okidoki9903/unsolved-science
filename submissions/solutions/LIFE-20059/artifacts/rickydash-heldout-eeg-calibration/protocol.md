# One minute of EEG calibration for an unfamiliar motor-imagery user

Local analysis specification, fixed on 2026-12-02 before reading any classification scores. This is a retrospective analysis of an existing public dataset. The question is a bounded test under Unsolved Science LIFE-20059.

## Primary question

Does using the first minute of an unfamiliar participant's eyes-open EEG to align their signal increase the mean participant-level balanced accuracy of a left-versus-right fist imagery decoder, relative to the same pipeline without calibration? Compare all eligible held-out participants without tuning. Positive evidence for this dataset requires a paired 95% participant bootstrap interval above zero. Report an inconclusive or negative result as measured.

## Design

- Use PhysioNet EEG Motor Movement/Imagery Database 1.0.0, subject IDs 1–109. IDs divisible by three are held out. All other IDs train the decoder. Fit once per arm with no hyperparameter search.
- Use nine electrodes around the motor strip (FC3, FCz, FC4, C3, Cz, C4, CP3, CPz, CP4) in physical units with their supplied reference. Use a fourth-order Butterworth 8–30 Hz bandpass implemented as a forward-only filter on each uninterrupted run, using the sampling rate in its header.
- Compare four conditions. Use the identity transform for the uncalibrated reference. For calibration, estimate one covariance matrix per person from seconds [2, 60) of the first eyes-open rest (run 1), eyes-closed rest (run 2), or unlabeled imagery run (run 4). The first two seconds allow the filter to settle. The three calibrated arms each use the same 58 seconds within one elapsed minute. No cue labels enter calibration.
- Apply the inverse square root of the covariance after shrinking 1% toward a scaled identity. Train and test on runs 8 and 12 only. Each scored epoch is [0.5, 3.5) seconds after a left/right cue that lasts at least 3.5 seconds. T1 means left, T2 right. No scored run contributes to a calibration transform.
- Compute common spatial patterns (CSP) from the mean trace-normalized trial covariance for each training class, with a 1% scaled-identity ridge per class. Use the two filters at each end of the generalized eigenvalue spectrum. The four features are log relative projected variances, normalized by the sum across the four filters. Fit shrinkage linear discriminant analysis, equal class priors. Apply the identical learning algorithm in all arms.
- Require all five source files with matching public checksums, all nine channels, positive total calibration variance, complete calibration windows, and at least one valid trial of each class per evaluation run. Record exclusions. Source download or integrity failures are retried and identified separately from biological exclusions.
- The primary metric is the unweighted mean of per-participant balanced accuracy (mean left/right recall pooled over the two scored runs). Use a paired percentile bootstrap, 20,000 participant draws, seed 20261202. Report a two-sided paired sign-flip reference test for the primary contrast (100,000 random sign vectors, same seed). The interval describes new participants conditional on the fitted models. Secondary comparisons are descriptive.
- Evaluate a negative control by shuffling training labels within each person and run, refitting the eyes-open pipeline, and evaluating the original held-out labels for 100 shuffles. Summarize that distribution. Keep all held-out scores.
- Interpretation is limited to discrimination of left/right cues in this recording setup. Visual cue position and intended imagery are linked. This comparison cannot isolate a purely motor source or measure real-time assistive-device performance.
