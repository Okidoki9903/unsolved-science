#!/bin/sh
# Run from the artifact directory with the pinned Python packages installed.
set -eu
out=${1:-replay}
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1

python finite.py "$out"
python certify.py "$out"
python growing_counts.py "$out/growing-counts.json"
python verify_growing_counts.py "$out/growing-counts.json" > "$out/growing-verification.json"
python size_spectrum.py "$out/size-spectrum.json"
python verify_size_spectrum.py "$out/size-spectrum.json" > "$out/size-spectrum-verification.json"
python first_absent.py > "$out/first-absent.json"
python verify_first_absent.py "$out/first-absent.json" > "$out/first-absent-verification.json"
python diversity_correction.py > "$out/diversity-correction.json"
python verify_diversity_correction.py "$out/diversity-correction.json" > "$out/diversity-correction-verification.json"
python gap_limit.py > "$out/gap-limit.json"
python verify_gap_limit.py "$out/gap-limit.json" > "$out/gap-limit-verification.json"
python diversity_variance.py > "$out/diversity-variance.json"
python verify_diversity_variance.py "$out/diversity-variance.json" > "$out/diversity-variance-verification.json"
python diversity_concentration.py > "$out/diversity-concentration.json"
python verify_diversity_concentration.py "$out/diversity-concentration.json" > "$out/diversity-concentration-verification.json"
python multiplicity_ratios.py > "$out/multiplicity-ratios.json"
python verify_multiplicity_ratios.py "$out/multiplicity-ratios.json" > "$out/multiplicity-ratios-verification.json"
python realized_profile.py > "$out/realized-profile.json"
python verify_realized_profile.py "$out/realized-profile.json" > "$out/realized-profile-verification.json"
python critical_sampling.py > "$out/critical-sampling.json"
python verify_critical_sampling.py "$out/critical-sampling.json" > "$out/critical-sampling-verification.json"
