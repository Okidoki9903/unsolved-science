# Can cartilage MRI predict the stiffness measured in a held-out animal?

Ten ponies contributed 20 paired explants and 80 cartilage regions. Seven animals had repaired defects and three were untreated controls. The tissue measured was native cartilage beside the repairs and the corresponding control sites. When both legs and all regions of a pony were held out together, the equilibrium-modulus prediction error fell from 0.4194 MPa using region and study group to 0.3630 MPa after adding T2. Adding the lowest-amplitude continuous-wave T1ρ measure gave 0.3962 MPa. This experiment addresses measurement of adjacent tissue, one part of the whole-joint assessment raised by the Delphi study. [Delphi questions](https://doi.org/10.3390/surgeries2030029) · [Equine imaging and indentation study](https://pmc.ncbi.nlm.nih.gov/articles/PMC7818146/) · [Original measurements](https://doi.org/10.5281/zenodo.3893218)

## What the comparison establishes

Both MRI models used six coefficients. Inputs are the mean of twenty released depth-profile values per region. The published sequence identifies the first continuous-wave profile as 100 Hz. The independent mechanical reference is the apparent modulus from indentation. The pooled error is the square root of the mean animal-level squared error. The uncertainty intervals resample ten animals and condition on the original folds. The T1ρ advantage over the regional reference ranged from −0.0362 to +0.0636 MPa², and its advantage over T2 ranged from −0.0675 to +0.0118 MPa².

The source used visual alignment between imaging and indentation sites. Among the same forty interior regions, predicting with the next region's T1ρ gave 0.3438 MPa error, compared with 0.3875 MPa at the nominally matched region. Eight T1ρ and nine T2 equilibrium predictions were negative. These results limit confidence in the spatial precision and physical calibration of the linear models. The data cover ten animals in one ex vivo 9.4 T study. Repair quality and patient outcomes remain open.

![Cross-group forecasts and shifted-region control](transfer_and_alignment.png)

## Reproduce

Install the pinned packages and run `python reproduce.py cache rerun`. The first run downloads 276 MB from the authors’ CC BY 4.0 deposit. The script verifies both archive and MAT-file hashes. Extraction, all predictions, interval resampling and 999 within-study-group permutations run locally. A separate binary MAT decoder checks the 3,360 selected source values. A separate scalar solver checks 2,000 predictions across the main and sensitivity analyses. The protocol records the choices frozen after the published associations and measurement labels were known. [Data and attribution](https://doi.org/10.5281/zenodo.3893218)
