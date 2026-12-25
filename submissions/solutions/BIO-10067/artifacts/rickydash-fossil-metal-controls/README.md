# Can eye-metal chemistry identify the Tully monster?

A copper-to-zinc comparison assigned all four held-out living genera to their known groups. On fossils of known affinity, it correctly assigned one of three controls. Both bony fish were assigned to the cephalopod group. Across 156 predefined combinations of tissue, chemical representation and classifier, none recovered all three fossil controls. The proxy changed its assignment for both Tully specimens across model choices. These tests leave the Tully monster’s affinity unresolved. [Rogers et al., original study](https://doi.org/10.1098/rspb.2019.1649) · [Dryad measurements](https://doi.org/10.5061/dryad.c5c7601)

![Eye-metal comparisons in modern genera and fossil specimens](metal_proxy_benchmark.png)

## Reference groups and transfer test

The original workbook contains 48 X-ray fluorescence summaries, with three regions for each of 16 taxon and tissue groups. Region replicates are averaged before fitting the main models. The modern reference has two vertebrate and two cephalopod genera, and the workbook does not identify individual modern animals. Each test excludes a complete genus. The primary comparison uses retinal tissues, log(Cu/Zn) and nearest class centroids. Its 4/4 modern result has limited precision. There are only six balanced class allocations across four genera, and reversing every class label preserves performance.

The three core fossils are the bony fish *Knightia* and an indeterminate tetraodontiform, and the cephalopod *Keuppia*. The primary model gave the same cephalopod-like assignment to all three (balanced accuracy 0.5). Adding *Mayomyzon* and *Gilpichthys* as source-assigned controls gave one of five correct, with the same balanced accuracy. Adding or removing a soft-tissue reference changed some other predictions. All 39 settings that used the copper/zinc ratio reproduced the 4/4 modern and 1/3 core fossil counts. The best of all 156 settings recovered two of the three core fossils. The original authors discussed chemical changes during fossilization. This benchmark quantifies how that problem affects concrete known-control predictions.

The workbook also contains 656 paired melanosome axes. Only one modern vertebrate genus supplies paired geometry, and individual animal labels are absent. Those axes cannot furnish a separate leave-one-vertebrate-genus-out validation with both classes in training. The additional fossil *Pohlsepia* was treated as a preservation comparison. Its classification does not determine the identities of the core controls. [Source workbook and metadata](https://doi.org/10.5061/dryad.c5c7601)

## Reproduction

With Python 3.13 and the pinned requirements, run the two commands below. The entry point downloads the 54,858-byte CC0 source workbook from Dryad’s Zenodo mirror, checks its original MD5 and SHA-256, runs the entire settings grid, and regenerates the figure. All specimens and model settings, including incorrect predictions, appear in the rerun directory. The independent implementation reads the worksheet XML and uses scalar arithmetic to verify 384 chemical source values, 656 geometry pairs, 624 living-genus predictions, 1,248 fossil specimen predictions and the region and reference-deletion controls.

```sh
python -m pip install -r requirements.txt
python reproduce.py cache rerun
```

The bundle reports the behavior of an explicitly specified proxy. Identification of the fossil would require evidence that can distinguish its candidate affinities after preservation. [Rogers et al.](https://doi.org/10.1098/rspb.2019.1649) · [Archived data](https://zenodo.org/records/5022405)
