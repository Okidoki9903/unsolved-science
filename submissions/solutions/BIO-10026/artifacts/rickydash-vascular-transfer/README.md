# What can be identified as an endothelium-derived hyperpolarizing factor?

Hydrogen peroxide contributed to the response of a downstream human coronary arteriole to fluid collected from another arteriole. Removing peroxide from the fluid reduced mean dilation by **16.3 percentage points**, leaving **48.4%** of the control response. In a different preparation, recordings from intact guinea-pig arterioles showed that the endothelial and smooth-muscle layers can conduct voltage in both directions. These experiments answer different parts of BIO-10026. Identifying a transferable substance in the first preparation does not identify what carries every endothelial signal across an intact vessel wall. [Liu et al., 2011](https://pmc.ncbi.nlm.nih.gov/articles/PMC3108183/) · [Yamamoto et al., 2001](https://pmc.ncbi.nlm.nih.gov/articles/PMC2278769/)

## What peroxide removal changed

Liu and colleagues collected fluid from human coronary arterioles isolated from surgical tissue. The authors compared the dilation of a physically separate detector vessel exposed to fluid from a catalase column with its dilation after a control column. Catalase breaks down hydrogen peroxide. In Figure 8, at the largest reported fluid volume, control-column dilation was 31.6 ± 2.1% of maximal possible dilation and catalase-column dilation was 15.3 ± 2.7% (means ± SEM, reported n = 4). The study also measured peroxide in the fluid and reported a statistically significant difference in dilation. Direct electrical conduction between the physically separated donor and detector cannot account for transmission across that gap. [Liu et al., Figures 7–8 and statistical methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC3108183/)

The decrease was 51.6% of the control **group mean**. The remaining dilation could reflect residual peroxide, other components of the fluid, or both. The nonlinear relation between chemical concentration and vessel diameter also prevents interpreting 51.6% as a molecular share of the underlying pathway.

The paper gives marginal standard errors. It does not give the individual paired observations or the covariance for this contrast. Conditional on four independent matched preparations with approximately normal pair differences, the largest possible paired standard error is the sum of the two marginal errors, 4.8 points. The union of the possible two-sided 95% paired-*t* intervals is 1.02 to 31.58 points. Allowing each displayed mean and SEM to have been rounded to the nearest tenth expands the envelope to 0.61 to 31.99 points. This calculation is a sensitivity analysis. The authors used repeated-measures ANOVA. Their study drew tissue from 24 patients overall, and the patient grouping of these four observations cannot be reconstructed from the summaries. [Liu et al., methods and Figure 8](https://pmc.ncbi.nlm.nih.gov/articles/PMC3108183/)

## What the voltage recordings identify

Yamamoto and colleagues measured the fraction of a voltage change reaching the other cell layer. Localized input produced an endothelial-to-muscle fraction of 0.84 ± 0.01 (n = 6) and a muscle-to-endothelial fraction of 0.07 ± 0.01 (n = 7). Their ratio is 12. With broadly evoked responses, the fractions were 80.1 ± 1.7% and 92.4 ± 2.2% respectively, under two different stimuli. The stimulus, recording geometry and denominator matter when comparing directions. [Yamamoto et al., Figures 6 and 9](https://pmc.ncbi.nlm.nih.gov/articles/PMC2278769/)

For a concrete check, join two passive compartments by one unit of conductance. Assign leak conductances of 93/7 to the endothelial compartment and 4/21 to the muscle compartment. The admittance matrix is symmetric and so is its inverse, the impedance matrix. The cross-impedance has the same value in both directions, 147/2353 in arbitrary units. Dividing by the input impedances of the two compartments, 175/2353 and 2100/2353, gives exactly 0.84 and 0.07. A 12-fold asymmetry in these *normalized voltages* is therefore compatible with a reciprocal junction. The paper's authors independently described the junctions as behaving like resistors and considered the spatial structure of the tissue. [Yamamoto et al., discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC2278769/)

An observation outside those two fitted fractions tests the simplified circuit. Exact reciprocity for a single fixed pair would require a muscle-to-endothelial input-resistance ratio of 12. Table 1 instead reports means of 99.4 MΩ for muscle and 4.6 MΩ for endothelium in intact preparations, a ratio of 21.61. Combining these means with the corresponding voltage fractions yields two estimates of cross-impedance, 3.864 and 6.958 MΩ. Their 1.80-fold discrepancy illustrates the limit of treating these group means as one fixed pair. Input resistances and transfer fractions came from different sets of recordings. The discrepancy cannot establish rectification in an individual junction. [Yamamoto et al., Table 1 and Figure 9](https://pmc.ncbi.nlm.nih.gov/articles/PMC2278769/)

## A testable specification

Name the species, vascular bed, stimulus and endpoint. A claim about a transferable substance should specify what crossed a physical separation, how its removal affected the detector, what the matched control did, and how much response remained. A claim about conducted voltage should report the source and receiving cells, the normalization and their input resistances or equivalent controls. Establishing the relative roles of chemical and electrical signaling within one intact vascular bed requires measurements in that same biological context. The two studies reviewed here do not measure those relative roles.

## Reproduce the analysis

The bundled observation table contains published summary measurements. Python 3.13, NumPy and SciPy reproduce the results locally. The source check downloads the articles' public HTML to a user-selected cache, re-extracts eight means and their SEMs, checks seven sample counts, and verifies how both papers defined their errors.

```sh
python -m pip install -r requirements.txt
python source_check.py article-cache
python analyze.py rerun
diff results.json rerun/results.json
```

The calculation checks the correlation bounds on 2,001 points, all 32 combinations of rounding extremes and correlation endpoints, and the electrical equations using both rational arithmetic and four independently scaled numerical matrix solves. This retrospective reanalysis uses published aggregate observations and supplies no new tissue measurements.
