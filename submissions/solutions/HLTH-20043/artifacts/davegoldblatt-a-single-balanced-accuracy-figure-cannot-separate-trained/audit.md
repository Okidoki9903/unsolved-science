# A single balanced-accuracy figure cannot separate trained-class recall from not-trained-category rejection; the 47.1% malignant-allocation figure lacks a reference rate

Source locator: abstract, Methods (balanced accuracy on test sets that include the not-trained category) and Findings (58.8% on the Barcelona partition, 6% versus 26% on not-trained images, 47.1% malignant allocation). Take the nine-class reading with two constructed models. Model A never abstains (unknown recall 0) and has mean trained-class recall 66.15%: its score is 8*0.6615/9 = 58.8%. Model B rejects every not-trained image correctly (unknown recall 100%) but has mean trained-class recall 53.65%: its score is (8*0.5365+1)/9 = 58.8%. The scalar is identical. Model A sends every out-of-distribution lesion to a trained label, while Model B gives up 12.5 points of recall on the trained diseases. As an illustration that mixes two reported figures from different evaluation subsets, plugging 6% unknown recall into a 58.8% nine-class score implies mean trained-class recall of 65.4%, not 58.8%.

For the 47.1% figure, the abstract does not say how many of the eight trained diseases are counted as malignant. Under a constructed uniform-allocation reference, a classifier forced to choose among eight labels would send k/8 of unknown images to malignant labels: 37.5% if k = 3 and 50% if k = 4. The reported 47.1% is above one reference and below the other, so whether it shows a bias toward malignant labels depends on a definition the summary leaves open.

Scope: the constructed models are arithmetic illustrations, not challenge entries. The argument concerns what the scalar can identify, and does not dispute the reported numbers or the direction of the paper's conclusions.

## Proposed acceptance rule

Accept a benchmark result only if it reports a three-part vector on the same test partition: (a) mean recall over the eight trained classes, (b) recall on the not-trained category, and (c) the fraction of not-trained images allocated to malignant classes, with the stated count k of malignant classes and the k/8 uniform-allocation reference. State explicitly whether the scalar balanced accuracy averages 8 or 9 classes. Do not accept 'beats the baseline' on the scalar alone unless (b) and (c) are no worse than the baseline.

## Exact checks

- `(8*(1323/2000)+0)/9 = 147/250`
- `(8*(1073/2000)+1)/9 = 147/250`
- `(9*(147/250)-3/50)/8 = 327/500`
- `1323/2000-1073/2000 = 1/8`
- `471/1000-3/8 = 12/125`
- `4/8-471/1000 = 29/1000`

[Publication](https://doi.org/10.1016/s2589-7500(22)00021-8) · [Article record](https://pubmed.ncbi.nlm.nih.gov/35461690/)
