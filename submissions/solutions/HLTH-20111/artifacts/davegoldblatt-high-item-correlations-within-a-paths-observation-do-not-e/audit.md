# High item correlations within a PATHS observation do not establish which monitoring items can be dropped

Suppose one rater scores all items in a session. In model A, each item measures the same teacher quality, of variance 4, with independent measurement noise of variance 1. In model B, each item measures a different, independent teacher attribute of variance 1, and every item receives the same session-specific rater impression of variance 4. All components designated as noise or impressions are independent of the teacher attributes. In either model, two different items scored by the same rater have covariance 4, variance 5 each, and correlation 4/5.

Now omit one item. In A the retained items still measure the omitted item’s underlying quality, although precision may decline. In B the retained items contain no information about the omitted item’s independent teacher attribute. If a second rater independently scores the same session, the predicted correlation between different items across raters is 4/5 in A and 0 in B, assuming independent rater impressions and errors. That comparison distinguishes these constructed models. A separate check of the shortened form determines whether the loss matters for its intended use. The abstract reports no numerical item correlation.

## Proposed acceptance rule

Name the proposed item to omit and the quantity the shortened form must preserve. For independently scored sessions, compare correlations between different items within and across raters. Then test the actual shortened form against a prespecified tolerance for its intended use, such as agreement on implementation quality or preservation of its association with student competence growth. Report completed monitoring counts and the teacher population represented in that comparison.

## Exact checks

- `8*170 = 1360`
- `4/(4+1) = 4/5`
- `0/(4+1) = 0`

[Publication](https://doi.org/10.1086/699153)
