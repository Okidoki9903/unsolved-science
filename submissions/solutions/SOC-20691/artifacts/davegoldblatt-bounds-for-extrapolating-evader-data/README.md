# A bound on the loyalty gap leaves the workforce mean only partially identified

In the enterprise field-study passage, the author calls 'compensation' or 'extrapolation' of missing (evading or sabotaging) employees' data the hardest acceptable option. The inputs are: data from those who answered loyally, the proportion who evaded, and thresholds by which diagnostic data shift toward loyalty.

Suppose the workforce consists of respondents and evaders. Let r be the respondent share, and let m_R and m_N be their respective means on a common [0,1] loyalty indicator. The workforce mean is m = r·m_R + (1−r)·m_N. With only the scale bounds, m lies in [r·m_R, r·m_R + (1−r)].

For this analysis, interpret a shift threshold δ ≥ 0 as the assumption 0 ≤ m_R−m_N ≤ δ. Then m_N lies in [max(0,m_R−δ), m_R], so m lies in [m_R−(1−r)·min(δ,m_R), m_R]. The width is (1−r)·min(δ,m_R).

Consider two constructed workforces. Both have r=3/5, m_R=4/5 and δ=3/10. The bounds are [12/25, 22/25] using only the scale and [17/25, 4/5] under the threshold assumption. In the first workforce, m_N=1/2, so m=17/25. In the second, m_N=3/5, so m=18/25. Both have evader means below the respondent mean and satisfy the same upper bound on the gap. Subtracting the maximum allowed bias from m_R gives 17/25. That correction is exact in the first workforce and fails as an exact correction in the second, even though the analyst has the same inputs in both.

The scale, response share, means and threshold in the example are constructed. The extracts report no empirical values for them and do not specify that the diagnostic shift threshold bounds the difference between group means. The interval depends on that modeling assumption and on the respondent and evader groups covering the workforce.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `(3/5)*(4/5)` | `12/25` | `12/25` |
| `12/25+2/5` | `22/25` | `22/25` |
| `4/5-(2/5)*(3/10)` | `17/25` | `17/25` |
| `12/25+(2/5)*(3/5)` | `18/25` | `18/25` |

### Evidence locations

- Article search phrase “данные тех, кто отвечал лояльно, зная пропорции”.
- Article search phrase “а также пороги смещения данных”.

[Catalog source](https://doi.org/10.20323/1813-145x-2021-3-120-72-86)
