import math
from fractions import Fraction
n_total = 44
n_gcs = 26
n_no_gcs = 18
p_sodium = 0.014
p_cortisol = 0.038
p_leukocyte = 0.043
p_neutrophil = 0.045
p_eosinophil_upper = 0.001
p_length_of_stay = 0.039
p_age_cortisol = 0.018
p_allergic_eosinophil = 0.023

from fractions import Fraction
def F(x):
    return Fraction(str(x))
assert n_gcs + n_no_gcs == n_total
alpha = Fraction(1, 20)  # conventional level, not stated in the packet
six = sorted([F(p_eosinophil_upper), F(p_sodium), F(p_cortisol), F(p_length_of_stay), F(p_leukocyte), F(p_neutrophil)])
eight = sorted(six + [F(p_age_cortisol), F(p_allergic_eosinophil)])
def holm(ps, m):
    # ps ascending; any other family members are placed after them
    k = 0
    for i, p in enumerate(ps):
        if p <= alpha / (m - i):
            k += 1
        else:
            break
    return k
def bh(ps, m):
    # ps ascending; other family members are assumed to have p > alpha, so they rank last and are never rejected
    k = 0
    for i, p in enumerate(ps, start=1):
        if p <= alpha * i / m:
            k = i
    return k
holm_counts = {m: holm(six, m) for m in range(6, 51)}
bh_six_only = bh(six, 6)
bh_six_plus_two_unreported = bh(six, 8)
bh_all_reported = bh(eight, 8)
bh_all_reported_plus_two_unreported = bh(eight, 10)
cortisol_bonferroni_8 = min(Fraction(1), F(p_cortisol) * 8)
near_threshold = sum(1 for p in six if Fraction(3, 100) <= p < alpha)
gcs_share = Fraction(n_gcs, n_total)
assert set(holm_counts.values()) == {1}
# assumption-free Holm step: sodium has at least 4 reported p-values ranked after it, so its threshold is at most alpha/5
assert six[1] == F(p_sodium) and six[1] > alpha / 5
assert six[0] == F(p_eosinophil_upper) and six[0] <= alpha / 50
assert holm(eight, 8) == 1 and holm(eight, 10) == 1
assert bh_six_only == 6
assert bh_six_plus_two_unreported == 1
assert bh_all_reported == 8
assert bh_all_reported_plus_two_unreported == 1
assert cortisol_bonferroni_8 == Fraction(38, 125)
assert near_threshold == 4
assert gcs_share == Fraction(13, 22)
print(holm_counts[6], holm_counts[50], bh_six_only, bh_six_plus_two_unreported, bh_all_reported, bh_all_reported_plus_two_unreported, float(cortisol_bonferroni_8), near_threshold, float(gcs_share))
