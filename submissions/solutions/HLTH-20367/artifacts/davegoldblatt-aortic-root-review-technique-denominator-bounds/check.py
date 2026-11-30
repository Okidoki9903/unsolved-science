import math
from fractions import Fraction
bentall_only_n = [1112, 1045, 986]
valve_sparing_only_n = [177, 1241]
mixed_design_n = [370, 216, 616, 890, 448]
ross_n = [1431, 600, 2444]

from fractions import Fraction
all_n = bentall_only_n + valve_sparing_only_n + mixed_design_n + ross_n
total = sum(all_n)
assert len(all_n) == 13 and total == 11576
sorted_n = sorted(all_n)
median_n = sorted_n[6]
assert median_n == 890 and sorted_n[0] == 177
ross = sum(ross_n)
mixed = sum(mixed_design_n)
assert ross == 4475 and mixed == 2540
bentall_lo = sum(bentall_only_n)
bentall_hi = bentall_lo + mixed
vs_lo = sum(valve_sparing_only_n)
vs_hi = vs_lo + mixed
assert (bentall_lo, bentall_hi) == (3143, 5683)
assert (vs_lo, vs_hi) == (1418, 3958)
assert bentall_lo + vs_lo + mixed + ross == total
assert ross > vs_hi and bentall_lo < ross < bentall_hi
tip = ross - bentall_lo
tip_share_pct = round(float(Fraction(tip, mixed)) * 100, 1)
assert tip == 1332 and tip_share_pct == 52.4
ross_share_pct = round(float(Fraction(ross, total)) * 100, 1)
ross_row_share_pct = round(float(Fraction(len(ross_n), len(all_n))) * 100, 1)
mixed_share_pct = round(float(Fraction(mixed, total)) * 100, 1)
assert (ross_share_pct, ross_row_share_pct, mixed_share_pct) == (38.7, 23.1, 21.9)
ross_unique_min = max(ross_n)
assert ross_unique_min == 2444
assert ross_unique_min < bentall_lo and ross_unique_min < vs_hi
print(total, median_n, ross, (bentall_lo, bentall_hi), (vs_lo, vs_hi), tip, tip_share_pct, ross_share_pct, mixed_share_pct, ross_unique_min)
