from csv import DictReader
from pathlib import Path
from fractions import Fraction as F

with Path(__file__).with_name("factors.csv").open() as f:
    data = [(int(r["effect"]), F(r["confirmatory_BF01"]), F(r["exploratory_BF0r"])) for r in DictReader(f)]
assert [i for i, _, _ in data] == list(range(1,18))
# With prior alternative:null odds t, posterior alternative:null odds equal t/BF.
for t in (F(1,3), F(1), F(3)):
    a = {i for i,b,_ in data if b < t}
    b = {i for i,_,r in data if r < t}
    print(f"Prior alternative:null {t}: confirmatory {len(a)}, exploratory {len(b)}, differ {sorted(a ^ b)}")
flip = [i for i,a,b in data if (a<1) != (b<1)]
assert flip == [12,13,14,15,16]
assert sum(a>=3 for _,a,_ in data)==8 and sum(b>=3 for _,_,b in data)==9
assert sum(a <= F(1,3) for _,a,_ in data)==0 and sum(b <= F(1,3) for _,_,b in data)==1
