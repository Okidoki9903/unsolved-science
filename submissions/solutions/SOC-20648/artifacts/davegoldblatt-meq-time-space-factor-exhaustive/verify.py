from itertools import product
profiles=list(product(range(6),repeat=6))
passing=[r for r in profiles if sum(r)>=18]
lo=min(sum(r[:3]) for r in passing)
print('enumerated',len(profiles),'passing',len(passing),'minimum passing time sum',lo)
for r in [(1,1,1,5,5,5),(5,5,5,1,1,1)]:print('time',sum(r[:3]),'space',sum(r[3:]),'factor',sum(r));assert r in passing
assert lo==3 and len(profiles)==46656
