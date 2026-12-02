from math import log10,sqrt,floor
phi=(1+sqrt(5))/2;target=1.301e19
v={k:phi**k*sqrt(1.5) for k in range(75,105)}
for desc,f in [('factor 10',lambda y:target/10<=y<=target*10),('factor 2',lambda y:target/2<=y<=target*2),('same decimal exponent',lambda y:floor(log10(y))==floor(log10(target)))]:print(desc,[k for k,y in v.items() if f(y)])
print('error at 91',round(100*abs(v[91]/target-1),3),'percent; grid bound',round(sqrt(phi),5))
assert [k for k,y in v.items() if target/10<=y<=target*10]==list(range(87,96))
assert sum(floor(log10(y))==floor(log10(target)) for y in v.values())==5
