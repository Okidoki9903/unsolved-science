from itertools import product
axes=('object','reason','agent','beneficiary','method')
grid=list(product(axes,('current','ought'),('affirm','negate')))
assert len(set(grid))==20
def classify(whale_oil_lighting,alternative_lighting):
    return int(whale_oil_lighting),int(whale_oil_lighting or alternative_lighting)
for k,inputs in [('replacement',(False,True)),('service loss',(False,False))]:print(k,classify(*inputs))
assert classify(False,True)==(0,1) and classify(False,False)==(0,0)
