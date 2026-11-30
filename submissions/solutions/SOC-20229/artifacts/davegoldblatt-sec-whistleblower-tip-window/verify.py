series={2012:3001,2013:3238,2018:5282,2019:5212}
def compare(a,b):
    ratio=series[b]/series[a]
    return round(100*(ratio-1),2),round(100*(ratio**(1/(b-a))-1),2)
print([(p,compare(*p)) for p in [(2012,2018),(2013,2018),(2012,2019)]])
assert compare(2012,2018)==(76.01,9.88) and compare(2013,2018)==(63.13,10.28) and compare(2012,2019)==(73.68,8.21)
