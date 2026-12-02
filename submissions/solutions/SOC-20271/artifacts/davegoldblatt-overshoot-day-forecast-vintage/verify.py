from datetime import date
def day(m,d):return date(1999,m,d).timetuple().tm_yday
j,s,o=day(7,29),day(9,29),day(10,29)
print('Day indices and endpoint distances',j,s,o,s-j,o-j)
for k in [j,s,o]:print(k,round(365/k,3),'Earths under 365/day')
print('Implied increase difference (percentage points)',round(100*(o-s)/j,2))
assert [j,s,o]==[210,272,302] and round(100*(o-s)/j,2)==14.29
