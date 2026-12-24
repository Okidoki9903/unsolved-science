from fractions import Fraction as F
rows=[(k,int(n),F(r)) for k,n,r in (l.split() for l in '''Weissman1986 15000 3.84
Pollard1987 500 .80
Bland1988 3258 2.90
Faravelli1989 1110 .36
Joyce1989 1498 3.80
Thompson1989 3258 2.90
Eaton1990 18560 8.00
Wittchen1992 483 5.74
Lindal1993 1087 3.80
Degonda1993 591 2.90
Dick1994 3258 2.90
Kessler1994 9804 5.30
Magee1996 8098 6.70
Bijl1998 7076 3.40
Wittchen1998 3021 8.50
Kringlen2001 2066 6.10
Faravelli2004 2500 .40
ESEMeD2004 21425 .90
Lepine2005 2894 1.80
Kessler2005 5692 1.40
Grant2006 43093 .17
Kringlen2006 1080 3.60
Vicente2006 2978 11.10
Kadri2007 800 8.40'''.splitlines())]
def means(rs):return sum(n*v for k,n,v in rs)/sum(n for k,n,v in rs),sum(v for k,n,v in rs)/len(rs)
assert len(rows)==24 and sum(n for k,n,v in rows)==159130 and round(float(means(rows)[0]),2)==3.16
print('All studies: size-weighted / equal-study percent:',*[round(float(z),4) for z in means(rows)])
r=sorted(rows,key=lambda x:-x[2])
print('Removing:',r[0][0],r[1][0],'; weighted / equal percent:',*[round(float(z),4) for z in means(r[2:])])
influence=[(abs(means(rows)[0]-means(rows[:i]+rows[i+1:])[0]),x[0]) for i,x in enumerate(rows)]
print('Largest absolute individual omission change (pp):',max(influence)[1],round(float(max(influence)[0]),4))
