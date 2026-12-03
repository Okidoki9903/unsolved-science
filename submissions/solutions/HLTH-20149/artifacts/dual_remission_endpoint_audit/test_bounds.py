import itertools, unittest
from bounds import bounds
class BoundsTests(unittest.TestCase):
    def test_reported_cases(self):
        self.assertEqual(bounds(118,41,51,27,34,41),(10,27))
        self.assertEqual(bounds(118,41,51,27,34,20),(0,20))
        self.assertEqual(bounds(59,21,20,2,0,20),(0,0))
    def test_invalid(self):
        self.assertRaises(ValueError,bounds,5,4,4,2,3,1)
    def test_exhaustive_small_populations(self):
        # Per person: ineligible, eligible fail, eligible pass, separately by food.
        observed={}
        for n in range(1,5):
            for pop in itertools.product(range(9),repeat=n):
                pairs=[divmod(v,3) for v in pop]
                m=sum(x>0 for x,y in pairs); e=sum(y>0 for x,y in pairs)
                a=sum(x==2 for x,y in pairs); b=sum(y==2 for x,y in pairs)
                d=sum(x>0 and y>0 for x,y in pairs); j=sum(x==2 and y==2 for x,y in pairs)
                observed.setdefault((n,m,e,a,b,d),set()).add(j)
        for args,js in observed.items():
            lo,hi=bounds(*args); self.assertEqual(js,set(range(lo,hi+1)),args)
        print(f'Exhaustive check: {len(observed)} distinct margin configurations')
if __name__=='__main__': unittest.main()
