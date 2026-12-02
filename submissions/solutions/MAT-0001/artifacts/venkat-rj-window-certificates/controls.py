"""Analytic checks for potentials in volts and energies in eV per atom."""
import numpy as np
from screen import ceilings, interval

# For LiX with per-atom formation energy E < 0 and elemental competitors,
# the direct reaction LiX -> X + Li gives V_oxidation = -2E.
q=np.array([.5,.5])
elements=np.eye(2)
eref=np.zeros(2)
cap,v,*_=ceilings(q,elements,eref)
assert np.isclose(cap,-2) and np.isclose(v,0)
assert np.allclose(interval(q,-3,elements,eref),[0,6])
# For Li2X the reference energy per formula is 3E and two Li are removed.
q=np.array([2/3,1/3])
assert np.isclose(ceilings(q,elements,eref)[0],-8/3)
assert np.allclose(interval(q,-2,elements,eref),[0,3])
# A metastable entry cannot beat a competing phase of the same stoichiometry.
f=np.vstack((elements,q))
assert interval(q,-1.9,f,np.array([0,0,-2])) is None
print('Binary and same-composition competitor controls passed.')
