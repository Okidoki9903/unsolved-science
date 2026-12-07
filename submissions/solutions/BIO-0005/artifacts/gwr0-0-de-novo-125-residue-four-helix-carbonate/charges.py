import json, numpy as np
from openmm.app import PDBFile, ForceField, CutoffNonPeriodic, HBonds
from openmm.unit import nanometer
pdb=PDBFile('design_final.pdb')
ff=ForceField('amber14-all.xml','implicit/gbn2.xml')
system=ff.createSystem(pdb.topology, nonbondedMethod=CutoffNonPeriodic, nonbondedCutoff=1.6*nanometer, constraints=HBonds)
nb=[f for f in system.getForces() if f.__class__.__name__=='NonbondedForce'][0]
out=[]
for i,atom in enumerate(pdb.topology.atoms()):
    q,sigma,eps=nb.getParticleParameters(i)
    out.append({'i':i,'res':atom.residue.index,'resname':atom.residue.name,'name':atom.name,
                'element':atom.element.symbol,'q':float(q._value)})
json.dump(out,open('protein_charges.json','w'))
print('saved',len(out),'atoms; net charge',sum(x['q'] for x in out))
