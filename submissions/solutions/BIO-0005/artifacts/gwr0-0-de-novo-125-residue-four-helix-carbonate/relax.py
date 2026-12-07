"""Add hydrogens, minimise and briefly equilibrate the designed bundle with OpenMM
(Amber14 + GBn2 implicit solvent). Backbone heavy atoms are restrained during
minimisation; side chains and loops relax."""
import sys, numpy as np
from pdbfixer import PDBFixer
from openmm.app import PDBFile, ForceField, Simulation, CutoffNonPeriodic, HBonds
from openmm import LangevinMiddleIntegrator, Platform, Vec3, CustomExternalForce
from openmm.unit import nanometer, kilojoule_per_mole, nanometer as nm_unit, picosecond, kelvin, femtosecond

src=sys.argv[1] if len(sys.argv)>1 else 'design_heavy.pdb'
out=sys.argv[2] if len(sys.argv)>2 else 'design_relaxed.pdb'

f=PDBFixer(src)
f.findMissingResidues(); f.findNonstandardResidues(); f.findMissingAtoms()
print('missing residues', len(f.missingResidues), 'nonstandard', len(f.nonstandardResidues),
      'missing atoms', sum(len(v) for v in f.missingAtoms.values()), flush=True)
f.addMissingAtoms(); f.addMissingHydrogens(7.0)
PDBFile.writeFile(f.topology, f.positions, open('design_full.pdb','w'))
print('wrote design_full.pdb', flush=True)

pdb=PDBFile('design_full.pdb')
ff=ForceField('amber14-all.xml','implicit/gbn2.xml')
system=ff.createSystem(pdb.topology, nonbondedMethod=CutoffNonPeriodic,
                       nonbondedCutoff=1.6*nanometer, constraints=HBonds)
# backbone position restraints
rest=CustomExternalForce('0.5*k*((x-x0)^2+(y-y0)^2+(z-z0)^2)')
rest.addGlobalParameter('k', 5000.0)
rest.addPerParticleParameter('x0'); rest.addPerParticleParameter('y0'); rest.addPerParticleParameter('z0')
pos=pdb.positions.value_in_unit(nanometer) if hasattr(pdb.positions,'value_in_unit') else np.array(pdb.positions._value)
nrest=0
active={48,51,74,78,81}
for atom in pdb.topology.atoms():
    keep = atom.name in ('N','CA','C','O') or (atom.residue.index in active and atom.element.symbol!='H')
    if keep:
        x,y,z=pdb.positions[atom.index].value_in_unit(nanometer)
        kk = 5000.0 if atom.name in ('N','CA','C','O') else 2000.0
        rest.addParticle(atom.index,[x,y,z]); nrest+=1
system.addForce(rest)
# catalytic triad H-bond restraints (Ser OG - His NE2, His ND1 - Asp OD1/OD2)
from openmm import CustomBondForce
triad=CustomBondForce('0.5*kt*(r-r0)^2')
triad.addGlobalParameter('kt', 200000.0); triad.addPerBondParameter('r0')
idx={}
for atom in pdb.topology.atoms():
    idx[(atom.residue.index,atom.name)]=atom.index
pairs=[(48,'OG',74,'NE2',0.28),(74,'ND1',78,'OD1',0.27),(74,'ND1',78,'OD2',0.27)]
for ri,ai,rj,aj,r0 in pairs:
    triad.addBond(idx[(ri,ai)],idx[(rj,aj)],[r0])
system.addForce(triad)
print('restrained atoms',nrest,'triad restraints',len(pairs), flush=True)
sim=Simulation(pdb.topology, system, LangevinMiddleIntegrator(300*kelvin,1/picosecond,0.002*picosecond))
sim.context.setPositions(pdb.positions)
sim.minimizeEnergy(maxIterations=8000)
state=sim.context.getState(getPositions=True, getEnergy=True)
print('min energy', state.getPotentialEnergy(), flush=True)
PDBFile.writeFile(pdb.topology, state.getPositions(), open(out,'w'))
print('wrote',out, flush=True)
