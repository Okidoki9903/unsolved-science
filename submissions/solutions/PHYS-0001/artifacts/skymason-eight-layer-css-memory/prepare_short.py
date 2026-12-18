import json
from pathlib import Path
p=Path('source/parallel_circuit.py').read_text()
p=p.replace('CALENDAR=json.loads(Path(__file__).with_name("calendar.json").read_text())','CALENDAR=json.loads(Path(__file__).with_name("short_calendar.json").read_text())')
p=p.replace('width=n+(3 if scheme=="serial" else 6)*c','width=n+(2 if scheme=="serial" else 4)*c')
for a,b in [
('range(10)','range(8)'),('[None]*10','[None]*8'),('c*(3 if schedule=="serial" else 6)','c*(2 if schedule=="serial" else 4)'),
('3*geo.c if s=="Z"','2*geo.c if s=="Z"'),('range(3)]','range(2)]'),
('regs[side][1]+regs[side][2]','regs[side][1]'),('(3*rounds+1)*c','(2*rounds+1)*c'),
('detector_count!=6*rounds*c','detector_count!=4*rounds*c')]:
 assert a in p,a
 p=p.replace(a,b)
Path('source/eight.py').write_text(p)
cal={
 'X0':{'V':[1,6],'Q00':[5,3],'Q10':[4,7],'F1':[2,8]},
 'X1':{'V':[3,7],'Q01':[6,1],'Q11':[4,5],'F1':[2,8]},
 'Z0':{'V':[2,8],'Q00':[6,4],'Q01':[3,5],'F1':[1,7]},
 'Z1':{'V':[4,5],'Q10':[8,1],'Q11':[6,3],'F1':[2,7]}}
Path('source/short_calendar.json').write_text(json.dumps(cal))
s=Path('source/decoder.py').read_text()
start=s.index('def local_modes(') if 'def local_modes(' in s else -1
assert start>=0
a,b=s.index('class Terminal:'),s.index('\ndef digest(')
modes=s[start:s.index('\n\n@dataclass',start)]
modes=modes.replace('len(slots)!=10','len(slots)!=8').replace('[0,1,2,3,4,5,6,6,7,7]','[0,1,2,3,4,5,6,6]').replace('for f in (1,2,3)','for f in (1,)').replace('for f in (6,7):','for f in (6,):')
term=s[a:b].replace('class Terminal:', 'class ShortTerminal:').replace('ticks=12 if scheme=="parallel" else 24','ticks=10 if scheme=="parallel" else 20').replace('reshape(self.rounds,2,self.c)','reshape(self.rounds,1,self.c)').replace('patterns=flags[:,0]+2*flags[:,1]','patterns=flags[:,0]')
imports='from collections import Counter\nimport ldpc\nimport numpy as np\nfrom decoder import positions,to_csr\n'
Path('source/short_decoder.py').write_text(imports+modes+'\n\n'+term+'\n')
