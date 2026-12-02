"""Reconstruct the witnesses from the five cited parents with GCC/libstdc++."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
DIGESTS = {
    'n23_f121':'5e3ca8b2b20a37715cd1c66eac9c49958e6d381142fd3480ae3dc4c010981bd9',
    'n26_f144':'bf04d28374e9301f16ce431de6553b56636361b675ce47ff74b03182e9f9da05',
    'n27_f148':'840dd7a1acbf6bc09c406e5cfcdde10ac3cbec9e871a143934cda592301ed388', 'n31_f184':'a2214350aa6d213b628f2303332906e30c185f183959dc8c0f7b5027eebbf3e5',
    'n34_f208':'fdee09cda436b896190a2fbe4e4d3934ef8ba19703fbb399ea7e770710132e27',
}


def main():
    parents = json.loads((ROOT/'parents.json').read_text())
    witnesses = json.loads((ROOT/'packings.json').read_text())
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        for key,p in parents.items():
            raw = ''.join(f'{x} {y} {z}\n' for x,y,z in p).encode('ascii')
            if sha256(raw).hexdigest()!=DIGESTS[key]:
                raise ValueError(f'parent hash mismatch for {key}')
            (tmp/key).write_bytes(raw)
        for prog in ('search','search_two_layers'):
            subprocess.run(['g++','-std=c++17','-O3',str(ROOT/(prog+'.cpp')),'-o',str(tmp/prog)],check=True)

        def one(parent,old,n,trials,seed,name):
            subprocess.run([tmp/'search',str(old),str(n),tmp/parent,str(trials),str(seed),tmp/name],
                           stdout=subprocess.DEVNULL,check=True)
        def two(parent,n,seed,trials,target,name):
            subprocess.run([tmp/'search_two_layers',tmp/parent,str(n),str(seed),str(trials),tmp/name,str(target)],check=True)

        one('n23_f121',23,24,1143,47611,'24')
        one('n26_f144',26,27,600,21631,'27')
        one('n27_f148',27,28,294,47611,'28a')
        two('28a',28,67,40000,256,'28')
        one('n31_f184',31,30,315,7381,'30')
        one('30',30,29,2601,47611,'29a')
        two('29a',29,1,40000,256,'29')
        one('n31_f184',31,32,341,7381,'32')
        one('n34_f208',34,33,446,7381,'33a')
        two('33a',33,11,40000,256,'33')
        two('n34_f208',34,5,75000,211,'34')
        one('34',34,35,1600,63902,'35')

        for n,expected in witnesses.items():
            result = sorted(list(map(int,row.split())) for row in (tmp/n).read_text().splitlines())
            if result!=expected:
                raise ValueError(f'search replay differs at side {n}')
        print(f'Regenerated all {len(witnesses)} coordinate sets.')


if __name__ == '__main__':
    main()
