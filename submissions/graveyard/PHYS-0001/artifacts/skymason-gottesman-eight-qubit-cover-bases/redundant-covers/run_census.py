"""Replay the binary, three-, five- and seven-sheet censuses in a temporary directory."""
from collections import Counter
import json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
CENSUS_FILES=('presentations.py','doubles.py','physical_odd.py','verify_residual.py','certificate.py','odd_cover.cpp','screen.cpp')


def replay():
    with tempfile.TemporaryDirectory() as directory:
        temp=Path(directory)
        for f in CENSUS_FILES:shutil.copyfile(HERE/f,temp/f)
        def run(*cmd):
            subprocess.run(cmd,cwd=temp,check=True,stdout=sys.stderr,env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1'})
        def load(name):return json.loads((temp/name).read_text())
        run(sys.executable,'presentations.py')
        run(sys.executable,'doubles.py')
        pres=load('presentations.json'); doubles=load('doubles.json')
        output=dict(presentation_count=pres['spanning_count'],local_group_order=pres['group_order'],
                    presentation_orbits=pres['orbit_count'],binary_histogram=doubles['histogram_labelled_presentations_and_voltages'],
                    binary_exceptional_orbits=doubles['exceptional_orbits'])
        (temp/'all.txt').write_text(''.join(str(w)+' '+' '.join(map(str,rep))+'\n' for rep,w in pres['orbits']))
        cxx=os.environ.get('CXX','c++')
        run(cxx,'-std=c++17','-O3','odd_cover.cpp','-o','odd_bin')
        run(cxx,'-std=c++17','-O3','screen.cpp','-o','screen_bin')
        for p in (3,5,7):
            run(str(temp/'odd_bin'),str(p),'12','all.txt','volt.txt')
            raw=(temp/'volt.txt').read_text().splitlines()
            certificates=[list(map(int,line.split())) for line in raw if not line.startswith('v')]
            assert all(c[-2]==0 for c in certificates)
            total=sum(c[-1] for c in certificates); weighted=sum(c[0]*c[-1] for c in certificates)
            if p in (3,5):
                run(sys.executable,'physical_odd.py',str(p),'volt.txt','result.json')
                out=load('result.json')
                details={'projective_voltages_by_k_d':out['representative_projective_voltages'],
                         'weighted_projective_voltages_by_k_d':out['presentation_weighted_projective_voltages']}
            else:
                run(str(temp/'screen_bin'),str(p),'volt.txt','survivors.txt','screen.txt')
                run(sys.executable,'verify_residual.py',str(p),'survivors.txt','result.json')
                out=load('result.json')
                details={'four_site_witnesses':total-out['covered'],'remaining_projective_voltages_by_k_d':out['counts'],
                         'weighted_remaining_projective_voltages_by_k_d':out['weighted']}
            output[str(p)]=dict(presentations_with_surviving_orbits=sum(bool(c[-1]) for c in certificates),
                                projective_voltages_without_triples=total,weighted_projective_voltages_without_triples=weighted,**details)
        return output


if __name__=='__main__':
    result=replay()
    expected=HERE/'census_summary.json'
    if expected.is_file():
        assert result==json.loads(expected.read_text())
    print(json.dumps(result,indent=2))
