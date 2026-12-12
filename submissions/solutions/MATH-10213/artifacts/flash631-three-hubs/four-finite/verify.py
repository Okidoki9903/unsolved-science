"""Replay the finite four-cut proof. Python standard library and a C# compiler."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent/'four-independent'
sys.path.insert(0,str(HERE))


def compressed(name):
    data=(HERE/name).read_bytes()
    expected=json.loads((HERE/'checksums.json').read_bytes())
    if hashlib.sha256(data).hexdigest()!=expected[name]:
        raise ValueError(f'Wrong certificate bytes in {name}')
    return json.loads(gzip.decompress(data))


def run_census(directory):
    source=HERE/'FourRegions.cs'
    exe=directory/'four-regions.exe'
    if os.name=='nt':
        compiler=shutil.which('csc') or Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
        if Path(compiler).is_file():
            subprocess.run([compiler,'/nologo','/optimize+','/out:'+str(exe),source],check=True)
            subprocess.run([exe,directory],check=True)
            return
    if shutil.which('mcs') and shutil.which('mono'):
        subprocess.run(['mcs','-optimize+','-out:'+str(exe),source],check=True)
        subprocess.run(['mono',exe,directory],check=True)
        return
    dotnet=shutil.which('dotnet')
    if dotnet:
        versions=subprocess.check_output([dotnet,'--list-sdks'],text=True)
        installed=[int(line.split('.')[0]) for line in versions.splitlines() if line.split('.')[0].isdigit()]
        if installed and max(installed)>=6:
            project=directory/'replay.csproj'
            project.write_text('<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><OutputType>Exe</OutputType>'
                               f'<TargetFramework>net{max(installed)}.0</TargetFramework>'
                               '</PropertyGroup></Project>',encoding='ascii')
            shutil.copyfile(source,directory/'FourRegions.cs')
            (directory/'NuGet.Config').write_text('<configuration><packageSources><clear /></packageSources></configuration>',encoding='ascii')
            subprocess.run([dotnet,'run','-c','Release','--project',project,'--',directory],check=True,cwd=directory)
            return
    raise RuntimeError('The census needs a .NET SDK (6 or later), Mono mcs, or the Windows .NET Framework compiler.')


def main():
    import literal
    from prepare import prepare
    with TemporaryDirectory(prefix='four-cuts-') as temp:
        workspace=Path(temp)
        # The earlier proof modules use their own directory for the three input tables.
        for name in ['check.py','four_check.py','absorb.py','front-seeds.json','ordered-four.json','small-absorptions.json']:
            shutil.copyfile(PREVIOUS/name,workspace/name)
        sys.path.insert(0,str(workspace))
        from check import skeleton,need
        data=compressed('front-data.json.gz')
        keys={'flex-fixed','irreg-holes','tiny-seeds','prefix-packs','actual-suffixes','optional-holes'}
        need(set(data)==keys,'front tables')
        for name,table in data.items():
            (workspace/(name+'.json')).write_text(json.dumps(table,separators=(',',':')),encoding='ascii')
        prepare(workspace)
        literal.verify(compressed('literal.json.gz'),workspace,skeleton)
        run_census(workspace)


if __name__=='__main__':main()
