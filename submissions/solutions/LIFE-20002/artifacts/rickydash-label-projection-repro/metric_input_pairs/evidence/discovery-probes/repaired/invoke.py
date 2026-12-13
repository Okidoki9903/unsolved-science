import json,sys
from pathlib import Path
source=Path(sys.argv[1]).read_text()
before,rest=source.split('## VIASH START',1)
_,after=rest.split('## VIASH END',1)
exec(compile(before+after,sys.argv[1],'exec'),{'par':json.loads(sys.argv[2]),'meta':{'name':sys.argv[3]}})
