import json
from residual import train
from bootstrap import trial

if __name__=='__main__':
    control=train()
    for j,(name,p) in enumerate([('complete',1),('75pct',.75),('50pct',.5),('unequal',None)]):
        for group in (-1,1):
            print(json.dumps(trial(name,p,917201+j,control,group,128,999)),flush=True)
