import csv
from pathlib import Path
import sys
import matplotlib.pyplot as plt
import numpy as np

p=Path(sys.argv[1])
with (p/'results/conditions.csv').open() as f:rows=list(csv.DictReader(f))
fig,axs=plt.subplots(1,3,figsize=(10.2,4.4),sharex=True,sharey=True)
colors=['#13786d','#824c83','#aab1b7','#e5e7e8']
names=['Head first','Gut first','Order unresolved','Missing a paired time']
for ax,t in zip(axs,[17.5,22.5,27.5],strict=True):
    g=[r for r in rows if float(r['temperature_c'])==t]
    pos=np.arange(len(g));base=np.zeros(len(g))
    for field,color,name in zip(['head_first','gut_first','unresolved','missing'],colors,names,strict=True):
        value=100*np.array([int(r[field])/int(r['roster']) for r in g])
        ax.barh(pos,value,left=base,color=color,label=name,edgecolor='white',lw=.6)
        base+=value
    ax.set(yticks=pos,yticklabels=[r['oxygen_percent']+'%' for r in g],xticks=[0,50,100],xlim=(0,100),title=f'{t:.1f} °C')
    ax.spines[['right','top','left']].set_visible(False)
    ax.tick_params(length=0,pad=4)
axs[0].invert_yaxis()
axs[0].set_ylabel('Oxygen concentration')
fig.supxlabel('Share of all rostered embryos (%)',y=.13,fontsize=10)
fig.legend(*axs[0].get_legend_handles_labels(),ncol=4,loc='lower center',bbox_to_anchor=(.52,.025),frameon=False)
fig.subplots_adjust(left=.095,right=.99,top=.88,bottom=.25,wspace=.16)
fig.savefig(p/'event-order.png',dpi=170,bbox_inches='tight')
