#!/usr/bin/env python3
"""Render the inventory figure from the accompanying CSV; requires matplotlib."""
import csv
from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
base=Path(__file__).resolve().parents[1]
rows=list(csv.DictReader((base/'evidence/families.csv').open()))
rows.sort(key=lambda r:int(r['lines']))
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False,'axes.spines.left':False,'axes.spines.bottom':False,'pdf.fonttype':42})
fig,ax=plt.subplots(figsize=(9.0,5.6))
colors=['#1b7c83' if r['family']=='Completion' else '#243b53' for r in rows]
vals=[int(r['lines'])/1000 for r in rows]
ax.barh([r['family'] for r in rows],vals,color=colors,height=.64)
for i,r in enumerate(rows):
 ax.text(vals[i]+1.0,i,f"{int(r['lines']):,} lines · {int(r['files']):,} files",va='center',fontsize=9,color='#243b53')
ax.set_xlim(0,114)
ax.set_xlabel('Physical source lines (thousands)',labelpad=10)
ax.set_xticks([0,20,40,60,80,100])
ax.xaxis.grid(True,color='#dde5ed',linewidth=.6)
ax.set_axisbelow(True)
ax.tick_params(axis='both',length=0)
fig.tight_layout()
(base/'figures').mkdir(exist_ok=True)
fig.savefig(base/'figures/source_profile.pdf',bbox_inches='tight')
fig.savefig(base/'figures/source_profile.png',dpi=160,bbox_inches='tight')
plt.close(fig)
