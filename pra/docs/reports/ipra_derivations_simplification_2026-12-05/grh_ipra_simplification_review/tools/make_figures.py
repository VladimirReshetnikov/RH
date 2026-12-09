#!/usr/bin/env python3
"""Recreate the paper's plots and tables from its static audit data."""
from pathlib import Path
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
data = json.loads((ROOT / 'data/audit_summary.json').read_text())
out = ROOT / 'figures'
out.mkdir(exist_ok=True)
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,
    'axes.spines.top':False,'axes.spines.right':False,
    'axes.spines.left':False,'axes.edgecolor':'#d5dbe2',
    'axes.labelcolor':'#263547','text.color':'#263547',
    'xtick.color':'#506175','ytick.color':'#263547',
    'pdf.fonttype':42})
families = sorted(data['families'], key=lambda f:f['raw_lines'])
fig, ax = plt.subplots(figsize=(8.7,5.2))
labels = [f['family'] for f in families]
values = [f['raw_lines']/1000 for f in families]
colors = ['#0c857d' if f['family']=='Completion' else '#40658b' for f in families]
ax.barh(labels,values,color=colors,height=.68)
for i,f in enumerate(families):
    ax.text(values[i]+.8,i,f"{f['raw_lines']:,}  |  {f['files']} files",va='center',fontsize=9)
ax.set_xlim(0,119)
ax.set_xlabel('Physical source lines (thousands; comments and blanks included)')
ax.xaxis.grid(True,color='#e5e9ee',linewidth=.7)
ax.set_axisbelow(True)
ax.tick_params(axis='both',length=0)
fig.suptitle(f"The current GRH subtree: {data['totals']['files']:,} modules, {data['totals']['raw_lines']:,} lines",x=.02,ha='left',fontsize=14,fontweight='bold')
fig.text(.02,.015,f"Pinned commit {data['commit'][:12]}. Static source inventory; this is not a build-cost profile.",fontsize=8.5,color='#506175')
fig.tight_layout(rect=(0,.04,1,.95))
fig.savefig(out/'family_size.pdf',bbox_inches='tight')
fig.savefig(out/'family_size.png',dpi=160,bbox_inches='tight')
plt.close(fig)

rows = []
for f in data['families']:
    rows.append(f"{f['family']} & {f['files']:,} & {f['raw_lines']:,} & {f['nonblank_code_lines']:,} \\")
body = '\n'.join(rows).replace(' \\', ' \\\\')+'\n'
(ROOT/'data/family_rows.tex').write_text(body)
table = (r'\begin{tabular}{@{}lrrr@{}}'+'\n'+r'\toprule'+'\n'+
    r'Family & Lean files & Physical lines & Nonblank code lines \\'+'\n'+
    r'\midrule'+'\n'+body+r'\midrule'+'\n'+
    f"Total & {data['totals']['files']:,} & {data['totals']['raw_lines']:,} & {data['totals']['nonblank_code_lines']:,} "+r'\\'+'\n'+
    r'\bottomrule'+'\n'+r'\end{tabular}'+'\n')
(ROOT/'data/family_table.tex').write_text(table)
print('Created family figure and family table')
