#!/usr/bin/env python3
"""Build exact source-inventory figures and the explanatory assembly diagram."""
import csv
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT/'artifacts'
FIG = ROOT/'figures'
FIG.mkdir(exist_ok=True)

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LogNorm
import numpy as np

families = [r['family'] for r in csv.DictReader((ART/'grh_families.csv').open())]
matrix = np.zeros((len(families),len(families)), dtype=int)
for row in csv.DictReader((ART/'family_imports.csv').open()):
    matrix[families.index(row['consumer']), families.index(row['dependency'])] = int(row['import_edges'])
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'pdf.fonttype':42,'svg.fonttype':'none'})
fig,ax = plt.subplots(figsize=(9.2,7.4))
values = np.ma.masked_equal(matrix,0)
cmap = plt.get_cmap('YlGnBu').copy();cmap.set_bad('#f3f6f7')
im = ax.imshow(values,norm=LogNorm(vmin=1,vmax=max(2,matrix.max())),cmap=cmap)
ax.set_xticks(range(len(families)),families,rotation=45,ha='right',rotation_mode='anchor')
ax.set_yticks(range(len(families)),families)
ax.set_xlabel('Imported family',labelpad=12)
ax.set_ylabel('Consuming family',labelpad=10)
for y in range(len(families)):
    for x in range(len(families)):
        if matrix[y,x]:
            ax.text(x,y,str(matrix[y,x]),ha='center',va='center',fontsize=8.8,
                    color='white' if matrix[y,x]>180 else '#17364c')
ax.spines[['top','right','bottom','left']].set_visible(False)
ax.tick_params(length=0)
fig.colorbar(im,ax=ax,shrink=.7,pad=.025,label='Direct imports (log scale)')
fig.tight_layout()
for suffix in ['pdf','svg','png']:
    fig.savefig(FIG/('family_imports.'+suffix),dpi=190,bbox_inches='tight')
plt.close(fig)

dot = r'''digraph assemblies {
 graph [rankdir=TB, bgcolor="white", nodesep="0.42", ranksep="0.42", pad="0.2", fontname="DejaVu Sans", fontsize=13];
 node [shape=box, style="rounded,filled", fillcolor="#eef4f5", color="#497685", fontname="DejaVu Sans", fontsize=11, margin="0.16,0.13", penwidth=1.1];
 edge [color="#497685", arrowsize=0.7, fontname="DejaVu Sans", fontsize=9];
 subgraph cluster_reports {
  label="Report-to-GRH assembly";color="#c7d9df";style="rounded";margin=18;
  r0 [label="Supplied uniform residual reports\nprincipal and retained; N and 2N", style="rounded,dashed,filled", fillcolor="#ffffff"];
  r1 [label="Reconstruct original acceptance\nincluding regions already covered"];
  r2 [label="Finite contour / Perron comparisons\nand harmonic error payments"];
  r3 [label="Small-divisor harmonic gaps\nrounding, aggregation, range restoration"];
  r4 [label="Closed arithmetic GRH judgment\nPrf PRAAx [] RiemannIPRA.GRH",fillcolor="#dceef0",penwidth=1.7];
  r0 -> r1 -> r2 -> r3 -> r4;
 }
 subgraph cluster_cofinal {
  label="Paired-window / cofinal assembly";color="#c7d9df";style="rounded";margin=18;
  c0 [label="Supplied terminal comparisons\nrank, same volume, and error reserve",style="rounded,dashed,filled",fillcolor="#ffffff"];
  c1 [label="Canonical scale and explicit cutoff\nfixed source / place guards"];
  c2 [label="One computed far cutoff\nfor both signed sources"];
  c3 [label="Terminal cancellation and\nnear / far remainder transport"];
  c4 [label="Conditional arithmetic power bound\nn^t E^(2t) <= D^(2t) n",fillcolor="#dceef0",penwidth=1.7];
  c0 -> c1 -> c2 -> c3 -> c4;
 }
 {rank=same; r0;c0;} {rank=same;r1;c1;} {rank=same;r2;c2;} {rank=same;r3;c3;} {rank=same;r4;c4;}
}'''
(FIG/'existing_assemblies.dot').write_text(dot)
for suffix in ['pdf','svg','png']:
    subprocess.run(['dot','-T'+suffix,str(FIG/'existing_assemblies.dot'),'-o',str(FIG/('existing_assemblies.'+suffix))],check=True)
print('Built family_imports and existing_assemblies in PDF, SVG, and PNG.')
