#!/usr/bin/env python3
"""Reproduce selected exact-text screening evidence, not semantic clone detection."""
import argparse,collections,csv,json,re
from pathlib import Path
from source_census import REL
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('repository',type=Path)
p.add_argument('--out',type=Path,default=Path('evidence'))
a=p.parse_args(); root=a.repository.resolve(); scope=root/REL; a.out.mkdir(parents=True,exist_ok=True)
rows=[]; summaries={}
seed=(scope/'Contours/Residues/RetainedPrincipalMarkedResidue.lean').read_text().splitlines()
rectangle=[s.strip() for s in seed[61:68]]
seed2=(scope/'Completion/RetainedVertexCapGoal.lean').read_text().splitlines()
cutoff=[s.strip() for s in seed2[102:104]]
for name,pattern,exclude in [('marked_rectangle',rectangle,'Completion'),('double_cutoff_guard',cutoff,None)]:
 for f in sorted(scope.rglob('*.lean')):
  short=f.relative_to(scope).as_posix()
  if exclude and short.startswith(exclude+'/'): continue
  lines=[s.strip() for s in f.read_text().splitlines()]
  for i in range(len(lines)-len(pattern)+1):
   if lines[i:i+len(pattern)]==pattern:
    rows.append({'pattern':name,'path':f.relative_to(root).as_posix(),'line':i+1,'occurrences':1})
 summaries[name]={'comparison':'exact consecutive physical lines after stripping leading/trailing whitespace','template':pattern}
phrase='horizon (demand (constantCap c) noSlack)'
for f in sorted((scope/'Completion').glob('*.lean')):
 for i,line in enumerate(f.read_text().splitlines(),1):
  n=line.count(phrase)
  if n: rows.append({'pattern':'schedule_horizon','path':f.relative_to(root).as_posix(),'line':i,'occurrences':n})
summaries['schedule_horizon']={'comparison':'literal substring, including any comments','template':phrase}
for token in ['sum_congr_bounded','sum_index_congr']:
 name='completion_'+token
 for f in sorted((scope/'Completion').glob('*.lean')):
  for i,line in enumerate(f.read_text().splitlines(),1):
   n=len(re.findall(r'\b'+token+r'\b',line))
   if n: rows.append({'pattern':name,'path':f.relative_to(root).as_posix(),'line':i,'occurrences':n})
 summaries[name]={'comparison':'literal identifier occurrence, including comments/imports','template':token}
for name,data in summaries.items():
 hits=[r for r in rows if r['pattern']==name]
 data.update(occurrences=sum(r['occurrences'] for r in hits),files=len({r['path'] for r in hits}))
with (a.out/'pattern_occurrences.csv').open('w',newline='') as f:
 w=csv.DictWriter(f,fieldnames=['pattern','path','line','occurrences']);w.writeheader();w.writerows(rows)
(a.out/'pattern_summary.json').write_text(json.dumps(summaries,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:{x:v[x] for x in ['occurrences','files']} for k,v in summaries.items()},indent=2))
