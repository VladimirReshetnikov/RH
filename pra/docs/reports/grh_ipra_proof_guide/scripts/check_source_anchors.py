#!/usr/bin/env python3
"""Verify all report source references and preserve cited text hashes.

This verifies paths/ranges and records source excerpts, not whether the prose
correctly interprets the source. Interpretation is a separate review task.
"""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo',required=True,type=Path)
parser.add_argument('--report',type=Path,default=Path(__file__).resolve().parents[1])
args=parser.parse_args()
root=args.report.resolve();repo=args.repo.resolve()
pin=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
expected_pin='271d0b9af80783ab251706afd6f1cf5042346819'
if pin != expected_pin:
    raise SystemExit(f'Expected source revision {expected_pin}; observed {pin}. No citation artifacts regenerated.')
rows=[];errors=[]
for path in sorted((root/'sections').glob('*.tex')):
    text=path.read_text()
    for m in re.finditer(r'\\src\{([^}]+)\}\{(\d+)\}\{(\d+)\}',text):
        source,a,b=m.group(1),int(m.group(2)),int(m.group(3))
        p=repo/source
        report_line=text.count('\n',0,m.start())+1
        if not p.is_file():
            errors.append(f'{path.name}:{report_line}: missing {source}')
            continue
        lines=p.read_text().splitlines()
        if not 1<=a<=b<=len(lines):
            errors.append(f'{path.name}:{report_line}: invalid {source}:{a}-{b} (length {len(lines)})')
            continue
        excerpt='\n'.join(lines[a-1:b])+'\n'
        rows.append(dict(report_file=path.relative_to(root).as_posix(),report_line=report_line,
                         source=source,start=a,end=b,excerpt_sha256=hashlib.sha256(excerpt.encode()).hexdigest(),
                         source_url=f'https://github.com/VladimirReshetnikov/RH/blob/{pin}/{source}#L{a}-L{b}'))
    controls=[c for c in text if ord(c)<32 and c not in '\n\t']
    if controls: errors.append(f'{path.name}: nonprinting control characters {set(map(ord,controls))}')
(root/'artifacts').mkdir(exist_ok=True)
with (root/'artifacts/source_citations.csv').open('w',newline='') as f:
    writer=csv.DictWriter(f,fieldnames=['report_file','report_line','source','start','end','excerpt_sha256','source_url'])
    writer.writeheader();writer.writerows(rows)
summary={'pin':pin,'citations':len(rows),'distinct_source_files':len({r['source'] for r in rows}),
         'errors':errors,'scope':'All explicit source citations in sections/*.tex; path/range/hash validation only.'}
(root/'artifacts/source_anchor_check.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
raise SystemExit(bool(errors))
