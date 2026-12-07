#!/usr/bin/env python3
"""Check that every guide citation resolves to a source file and line.

Usage: python3 scripts/check_references.py /path/to/RH
This validates reference targets, not the truth of the prose supported by them.
"""
from pathlib import Path
import argparse, csv, re, sys

ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('repo',type=Path)
args=ap.parse_args()
root=Path(__file__).resolve().parent.parent
prefix={'isrc':'pra/Derivations/Lean/IPRADerivations/',
        'csrc':'pra/ConciseIPRA/Lean/ConciseIPRA/','rsrc':''}
records=[]; errors=[]
for tex in sorted((root/'chapters').glob('*.tex')):
    source=tex.read_text()
    for m in re.finditer(r'\\(isrc|csrc|rsrc)\{([^{}]+)\}\{(\d+)\}',source):
        macro,path,line=m.groups(); rel=prefix[macro]+path; p=args.repo/rel
        n=int(line)
        if not p.exists():errors.append(f'Missing: {rel}')
        elif not (1<=n<=len(p.read_text().splitlines())):errors.append(f'Line outside file: {rel}:{line}')
        records.append({'guide_file':str(tex.relative_to(root)),
                        'guide_line':source.count('\n',0,m.start())+1,
                        'source_path':rel,'source_line':n})
out=root/'artifacts'/'citation_targets.csv'
with out.open('w',newline='',encoding='utf-8') as f:
    w=csv.DictWriter(f,fieldnames=['guide_file','guide_line','source_path','source_line'])
    w.writeheader();w.writerows(records)
print(f'{len(records)} citations; {len(errors)} invalid targets')
for error in errors:print(error,file=sys.stderr)
if errors:raise SystemExit(1)
