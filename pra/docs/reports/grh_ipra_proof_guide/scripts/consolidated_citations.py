#!/usr/bin/env python3
"""Index final guide citations using inherited inventories and bundled files.

This is an offline provenance/range check, not a fresh repository checkout or
proof audit. For direct source verification, use check_source_anchors.py.
"""
import csv, json, re, hashlib
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parents[1]
a=root/'artifacts'; sup=a/'supplemental'; hist=a/'draft_evidence'
pin='271d0b9af80783ab251706afd6f1cf5042346819'
sha=lambda b:hashlib.sha256(b).hexdigest()
rows=lambda path,delimiter=',':list(csv.DictReader(path.open(newline=''),delimiter=delimiter))
old=rows(hist/'D1_source_citations.csv'); old_index={(r['source'],int(r['start']),int(r['end'])):r['excerpt_sha256'] for r in old}
module_rows=rows(a/'modules.csv'); inventory={r['path']:(int(r['physical_lines']),r['sha256']) for r in module_rows}
for r in rows(sup/'D4_source_files.csv'):
    p=r['path']; val=int(r['lines']),r['sha256']
    if p in inventory and inventory[p]!=val: raise ValueError(f'Inventory disagreement for {p}: {inventory[p]} vs {val}')
    inventory[p]=val
manifest=json.loads((sup/'D2_source_manifest.json').read_text()); assert manifest['commit']==pin
for r in manifest['files']:
    p=r['path']; val=int(r['lines']),r['sha256']
    if p in inventory and inventory[p]!=val: raise ValueError(f'Inventory disagreement for {p}: {inventory[p]} vs {val}')
    inventory[p]=val
# Non-Lean source file checked by connector at the shared source pin; line count,
# not a SHA-256 or local source copy.
actual_ledger_lines=2799
excerpts=json.loads((root/'source_excerpts/provenance.json').read_text()); assert excerpts['commit']==pin
excerpt_files={}
for f in excerpts['files']:
    p=f['path']; data=(root/'source_excerpts'/p).read_bytes(); assert sha(data)==f['sha256']; assert inventory[p][1]==f['sha256']
    excerpt_files[p]=data.decode().splitlines()
d2_refs={(r['source_path'],int(r['first_line']),int(r['last_line'])) for r in rows(sup/'D2_source_citations.tsv','\t')}
d4_refs={(r['path'],int(r['start']),int(r['end'])) for r in rows(sup/'D4_source_references.csv')}
d5_refs={(r['path'],int(r['start_line']),int(r['end_line'])) for r in rows(sup/'D5_source_anchors.tsv','\t')}
result=[];errors=[];counts=Counter(); cites=[]
for file in sorted((root/'sections').glob('*.tex')):
    text=file.read_text()
    for m in re.finditer(r'\\src\{([^}]+)\}\{(\d+)\}\{(\d+)\}',text):
        p,start,end=m[1],int(m[2]),int(m[3]); key=p,start,end
        length=inventory[p][0] if p in inventory else actual_ledger_lines if p=='pra/Derivations/GRH-CLAIMS.md' else None
        ehash=old_index.get(key,''); evidence=[]
        if key in old_index: evidence.append('D1 excerpt hash')
        if key in d2_refs:evidence.append('D2 anchor')
        if key in d4_refs:evidence.append('D4 anchor')
        if key in d5_refs:evidence.append('D5 anchor')
        if length is not None:
            if not 1<=start<=end<=length:errors.append(f'{p}:{start}-{end} not within {length}')
            evidence.append('connector ledger line count' if p=='pra/Derivations/GRH-CLAIMS.md' else 'pinned draft file line count')
        elif key not in old_index:
            errors.append(f'{p}:{start}-{end}: no pinned line count or original exact anchor')
        if p in excerpt_files:
            lines=excerpt_files[p]; assert end<=len(lines)
            computed=sha(('\n'.join(lines[start-1:end])+'\n').encode())
            if ehash and computed!=ehash: errors.append(f'Bundled excerpt hash mismatch {key}')
            ehash=computed; evidence.append('bundled source text')
        counts['with_excerpt_hash' if ehash else 'range_only']+=1
        result.append({'report_file':file.relative_to(root).as_posix(),'report_line':text.count('\n',0,m.start())+1,'source':p,'start':start,'end':end,'excerpt_sha256':ehash,'source_url':f'https://github.com/VladimirReshetnikov/RH/blob/{pin}/{p}#L{start}-L{end}'})
        cites.append({'report_file':result[-1]['report_file'],'report_line':result[-1]['report_line'],'source':p,'start':start,'end':end,'evidence':'; '.join(evidence),'source_file_sha256':inventory[p][1] if p in inventory else '', 'excerpt_sha256':ehash})
for path,records in [(a/'source_citations.csv',result),(a/'citation_evidence.csv',cites)]:
    with path.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(records[0]));writer.writeheader();writer.writerows(records)
summary={'pin':pin,'citations':len(result),'distinct_source_files':len({r['source'] for r in result}),'distinct_source_urls':len({r['source_url'] for r in result}),'bundled_sources_verified':len(excerpt_files),'counts':dict(counts),'errors':errors,'scope':'Final-manuscript anchor list; checked against supplied pinned draft inventories, exact anchor hashes where available, selected bundled source files and live ledger line count. Not a fresh full-source audit.'}
(a/'source_anchor_check.json').write_text(json.dumps(summary,indent=2)+'\n'); print(json.dumps(summary,indent=2));raise SystemExit(bool(errors))
