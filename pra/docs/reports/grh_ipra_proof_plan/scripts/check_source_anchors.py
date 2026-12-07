#!/usr/bin/env python3
"""Validate cited repository paths/ranges and the task DAG; no theorem checking."""
from pathlib import Path
import argparse,csv,hashlib,json,re,subprocess

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repository',type=Path)
    args=ap.parse_args()
    root=Path(__file__).resolve().parents[1]
    repo=args.repository.resolve()
    commit=subprocess.check_output(['git','-C',str(repo),'rev-parse','HEAD'],text=True).strip()
    citations=[]; errors=[]
    pin=re.search(r'\\newcommand\{\\RepoPin\}\{([0-9a-f]{40})\}',(root/'report.tex').read_text()).group(1)
    if commit!=pin: errors.append(f'Repository HEAD {commit} does not match report pin {pin}')
    for tex in sorted((root/'sections').glob('*.tex')):
        source=tex.read_text()
        for m in re.finditer(r'\\src\{([^{}]+)\}\{(\d+)\}\{(\d+)\}',source):
            rel,lo,hi=m.group(1),int(m.group(2)),int(m.group(3))
            path=repo/rel
            if not path.is_file(): errors.append(f'{tex.name}: missing {rel}');continue
            data=path.read_bytes(); length=len(data.decode().splitlines())
            if not 1<=lo<=hi<=length: errors.append(f'{tex.name}: {rel}:{lo}-{hi}, length {length}')
            citations.append({'section':tex.name,'path':rel,'first_line':lo,'last_line':hi,
                              'sha256':hashlib.sha256(data).hexdigest(),
                              'url':f'https://github.com/VladimirReshetnikov/RH/blob/{commit}/{rel}#L{lo}-L{hi}'})
    tasks=json.loads((root/'artifacts/work_packages.json').read_text())
    ids={r['id'] for r in tasks}; deps={r['id']:[x for x in r['depends_on'].split(',') if x] for r in tasks}
    for k,vs in deps.items():
        for v in vs:
            if v not in ids: errors.append(f'Unknown dependency {k}->{v}')
    visiting=set();done=set()
    def visit(k):
        if k in visiting: errors.append(f'Dependency cycle at {k}');return
        if k in done:return
        visiting.add(k)
        for v in deps[k]:
            if v in ids:visit(v)
        visiting.remove(k);done.add(k)
    for k in ids:visit(k)
    with (root/'evidence/source_anchors.tsv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=['section','path','first_line','last_line','sha256','url'],delimiter='\t');w.writeheader();w.writerows(citations)
    summary={'repository_commit':commit,'report_pin':pin,'source_citations':len(citations),'unique_cited_files':len({r['path'] for r in citations}),
             'work_packages':len(tasks),'task_dag_acyclic':not any('cycle' in e for e in errors),'errors':errors,
             'scope':'path/range validation and plan dependency consistency, not verification that a source proves a claim'}
    (root/'evidence/source_anchor_check.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))
    if errors:raise SystemExit(1)

if __name__=='__main__':main()
