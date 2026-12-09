#!/usr/bin/env python3
"""Lexical GRH inventory and internal import graph; Python 3.10+, standard library.

Not a Lean parser: counts and duplicate windows are triage signals, not proofs
of equality or dead code. Comments are stripped with nesting; quoted strings
are masked. Character literals, quoted identifiers, and unusual multiline
commands can still produce false positives. Import edges only within GRH.
"""
from __future__ import annotations
import argparse, collections, csv, hashlib, json, pathlib, re, subprocess

REL = pathlib.Path('pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH')
PREFIX = 'IPRADerivations.AnalyticNumberTheory.GRH.'
DECL = re.compile(r'^\s*(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|local)\s+)*(theorem|lemma|def|abbrev|structure|inductive|axiom|opaque)\s+([^\s:(\[{]+)', re.M)
TACTIC = re.compile(r'\b(?:ipra_[A-Za-z0-9_]+!?|qfIndUpTo|qfInd|Prf\.hyp[0-9]*|Syn\.shift|Syn\.subst|Fm\.shift)\b')
HB = re.compile(r'\bset_option\s+maxHeartbeats\s+(\d+)')
IMPORT = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+([^\n]+)', re.M)

def mask(text: str) -> str:
    result=[]; i=0; depth=0; quoted=False
    while i<len(text):
        c=text[i]; pair=text[i:i+2]
        if depth:
            if pair=='/-': depth+=1; result.extend('  '); i+=2; continue
            if pair=='-/': depth-=1; result.extend('  '); i+=2; continue
            result.append('\n' if c=='\n' else ' '); i+=1; continue
        if quoted:
            if c=='\\' and i+1<len(text):
                result.extend(' '+ ('\n' if text[i+1]=='\n' else ' ')); i+=2; continue
            if c=='"': quoted=False
            result.append('\n' if c=='\n' else ' '); i+=1; continue
        if pair=='/-': depth=1; result.extend('  '); i+=2; continue
        if pair=='--':
            j=text.find('\n',i); j=len(text) if j==-1 else j
            result.extend(' '*(j-i)); i=j; continue
        if c=='"': quoted=True; result.append(' '); i+=1; continue
        result.append(c); i+=1
    return ''.join(result)

def closure(start,adj):
    seen=set(); todo=list(adj[start])
    while todo:
        x=todo.pop()
        if x in seen: continue
        seen.add(x); todo.extend(adj[x])
    return seen

def git(root,*args):
    try: return subprocess.check_output(['git','-C',str(root),*args],stderr=subprocess.DEVNULL,text=True).strip()
    except (OSError,subprocess.CalledProcessError): return None

def write_csv(path,rows,fields):
    with path.open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=fields);w.writeheader();w.writerows(rows)

def scan(root, out, window=5, top=150):
    scope=root/REL
    if not scope.is_dir(): raise ValueError(f'missing {scope}')
    paths=sorted(scope.rglob('*.lean')); out.mkdir(parents=True,exist_ok=True)
    mods={PREFIX+'.'.join(p.relative_to(scope).with_suffix('').parts):p for p in paths}
    if not paths: raise ValueError('no Lean files')
    graph={m:set() for m in mods}; reverse={m:set() for m in mods}; rows=[]
    families=collections.defaultdict(collections.Counter); global_tactics=collections.Counter()
    occurrences=collections.defaultdict(list)
    edges=[]
    for m,p in mods.items():
        raw=p.read_bytes(); s=raw.decode('utf-8'); clean=mask(s)
        lines=clean.splitlines(); nonblank=[(i+1,' '.join(x.split())) for i,x in enumerate(lines) if x.strip()]
        d=collections.Counter(x[0] for x in DECL.findall(clean)); t=collections.Counter(TACTIC.findall(clean)); global_tactics.update(t)
        hbs=list(map(int,HB.findall(clean))); family=p.relative_to(scope).parts[0]
        for group in IMPORT.findall(clean):
            for dep in group.split():
                if dep in mods: graph[m].add(dep); reverse[dep].add(m)
        for i in range(len(nonblank)-window+1):
            part=nonblank[i:i+window]; norm='\n'.join(x[1] for x in part)
            if len(norm)<100: continue
            key=hashlib.sha256(norm.encode()).hexdigest()
            # Count occurrences but keep representative locations for display.
            occurrences[key].append((m,part[0][0]))
        row=dict(module=m,family=family,bytes=len(raw),physical_lines=len(s.splitlines()),lexical_code_lines=len(nonblank),
                 declarations=sum(d.values()),theorems=d['theorem']+d['lemma'],axiom_tokens=d['axiom'],
                 sorry_tokens=len(re.findall(r'\b(?:sorry|admit)\b',clean)),max_heartbeats=max(hbs,default=-1),
                 heartbeat_unlimited=int(0 in hbs),subst_commands=t['ipra_subst'],shift_mentions=t['Syn.shift'],
                 ipra_tactic_mentions=sum(v for k,v in t.items() if k.startswith('ipra_')))
        rows.append(row); families[family].update({k:row[k] for k in ['bytes','physical_lines','lexical_code_lines','declarations','theorems','sorry_tokens','subst_commands']});families[family]['files']+=1
    for r in rows:
        m=r['module']; dependents=closure(m,reverse);r['internal_imports']=len(graph[m]);r['direct_dependents']=len(reverse[m]);r['transitive_dependents']=len(dependents-{m});r['cycle_reachable_from_self']=int(m in dependents)
        edges.extend(dict(importer=m,imported=x) for x in sorted(graph[m]))
    rows.sort(key=lambda r:r['module']); write_csv(out/'modules.csv',rows,list(rows[0]))
    fr=[dict(family=k,**v) for k,v in sorted(families.items())];write_csv(out/'families.csv',fr,list(fr[0]))
    write_csv(out/'import_edges.csv',edges,['importer','imported'])
    dup=[]
    for key,locs in occurrences.items():
        n=len(set(m for m,_ in locs))
        if n>=2: dup.append(dict(window_hash=key,occurrences=len(locs),distinct_modules=n,examples='; '.join(f'{m}:{i}' for m,i in locs[:6])))
    dup.sort(key=lambda r:(-r['distinct_modules'],-r['occurrences'],r['window_hash']))
    write_csv(out/'duplicate_windows.csv',dup[:top],['window_hash','occurrences','distinct_modules','examples'])
    meta=dict(scope=str(REL),commit=git(root,'rev-parse','HEAD'),git_status=git(root,'status','--porcelain'),files=len(paths),bytes=sum(r['bytes'] for r in rows),internal_edges=len(edges),window=window,duplicate_windows=len(dup),tactics=global_tactics.most_common(),limitations=__doc__)
    (out/'summary.json').write_text(json.dumps(meta,indent=2)+'\n');return meta

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('repo',type=pathlib.Path);p.add_argument('--out',type=pathlib.Path,required=True);p.add_argument('--window',type=int,default=5);p.add_argument('--top',type=int,default=150);a=p.parse_args()
    if a.window<2 or a.top<0: p.error('window >= 2 and top >= 0 required')
    print(json.dumps(scan(a.repo,a.out,a.window,a.top),indent=2))
if __name__=='__main__': main()
