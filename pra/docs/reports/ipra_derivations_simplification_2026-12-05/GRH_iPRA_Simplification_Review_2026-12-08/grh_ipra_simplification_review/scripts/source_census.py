#!/usr/bin/env python3
"""Reproduce the review's lexical census; no Lean elaboration is performed.

Usage: python3 source_census.py /path/to/RH --out evidence
Nested block comments, line comments and string contents are blanked while
preserving newlines. Counts of declarations and tactics remain lexical counts,
not Lean AST measurements. Imports use ordinary one-line import syntax.
"""
from __future__ import annotations
import argparse
import collections
import csv
import hashlib
import json
import re
import subprocess
from pathlib import Path

REL = Path('pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH')
MOD = 'IPRADerivations.AnalyticNumberTheory.GRH.'
DECL = re.compile(r'^[ \t]*(?:@\[[^\n\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|inductive|axiom)\s+([^\s:(\[{]+)', re.M)

def mask_noncode(s: str) -> str:
    out = list(s)
    i, depth = 0, 0
    while i < len(s):
        if depth:
            if s.startswith('/-', i):
                out[i:i+2] = '  '; depth += 1; i += 2
            elif s.startswith('-/', i):
                out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if s[i] != '\n': out[i] = ' '
                i += 1
        elif s.startswith('/-', i):
            out[i:i+2] = '  '; depth = 1; i += 2
        elif s.startswith('--', i):
            j = s.find('\n', i)
            if j < 0: j = len(s)
            out[i:j] = ' ' * (j-i); i = j
        elif s[i] == '"':
            out[i] = ' '; i += 1
            while i < len(s):
                c = s[i]
                if c != '\n': out[i] = ' '
                i += 1
                if c == '\\' and i < len(s):
                    if s[i] != '\n': out[i] = ' '
                    i += 1
                elif c == '"': break
        else:
            i += 1
    if depth:
        raise ValueError('Unterminated block comment')
    return ''.join(out)

def write_csv(path, rows, fields):
    with path.open('w', newline='', encoding='utf-8') as f:
        w = csv.DictWriter(f, fieldnames=fields); w.writeheader(); w.writerows(rows)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repository', type=Path)
    p.add_argument('--out', type=Path, default=Path('evidence'))
    a = p.parse_args()
    root = a.repository.resolve(); a.out.mkdir(parents=True, exist_ok=True)
    revision = subprocess.check_output(['git', '-C', str(root), 'rev-parse', 'HEAD'], text=True).strip()
    clean = subprocess.run(['git','-C',str(root),'diff','--quiet','HEAD','--',str(REL)]).returncode == 0
    if not clean: raise ValueError('The tracked GRH worktree differs from HEAD; census requires a clean scope.')
    tracked = subprocess.check_output(['git','-C',str(root),'ls-files',str(REL)], text=True).splitlines()
    files = [root / x for x in tracked if x.endswith('.lean')]
    manifest, imports, declarations = [], [], []
    families = collections.defaultdict(collections.Counter)
    tactics, pattern_counts = collections.Counter(), collections.Counter()
    patterns = {
        'simpa': r'\bsimpa\b', 'simp_only': r'\bsimp\s+only\b',
        'Syn_subst': r'\bSyn\.subst\b', 'Syn_shift': r'\bSyn\.shift\b',
        'allE': r'\.allE\b', 'impE': r'\.impE\b',
        'andE1': r'\.andE₁\b', 'andE2': r'\.andE₂\b',
        'andI': r'\.andI\b', 'weaken': r'\.wk\b', 'shift': r'\.shift\b',
        'sum_congr_bounded': r'\bsum_congr_bounded\b', 'sum_index_congr': r'\bsum_index_congr\b',
        'eq_trans': r'\.eqTrans\b', 'set_option_maxHeartbeats': r'\bset_option\s+maxHeartbeats\b',
        'set_option_maxRecDepth': r'\bset_option\s+maxRecDepth\b',
        'sorry': r'\bsorry\b', 'admit': r'\badmit\b',
        'native_decide': r'\bnative_decide\b',
    }
    for f in sorted(files):
        raw = f.read_bytes(); text = raw.decode('utf-8'); code = mask_noncode(text)
        rel = f.relative_to(root).as_posix(); short = f.relative_to(root / REL).as_posix()
        family = short.split('/')[0]
        dec = list(DECL.finditer(code)); kinds = collections.Counter(d.group(1) for d in dec)
        line_count = len(text.splitlines()); code_lines = sum(bool(x.strip()) for x in code.splitlines())
        module = MOD + short[:-5].replace('/', '.')
        row = dict(path=rel,family=family,module=module,bytes=len(raw),lines=line_count,
                   code_lines=code_lines,blank_lines=sum(not x.strip() for x in text.splitlines()),
                   declaration_starts=len(dec),theorems=kinds['theorem']+kinds['lemma'],
                   sha256=hashlib.sha256(raw).hexdigest())
        manifest.append(row)
        families[family].update(files=1,lines=line_count,code_lines=code_lines,bytes=len(raw),
                                declaration_starts=len(dec),theorems=row['theorems'])
        for d in dec:
            declarations.append(dict(path=rel,line=code.count('\n',0,d.start())+1,kind=d.group(1),name=d.group(2)))
        for im in re.finditer(r'^[ \t]*(?:public\s+|meta\s+)*import\s+([^\n]+)',code,re.M):
            for target in im.group(1).split():
                imports.append(dict(source=module,target=target,internal=target.startswith(MOD)))
        for tok in re.findall(r'\bipra_[A-Za-z_0-9]+\b',code): tactics[tok]+=1
        for key,pattern in patterns.items(): pattern_counts[key]+=len(re.findall(pattern,code))
    mods = {x['module'] for x in manifest}
    adjacency = {m:set() for m in mods}
    reverse = {m:set() for m in mods}
    family_edges=collections.Counter()
    for edge in imports:
        if edge['target'] in mods:
            adjacency[edge['source']].add(edge['target'])
            reverse[edge['target']].add(edge['source'])
            sf=edge['source'][len(MOD):].split('.')[0]; tf=edge['target'][len(MOD):].split('.')[0]
            family_edges[(sf,tf)]+=1
    memo={}; visiting=set()
    def ancestors(m):
        if m in memo: return memo[m]
        if m in visiting: raise ValueError('Internal import cycle detected')
        visiting.add(m); s=set(adjacency[m])
        for t in adjacency[m]: s.update(ancestors(t))
        visiting.remove(m); memo[m]=s; return s
    graph_rows=[]
    for m in sorted(mods):
        graph_rows.append(dict(module=m,direct_dependencies=len(adjacency[m]),
                               direct_importers=len(reverse[m]),transitive_grh_dependencies=len(ancestors(m))))
    write_csv(a.out/'source_manifest.csv',manifest,list(manifest[0]))
    write_csv(a.out/'families.csv',[dict(family=f,**dict(v)) for f,v in sorted(families.items())],
              ['family','files','lines','code_lines','bytes','declaration_starts','theorems'])
    write_csv(a.out/'imports.csv',imports,['source','target','internal'])
    write_csv(a.out/'import_metrics.csv',graph_rows,list(graph_rows[0]))
    write_csv(a.out/'declarations.csv',declarations,['path','line','kind','name'])
    write_csv(a.out/'family_imports.csv',[dict(source=s,target=t,count=c) for (s,t),c in sorted(family_edges.items())],['source','target','count'])
    totals={k:sum(row[k] for row in manifest) for k in ['bytes','lines','code_lines','declaration_starts','theorems','blank_lines']}
    summary=dict(revision=revision,scope=REL.as_posix(),tracked_scope_clean=True,files=len(manifest),**totals,
                 import_edges=len(imports),internal_import_edges=sum(x['internal'] for x in imports),
                 max_grh_dependency_closure=max(x['transitive_grh_dependencies'] for x in graph_rows),
                 declaration_kinds=dict(collections.Counter(x['kind'] for x in declarations)),
                 patterns=dict(pattern_counts),ipra_tokens=dict(tactics.most_common()),
                 limitations=['Lexical census, not a Lean parser or elaboration.',
                              'Comment and string masking is adequate for inspected conventional source syntax; not a complete Lean lexer.',
                              'Import graph is restricted to the GRH directory; external dependencies are not expanded.',
                              'ipra_* occurrences are token stems: punctuation suffixes such as ! are not distinguished; counts do not measure removable code or runtime cost.'])
    (a.out/'summary.json').write_text(json.dumps(summary,indent=2,ensure_ascii=False)+'\n')
    print(json.dumps(summary,indent=2,ensure_ascii=False))

if __name__ == '__main__': main()
