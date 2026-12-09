#!/usr/bin/env python3
"""Reproduce the paper's lexical source census. No Lean build is performed.

Usage: python3 audit_sources.py /path/to/RH --out evidence
Counts are lexical, not elaborated declaration or axiom counts. Block comments
are nested; comments and strings are blanked while preserving line boundaries.
Imports are analyzed only through local IPRADerivations/ConciseIPRA modules.
"""
from __future__ import annotations
import argparse
import collections
import csv
import hashlib
import json
import pathlib
import re
import subprocess
import sys

TARGET = pathlib.Path('pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH')
PREFIX = 'IPRADerivations.AnalyticNumberTheory.GRH.'

def code_only(text):
    out = list(text)
    i, depth, string, line = 0, 0, False, False
    while i < len(text):
        c, pair = text[i], text[i:i+2]
        if line:
            if c == '\n': line = False
            else: out[i] = ' '
            i += 1
        elif depth:
            if pair == '/-': out[i:i+2] = '  '; depth += 1; i += 2
            elif pair == '-/': out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if c != '\n': out[i] = ' '
                i += 1
        elif string:
            if c == '\\' and i+1 < len(text):
                out[i] = ' '
                if text[i+1] != '\n': out[i+1] = ' '
                i += 2
            else:
                if c != '\n': out[i] = ' '
                if c == '"': string = False
                i += 1
        elif pair == '--': out[i:i+2] = '  '; line = True; i += 2
        elif pair == '/-': out[i:i+2] = '  '; depth = 1; i += 2
        elif c == '"': out[i] = ' '; string = True; i += 1
        else: i += 1
    return ''.join(out)

def imports(code):
    ans = []
    for m in re.finditer(r'^\s*(?:(?:public|private)\s+)?import\s+([^\n]+)', code, re.M):
        ans.extend(re.findall(r'[A-Za-z_][\w.]*', m.group(1)))
    return ans

def writecsv(path, rows, fields=None):
    if fields is None: fields = list(rows[0]) if rows else []
    with path.open('w', newline='', encoding='utf8') as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader(); w.writerows(rows)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo', type=pathlib.Path)
    ap.add_argument('--out', type=pathlib.Path, default=pathlib.Path('evidence'))
    a = ap.parse_args(); root = a.repo.resolve(); out = a.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    files = sorted((root/TARGET).rglob('*.lean'))
    if not files: ap.error('No GRH Lean sources found')
    patterns = {
        'eqTrans': r'\.eqTrans\b', 'eqSymm': r'\.eqSymm\b',
        'allE': r'\.allE\b', 'andE1': r'\.andE₁\b', 'andE2': r'\.andE₂\b',
        'wk': r'\.wk\b', 'shift': r'\.shift\b',
        'simpa': r'\bsimpa\b', 'ipra_subst': r'\bipra_subst\b',
        'ipra_tactic': r'\bipra_(?!subst\b)[A-Za-z_][\w]*',
        'sorry_or_admit': r'\b(?:sorry|admit)\b',
        'axiom_decl': r'^\s*(?:private\s+)?axiom\s',
        'native_decide': r'\bnative_decide\b',
        'classical': r'\bclassical\b',
        'set_maxRecDepth_zero': r'\bset_option\s+maxRecDepth\s+0\b',
        'set_maxHeartbeats_zero': r'\bset_option\s+maxHeartbeats\s+0\b',
    }
    declaration = re.compile(r'^\s*(?:@\[[^\n]*?\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|structure|inductive|opaque|axiom)\s+([^\s(:{]+)', re.M)
    families = collections.defaultdict(collections.Counter)
    rows, manifests, tactic_counts, witnesses = [], [], collections.Counter(), []
    local_codes, graph = {}, {}
    for srcroot in ('pra/Derivations/Lean','pra/ConciseIPRA/Lean'):
        for p in sorted((root/srcroot).rglob('*.lean')):
            name = '.'.join(p.relative_to(root/srcroot).with_suffix('').parts)
            code = code_only(p.read_text(encoding='utf8'))
            graph[name] = imports(code)
            if name.startswith(PREFIX): local_codes[name] = code
    for p in files:
        rel = str(p.relative_to(root)); family = p.relative_to(root/TARGET).parts[0]
        raw = p.read_bytes(); text = raw.decode('utf8')
        name = '.'.join(p.relative_to(root/'pra/Derivations/Lean').with_suffix('').parts)
        code = local_codes[name]
        r = {'path': rel, 'family': family, 'lines': len(text.splitlines()),
             'code_lines': sum(bool(s.strip()) for s in code.splitlines()),
             'bytes': len(raw), 'declarations_lexical': len(declaration.findall(code)),
             'direct_imports': len(graph[name])}
        for key, pat in patterns.items(): r[key] = len(re.findall(pat, code, re.M))
        rows.append(r)
        for k,v in r.items():
            if isinstance(v,int): families[family][k] += v
        families[family]['files'] += 1
        manifests.append({'path':rel,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw),'lines':r['lines']})
        tactic_counts.update(re.findall(r'\bipra_[A-Za-z_][\w]*',code))
        for m in declaration.finditer(code):
            witnesses.append({'path':rel,'line':code.count('\n',0,m.start(1))+1,'kind':m.group(1),'name':m.group(2)})
    # Reachability uses compact bit sets. No Mathlib/dependency-source graph is assumed.
    sys.setrecursionlimit(20000)
    names = sorted(graph); idx = {n:i for i,n in enumerate(names)}; reach, active = {}, set()
    def closure(n):
        if n in reach: return reach[n]
        if n in active: raise RuntimeError('Cycle in parsed imports at '+n)
        active.add(n); bits = 0
        for d in graph[n]:
            if d in idx: bits |= (1 << idx[d]) | closure(d)
        active.remove(n); reach[n] = bits; return bits
    redundant, edges = [], []
    for n in sorted(local_codes):
        ds = graph[n]
        for d in ds:
            edges.append({'module':n,'imports':d,'within_grh':int(d.startswith(PREFIX))})
            if d not in idx: continue
            for other in ds:
                if other != d and other in idx and closure(other) & (1 << idx[d]):
                    redundant.append({'module':n,'import':d,'also_via':other}); break
        closure(n)
    incoming = collections.Counter(e['imports'] for e in edges if e['within_grh'])
    total = collections.Counter()
    for c in families.values(): total.update(c)
    sha = subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD'], text=True).strip()
    status = subprocess.check_output(['git','-C',str(root),'status','--porcelain','--untracked-files=no'], text=True)
    summary = {'snapshot':sha,'tracked_worktree_clean':not status.strip(),
       'scope':str(TARGET),'method':'Lexical counts after blanking nested comments and strings; not a Lean parser or proof audit.',
       'totals':dict(total),'families':{k:dict(v) for k,v in sorted(families.items())},
       'top_files_by_lines':sorted(rows,key=lambda r:r['lines'],reverse=True)[:25],
       'ipra_commands_and_tactics':dict(tactic_counts.most_common()),
       'syntactically_transitive_direct_imports':len(redundant),
       'files_with_syntactically_transitive_imports':len({r['module'] for r in redundant}),
       'top_internal_import_counts':incoming.most_common(25),
       'local_modules_scanned_for_import_graph':len(graph)}
    (out/'census.json').write_text(json.dumps(summary,indent=2,ensure_ascii=False)+'\n')
    (out/'source_manifest.json').write_text(json.dumps(manifests,indent=2)+'\n')
    writecsv(out/'file_metrics.csv',rows)
    writecsv(out/'family_metrics.csv',[{'family':k,**dict(v)} for k,v in sorted(families.items())])
    writecsv(out/'declarations_lexical.csv',witnesses)
    writecsv(out/'import_edges.csv',edges)
    writecsv(out/'transitive_direct_imports.csv',redundant)
    print(json.dumps({'snapshot':sha,'totals':dict(total),'transitive_imports':len(redundant)},indent=2))

if __name__ == '__main__': main()
