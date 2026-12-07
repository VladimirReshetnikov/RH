#!/usr/bin/env python3
"""Reproduce the guide's lexical inventory; this is not a Lean type checker.

Usage: python3 scripts/inventory.py /path/to/RH --out artifacts
The checkout must contain pra/Derivations/Lean and pra/ConciseIPRA/Lean.
Comments (including nested block comments) and strings are masked while
preserving newlines before counting declarations or potential proof holes.
"""
from __future__ import annotations
import argparse, collections, csv, hashlib, json, re, subprocess
from pathlib import Path


def mask_lean(s: str) -> str:
    out = list(s)
    i, depth, state = 0, 0, 'code'
    while i < len(s):
        c = s[i]
        if state == 'block':
            if s.startswith('/-', i):
                out[i:i+2] = [' ', ' ']; depth += 1; i += 2; continue
            if s.startswith('-/', i):
                out[i:i+2] = [' ', ' ']; depth -= 1; i += 2
                if depth == 0: state = 'code'
                continue
            if c != '\n': out[i] = ' '
        elif state == 'line':
            if c == '\n': state = 'code'
            else: out[i] = ' '
        elif state == 'string':
            if c == '\\' and i + 1 < len(s):
                out[i] = ' '
                if s[i+1] != '\n': out[i+1] = ' '
                i += 2; continue
            if c == '"': state = 'code'
            if c != '\n': out[i] = ' '
        else:
            if s.startswith('/-', i):
                out[i:i+2] = [' ', ' ']; depth = 1; state = 'block'; i += 2; continue
            if s.startswith('--', i):
                out[i:i+2] = [' ', ' ']; state = 'line'; i += 2; continue
            if c == '"': out[i] = ' '; state = 'string'
        i += 1
    return ''.join(out)


def write_csv(path, fields, rows):
    with path.open('w', encoding='utf-8', newline='') as f:
        w = csv.DictWriter(f, fieldnames=fields); w.writeheader(); w.writerows(rows)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo', type=Path)
    ap.add_argument('--out', type=Path, default=Path('artifacts'))
    args = ap.parse_args(); repo = args.repo.resolve(); out = args.out
    out.mkdir(parents=True, exist_ok=True)
    base = repo / 'pra/Derivations/Lean/IPRADerivations'
    sha = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    decl_re = re.compile(r'(?m)^[ \t]*(?:@\[[^\n]*?\][ \t]*)?(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|inductive|structure|class|instance|axiom|opaque)\s+([^\s(:{\[=]+)')
    import_re = re.compile(r'(?m)^\s*(?:public\s+)?import\s+([^\n]+)')
    modules, declarations, edges, flags, files = [], [], [], [], []
    areas = collections.defaultdict(lambda: collections.Counter())
    token_counts = collections.Counter()
    for p in sorted(base.rglob('*.lean')):
        rel = p.relative_to(repo).as_posix(); short = p.relative_to(base).as_posix()
        raw = p.read_bytes(); src = raw.decode('utf-8'); clean = mask_lean(src)
        mod = 'IPRADerivations.' + short[:-5].replace('/', '.')
        area = short.split('/')[0]; topic = short.split('/')[1] if short.count('/') > 1 else ''
        imports = []
        for m in import_re.finditer(clean):
            imports.extend(x for x in m.group(1).split() if re.fullmatch(r'[A-Za-z0-9_.]+', x))
        header = re.search(r'/\-!\s*(.*?)\-/', src, re.S)
        summary = ' '.join(header.group(1).split()) if header else ''
        count = collections.Counter()
        for m in decl_re.finditer(clean):
            kind, name = m.groups(); line = clean.count('\n', 0, m.start()) + 1; count[kind] += 1
            stop = clean.find(':=', m.end())
            if stop < 0 or stop - m.end() > 8000: stop = min(len(clean), m.end() + 1500)
            signature = ' '.join(src[m.start():stop].split())
            evidence = 'object-judgment-in-signature' if ('⊢' in signature or re.search(r'\bPrf\b', signature)) else 'inspect-signature'
            declarations.append(dict(module=mod, path=rel, line=line, kind=kind, name=name,
                                     evidence_hint=evidence, signature=signature[:4000],
                                     url=f'https://github.com/VladimirReshetnikov/RH/blob/{sha}/{rel}#L{line}'))
        lines = len(src.splitlines()); code_lines = sum(bool(x.strip()) for x in clean.splitlines())
        row = dict(module=mod, path=rel, area=area, topic=topic, bytes=len(raw), lines=lines,
                   code_lines=code_lines, theorem_lemma_count=count['theorem']+count['lemma'],
                   declaration_count=sum(count.values()), import_count=len(imports),
                   imports=';'.join(imports), module_doc=summary,
                   sha256=hashlib.sha256(raw).hexdigest(),
                   url=f'https://github.com/VladimirReshetnikov/RH/blob/{sha}/{rel}')
        modules.append(row)
        for imp in imports: edges.append(dict(source=mod,target=imp))
        for token in ['sorry','admit','sorryAx','native_decide','implemented_by']:
            matches = list(re.finditer(r'(?<![\w])'+token+r'(?![\w])',clean))
            token_counts[token] += len(matches)
            for m in matches:
                flags.append(dict(path=rel, line=clean.count('\n',0,m.start())+1, token=token))
        for m in re.finditer(r'(?m)^\s*(?:private\s+)?axiom\s+([^\s:(]+)',clean):
            flags.append(dict(path=rel,line=clean.count('\n',0,m.start())+1,token='axiom-declaration:'+m.group(1)))
        for key, value in [('files',1),('bytes',len(raw)),('lines',lines),('code_lines',code_lines),
                           ('theorems_and_lemmas',count['theorem']+count['lemma']),('declarations',sum(count.values()))]:
            areas[area][key] += value
        files.append((hashlib.sha256(raw).hexdigest(),rel))
    write_csv(out/'module_inventory.csv', list(modules[0]),modules)
    write_csv(out/'declaration_index.csv',list(declarations[0]),declarations)
    write_csv(out/'import_edges.csv',['source','target'],edges)
    write_csv(out/'source_scan_flags.csv',['path','line','token'],flags)
    (out/'source_sha256.txt').write_text(''.join(f'{h}  {p}\n' for h,p in files),encoding='utf-8')
    module_names = {x['module'] for x in modules}
    ag = repo/'pra/Derivations/Lean/IPRADerivations.lean'
    agg_imports = []
    for m in import_re.finditer(mask_lean(ag.read_text())):
        agg_imports.extend(m.group(1).split())
    reachable = set(); todo = list(agg_imports)
    graph = {x['module']:x['imports'].split(';') if x['imports'] else [] for x in modules}
    while todo:
        n=todo.pop()
        if n in reachable: continue
        reachable.add(n); todo.extend(graph.get(n,[]))
    summary = dict(commit=sha, scope='pra/Derivations/Lean/IPRADerivations/**/*.lean',
      counting_method='lexical scan, comments and strings masked; not a Lean parser or kernel replay',
      total={k:sum(v[k] for v in areas.values()) for k in ['files','bytes','lines','code_lines','theorems_and_lemmas','declarations']},
      areas=dict(sorted(areas.items())), token_occurrences=dict(token_counts),
      axiom_declarations=[x for x in flags if x['token'].startswith('axiom-declaration:')],
      imports=len(edges), distinct_external_imports=sorted({e['target'] for e in edges if e['target'] not in module_names}),
      umbrella_imports=len(agg_imports), umbrella_reachable_project_modules=len(reachable & module_names),
      not_reached_from_umbrella=sorted(module_names-reachable),
      toolchain=(repo/'lean-toolchain').read_text().strip(),
      manifest=json.loads((repo/'lake-manifest.json').read_text()))
    (out/'inventory_summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:summary[k] for k in ['commit','total','areas','token_occurrences','axiom_declarations','imports','umbrella_imports','umbrella_reachable_project_modules','not_reached_from_umbrella','toolchain']},indent=2))


if __name__=='__main__': main()
