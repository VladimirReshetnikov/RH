#!/usr/bin/env python3
"""Reproduce the source census and import map for the GRH architecture review.

Standard library only. This is a lexical source audit, not a Lean elaborator or
a proof checker. It never downloads dependencies or modifies the checkout.
"""
import argparse
import collections
import csv
import hashlib
import html
import json
import re
import subprocess
from pathlib import Path

PIN = '1a695e29f7581c7c845a57098698dd6c35c78c0a'
GRH = 'IPRADerivations.AnalyticNumberTheory.GRH.'
ENDPOINTS = {
    'report_receiver': GRH + 'Primes.Progressions.RetainedCharacterPerronGRHEndpoint',
    'cofinal_receiver': GRH + 'Primes.Windows.PrimeRemainderCofinalNearScale',
}


def erase_comments_strings(text):
    """Keep source positions/newlines; erase nested Lean comments and literals."""
    out = list(text)
    n = len(text)
    i = 0
    while i < n:
        start = i
        if text.startswith('--', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text.startswith('/-', i):
            depth = 1
            i += 2
            while i < n and depth:
                if text.startswith('/-', i):
                    depth += 1
                    i += 2
                elif text.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
        else:
            raw = re.compile(r'r(#+)?"').match(text, i) if text[i] == 'r' else None
            if raw:
                closing = '"' + (raw.group(1) or '')
                j = text.find(closing, raw.end())
                i = n if j < 0 else j + len(closing)
            elif text[i] == '"':
                i += 1
                while i < n:
                    if text[i] == '\\':
                        i += 2
                    elif text[i] == '"':
                        i += 1
                        break
                    else:
                        i += 1
            elif text[i] == '«':
                # Quoted identifiers are not proof-hole keywords.
                j = text.find('»', i + 1)
                i = n if j < 0 else j + 1
            else:
                i += 1
                continue
        for k in range(start, min(i, n)):
            if out[k] != '\n':
                out[k] = ' '
    return ''.join(out)


def csv_write(path, fields, rows):
    with path.open('w', newline='', encoding='utf-8') as f:
        writer = csv.DictWriter(f, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    repo, out = args.repo.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    commit = subprocess.check_output(['git', '-C', str(repo), 'rev-parse', 'HEAD'], text=True).strip()
    if commit != PIN:
        raise SystemExit(f'Expected source revision {PIN}; observed {commit}. No source artifacts regenerated.')
    scopes = [
        ('ConciseIPRA', 'pra/ConciseIPRA/Lean', 'ConciseIPRA'),
        ('IPRADerivations', 'pra/Derivations/Lean', 'IPRADerivations'),
        ('Analytic source', 'grh/Lean/grh/src', ''),
    ]
    modules = {}
    declarations, trust, imports = [], [], []
    scope_totals = collections.defaultdict(collections.Counter)
    family_totals = collections.defaultdict(collections.Counter)
    decl_pattern = re.compile(
        r'^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*'
        r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom)'
        r'\s+([^\s:({\[]+)', re.M)
    trust_pattern = re.compile(r'(?<![\w\u0080-\uffff])(sorryAx|sorry|admit|native_decide|axiom)(?![\w\u0080-\uffff])')
    for scope, relative, package in scopes:
        base = repo / relative
        for path in sorted(base.rglob('*.lean')):
            rel = path.relative_to(repo).as_posix()
            module = '.'.join(path.relative_to(base).with_suffix('').parts)
            # Both build roots can use the same module name. Keep their environments separate.
            key = ('source:' if scope == 'Analytic source' else '') + module
            source = path.read_text(encoding='utf-8')
            code = erase_comments_strings(source)
            lines = source.splitlines()
            family = module[len(GRH):].split('.')[0] if module.startswith(GRH) else ''
            matches = list(decl_pattern.finditer(code))
            deps = []
            for match in re.finditer(r'^[ \t]*(?:(?:public|private)\s+)?import\s+([^\n]+)', code, re.M):
                deps.extend(re.findall(r'[A-Za-z_][\w.]*', match.group(1)))
            docs = re.findall(r'/\-!([\s\S]*?)\-/', source)
            summary = re.sub(r'\s+', ' ', docs[0]).strip()[:1000] if docs else ''
            record = dict(scope=scope, module=module, path=rel, family=family,
                          physical_lines=len(lines), code_lines=sum(bool(s.strip()) for s in code.splitlines()),
                          declarations=len(matches), direct_imports=len(deps), sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                          summary=summary, imports=deps)
            modules[key] = record
            if package == '' or module.startswith(package + '.'):
                counts = collections.Counter(files=1, physical_lines=record['physical_lines'], code_lines=record['code_lines'], declarations=len(matches))
                scope_totals[scope].update(counts)
                if family:
                    scope_totals['GRH subtree'].update(counts)
                    family_totals[family].update(counts)
            for match in matches:
                declarations.append(dict(scope=scope, module=module, path=rel,
                    line=code.count('\n', 0, match.start())+1, kind=match.group(1), name=match.group(2)))
            for dep in deps:
                imports.append(dict(environment='analytic' if scope == 'Analytic source' else 'root', module=module, imported=dep))
            for match in trust_pattern.finditer(code):
                line = code.count('\n', 0, match.start())+1
                trust.append(dict(scope=scope, path=rel, line=line, token=match.group(), source=lines[line-1].strip()))

    closures = {}
    for label, entry in ENDPOINTS.items():
        if entry not in modules:
            closures[label] = {'entry': entry, 'present': False}
            continue
        visited, external, stack = set(), set(), [entry]
        while stack:
            current = stack.pop()
            if current in visited:
                continue
            visited.add(current)
            for dep in modules[current]['imports']:
                if dep in modules and not dep.startswith('source:'):
                    stack.append(dep)
                else:
                    external.add(dep)
        closures[label] = {'entry': entry, 'present': True, 'local_module_count': len(visited),
                           'grh_module_count': sum(x.startswith(GRH) for x in visited),
                           'local_modules': sorted(visited), 'external_direct_module_names': sorted(external)}

    family_edges = collections.Counter()
    for row in imports:
        if row['environment'] == 'root' and row['module'].startswith(GRH) and row['imported'].startswith(GRH):
            family_edges[(row['module'][len(GRH):].split('.')[0], row['imported'][len(GRH):].split('.')[0])] += 1

    summary = dict(pinned_commit=PIN, observed_commit=commit, pin_matches=commit == PIN,
                   scope_totals=dict(scope_totals), grh_families=dict(family_totals),
                   trust_token_counts=dict(collections.Counter(row['token'] for row in trust)),
                   audit_kind='Lexical source inventory; no Lean elaboration, kernel replay, or declaration-dependency extraction.',
                   closures={k:{x:y for x,y in v.items() if x not in ('local_modules','external_direct_module_names')} for k,v in closures.items()})
    (out/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
    (out/'module_graph.json').write_text(json.dumps({'commit':commit,'modules':modules,'closures':closures}, ensure_ascii=False, indent=2)+'\n')
    csv_write(out/'modules.csv', ['scope','module','path','family','physical_lines','code_lines','declarations','direct_imports','sha256','summary'],
              [{k:v for k,v in row.items() if k != 'imports'} for row in modules.values()])
    csv_write(out/'declarations.csv', ['scope','module','path','line','kind','name'], declarations)
    csv_write(out/'import_edges.csv', ['environment','module','imported'], imports)
    csv_write(out/'trust_tokens.csv', ['scope','path','line','token','source'], trust)
    csv_write(out/'family_imports.csv', ['consumer','dependency','import_edges'],
              [dict(consumer=a,dependency=b,import_edges=n) for (a,b),n in sorted(family_edges.items())])
    csv_write(out/'grh_families.csv', ['family','files','physical_lines','code_lines','declarations'],
              [dict(family=f,**v) for f,v in sorted(family_totals.items())])
    (out/'SOURCE_SHA256SUMS.txt').write_text(''.join(row['sha256']+'  '+row['path']+'\n' for row in modules.values()))
    rows = []
    for row in modules.values():
        if not row['family']:
            continue
        url = 'https://github.com/VladimirReshetnikov/RH/blob/'+commit+'/'+row['path']
        short = row['module'][len(GRH):]
        rows.append('<tr><td>'+html.escape(row['family'])+'</td><td><a href="'+html.escape(url)+'">'+html.escape(short)+'</a></td><td>'+str(row['physical_lines'])+'</td><td>'+html.escape(row['summary'])+'</td></tr>')
    page = '''<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width"><title>Existing GRH in iPRA: source atlas</title>
<style>body{font:16px/1.5 system-ui,sans-serif;max-width:1600px;margin:3rem auto;padding:0 2rem;color:#183448;background:#fbfcfd}h1{font-weight:650}input{font:inherit;width:95%;padding:12px;border:1px solid #bdcbd3;border-radius:6px}table{width:100%;border-collapse:collapse;font-size:13px}th,td{vertical-align:top;text-align:left;padding:9px;border-bottom:1px solid #d9e3e8}th{position:sticky;top:0;background:#e9f0f3}a{color:#166c75}td:nth-child(2){min-width:22rem;overflow-wrap:anywhere}small{color:#526570}</style>
<h1>The existing GRH development in iPRA</h1><p>Searchable source atlas. Pin: <code>'''+commit+'''</code>. The descriptions below are extracted module comments, not independent proof-status judgments. See the companion report for theorem hypotheses and status.</p><input id="query" placeholder="Filter by module, family, or description" aria-label="Filter modules"><p id="count"></p><table><thead><tr><th>Family</th><th>Module</th><th>Lines</th><th>Source description</th></tr></thead><tbody>'''+''.join(rows)+'''</tbody></table>
<script>const rows=[...document.querySelectorAll('tbody tr')];const input=document.querySelector('#query');function filter(){const q=input.value.toLowerCase().split(/\\s+/).filter(Boolean);let n=0;for(const r of rows){const s=r.textContent.toLowerCase();const yes=q.every(x=>s.includes(x));r.hidden=!yes;n+=yes}document.querySelector('#count').textContent=n+' of '+rows.length+' modules'}input.addEventListener('input',filter);filter();</script></html>'''
    (out/'source_atlas.html').write_text(page)
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
