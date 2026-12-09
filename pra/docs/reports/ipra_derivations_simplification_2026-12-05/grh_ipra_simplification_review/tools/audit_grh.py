#!/usr/bin/env python3
"""Reproduce a lexical inventory of the GRH sources, without running Lean.

Usage: python3 audit_grh.py /path/to/RH --out ../data

This is a source audit, not a parser, dependency minimizer, or proof checker.
Counts called declarations, patterns, or repeated blocks are explicitly lexical.
The import graph covers on-disk IPRADerivations modules only; missing modules are
reported.  No files in the repository are changed.
"""
from __future__ import annotations
import argparse
import collections
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

PREFIX = 'IPRADerivations.AnalyticNumberTheory.GRH.'
RELATIVE = Path('pra/Derivations/Lean')
DECL = re.compile(r'^\s*(?:@\[[^\n]*?\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*(theorem|lemma|def|abbrev|opaque|axiom|structure|inductive|instance)\s+([^\s(:{\[]+)')
PATTERNS = {
    'ipra_subst': r'\bipra_subst\b',
    'ipra_enter': r'\bipra_enter\b',
    'ipra_elim': r'\bipra_elim\b',
    'ipra_rw': r'\bipra_rw\b',
    'ipra_gauss_eq': r'\bipra_gauss_eq\b',
    'ipra_ring': r'\bipra_ring\b',
    'ipra_qfind': r'\bipra_qfind\b',
    'simpa': r'\bsimpa\b',
    'simp': r'\bsimp\b',
    'Prf_allE': r'\bPrf\.allE\b',
    'eqTrans': r'\beqTrans\b',
    'eqSymm': r'\beqSymm\b',
    'wk': r'\.wk\b',
    'shift': r'\bSyn\.shift\b',
    'sorry_or_admit': r'\b(?:sorry|admit)\b',
    'maxHeartbeats': r'\bmaxHeartbeats\b',
    'maxRecDepth': r'\bmaxRecDepth\b',
}


def strip_comments(text: str) -> str:
    """Blank nested /- -/ and -- comments, preserving strings and newlines.

    Handles ordinary Lean strings and escapes. Not a complete Lean lexer: quoted
    syntax and character-literal corner cases may differ. Counts are lexical.
    """
    out = list(text)
    i = 0
    depth = 0
    string = False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                out[i:i+2] = '  '; depth += 1; i += 2
            elif text.startswith('-/', i):
                out[i:i+2] = '  '; depth -= 1; i += 2
            else:
                if text[i] != '\n': out[i] = ' '
                i += 1
        elif string:
            if text[i] == '\\': i += 2
            else:
                if text[i] == '"': string = False
                i += 1
        elif text.startswith('--', i):
            while i < len(text) and text[i] != '\n': out[i] = ' '; i += 1
        elif text.startswith('/-', i):
            out[i:i+2] = '  '; depth = 1; i += 2
        else:
            if text[i] == '"': string = True
            i += 1
    return ''.join(out)


def imports(code: str) -> list[str]:
    result = []
    for line in code.splitlines():
        m = re.match(r'^\s*(?:(?:public|private)\s+)?import\s+(.+)', line)
        if m:
            result.extend(re.findall(r'[A-Za-z_][A-Za-z_0-9.]*', m[1]))
    return result


def dump_csv(path: Path, rows: list[dict], fields: list[str] | None = None) -> None:
    with path.open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=fields or list(rows[0]) if rows else fields or [])
        writer.writeheader(); writer.writerows(rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('repo', type=Path)
    parser.add_argument('--out', type=Path, default=Path('data'))
    args = parser.parse_args()
    repo = args.repo.resolve(); args.out.mkdir(parents=True, exist_ok=True)
    src = repo / RELATIVE
    modules = {}
    source_hashes = []
    files = []
    declaration_rows = []
    blocks: dict[str, list[tuple[str, int]]] = collections.defaultdict(list)
    block_examples = {}
    for path in sorted((src / 'IPRADerivations').rglob('*.lean')):
        module = '.'.join(path.relative_to(src).with_suffix('').parts)
        text = path.read_text(encoding='utf-8')
        code = strip_comments(text)
        modules[module] = imports(code)
        if not module.startswith(PREFIX): continue
        rel = path.relative_to(repo).as_posix()
        raw_lines = text.splitlines(); code_lines = code.splitlines()
        family = module[len(PREFIX):].split('.')[0]
        declarations = []
        for i, line in enumerate(code_lines, 1):
            m = DECL.match(line)
            if m:
                declarations.append((i, m[1], m[2]))
                declaration_rows.append({'path':rel, 'line':i, 'kind':m[1], 'name':m[2]})
        count = collections.Counter(k for _, k, _ in declarations)
        row = {'path':rel, 'module':module, 'family':family,
               'raw_lines':len(raw_lines),
               'nonblank_raw_lines':sum(bool(x.strip()) for x in raw_lines),
               'nonblank_code_lines':sum(bool(x.strip()) for x in code_lines),
               'comment_only_nonblank_lines':sum(bool(a.strip()) and not bool(b.strip()) for a, b in zip(raw_lines, code_lines)),
               'bytes':len(text.encode()), 'declarations_lexical':len(declarations),
               'theorem_lemma_lexical':count['theorem'] + count['lemma'],
               'def_abbrev_lexical':count['def'] + count['abbrev'],
               'direct_imports':len(modules[module])}
        for key, pattern in PATTERNS.items(): row[key] = len(re.findall(pattern, code))
        files.append(row)
        source_hashes.append({'path':rel, 'sha256':hashlib.sha256(text.encode()).hexdigest(), 'bytes':len(text.encode())})
        # Duplicate windows are exact up to whitespace/comments. Suppress common
        # file headers; theorem signatures deliberately remain eligible.
        nonempty = [(i, re.sub(r'\s+', ' ', line.strip())) for i, line in enumerate(code_lines, 1) if line.strip()]
        for k in range(len(nonempty)-5):
            window = nonempty[k:k+6]
            if any(re.match(r'^(import|namespace|end|open|set_option|variable|local notation)\b', x[1]) for x in window): continue
            content = '\n'.join(x[1] for x in window)
            if len(content) < 180: continue
            digest = hashlib.sha256(content.encode()).hexdigest()
            blocks[digest].append((rel, window[0][0]))
            if digest not in block_examples: block_examples[digest] = content

    names = sorted(modules); ids = {name:i for i,name in enumerate(names)}
    graph = {m:[d for d in deps if d in modules] for m,deps in modules.items()}
    reverse = {m:[] for m in modules}
    for m, deps in graph.items():
        for d in deps: reverse[d].append(m)
    cycles = []
    def closure(g):
        result = {}; visiting = set()
        def visit(m):
            if m in result: return result[m]
            if m in visiting: cycles.append(m); return 0
            visiting.add(m)
            bits = 0
            for d in g[m]: bits |= (1 << ids[d]) | visit(d)
            visiting.remove(m); result[m] = bits
            return bits
        # Stack depth > default is possible in the large module chain.
        import sys; sys.setrecursionlimit(max(20000, len(g)*2))
        for m in g: visit(m)
        return result
    reach = closure(graph); dependents = closure(reverse)
    redundant = []
    missing = collections.Counter()
    for m, deps in modules.items():
        for d in deps:
            if d not in modules: missing[d] += 1
    target_mask = sum(1 << ids[row['module']] for row in files)
    for row in files:
        m = row['module']; deps = graph[m]
        row['resolved_transitive_imports'] = reach[m].bit_count()
        row['resolved_direct_dependents'] = len(reverse[m])
        row['resolved_transitive_dependents'] = dependents[m].bit_count()
        row['target_transitive_dependents'] = (dependents[m] & target_mask).bit_count()
        red = 0
        for d in deps:
            via = sorted(x for x in deps if x != d and (reach[x] & (1 << ids[d])))
            if via:
                red += 1
                redundant.append({'path':row['path'], 'redundant_import':d, 'already_reached_via':via[0]})
        row['graph_redundant_direct_imports'] = red

    families = []
    for family in sorted({r['family'] for r in files}):
        rs = [r for r in files if r['family'] == family]
        families.append({'family':family,'files':len(rs), **{k:sum(r[k] for r in rs) for k in ('raw_lines','nonblank_raw_lines','nonblank_code_lines','comment_only_nonblank_lines','declarations_lexical','theorem_lemma_lexical','def_abbrev_lexical','direct_imports','graph_redundant_direct_imports')}})

    duplicates = []
    for digest, hits in blocks.items():
        distinct = len({p for p,_ in hits})
        if distinct < 3: continue
        duplicates.append({'sha256':digest,'occurrences':len(hits),'files':distinct,'example':block_examples[digest],'locations':[{'path':p,'line':line} for p,line in hits]})
    duplicates.sort(key=lambda x:(-x['files'],-x['occurrences'],x['sha256']))
    # Do not add overlapping repeated windows into a savings estimate.
    totals = {'files':len(files), **{k:sum(r[k] for r in files) for k in files[0] if isinstance(files[0][k],int) and k not in ('resolved_transitive_imports','resolved_direct_dependents','resolved_transitive_dependents','target_transitive_dependents')}}
    sha = subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
    status = subprocess.check_output(['git','status','--short'],cwd=repo,text=True).strip()
    summary = {
        'repository':'https://github.com/VladimirReshetnikov/RH', 'commit':sha,
        'tracked_checkout_status':status, 'target_prefix':PREFIX,
        'methodology':{
            'lines':'len(text.splitlines()); code lines blank nested block and line comments, preserving strings and newlines',
            'declarations':'line-anchored lexical regex; not an elaborated environment inventory',
            'patterns':'regex occurrence counts after comment stripping; not proof counts or optimization opportunities',
            'graph':'all on-disk IPRADerivations .lean files; import reachability ignores imports outside this namespace and missing modules',
            'redundant_imports':'direct imported module reachable through another direct imported module; this alone does not reduce transitive dependencies',
            'duplicates':'six consecutive nonblank comment-stripped lines, whitespace-normalized, >=180 characters; appears in >=3 files; overlapping windows are NOT disjoint savings',
            'limitations':'No Lean build, kernel checking, elapsed-time, memory, .olean-size, or correctness claim is made.'},
        'totals':totals, 'families':families,
        'graph':{'resolved_modules':len(modules),'missing_imports':dict(sorted(missing.items())),'cycle_vertices':sorted(set(cycles)),'redundant_import_edges':len(redundant),'files_with_redundant_imports':len({r['path'] for r in redundant})},
        'largest_files':sorted(files,key=lambda r:-r['raw_lines'])[:40],
        'most_target_dependents':sorted(files,key=lambda r:-r['target_transitive_dependents'])[:40],
        'most_direct_dependents':sorted(files,key=lambda r:-r['resolved_direct_dependents'])[:40],
        'duplicate_window_classes_ge_3_files':len(duplicates),
    }
    (args.out/'audit_summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    (args.out/'source_manifest.json').write_text(json.dumps(source_hashes,indent=2)+'\n')
    (args.out/'duplicate_windows.json').write_text(json.dumps(duplicates,indent=2)+'\n')
    dump_csv(args.out/'files.csv',files)
    dump_csv(args.out/'families.csv',families)
    dump_csv(args.out/'declarations.csv',declaration_rows)
    dump_csv(args.out/'redundant_imports.csv',redundant,['path','redundant_import','already_reached_via'])
    dump_csv(args.out/'import_edges.csv',[{'module':m,'imported_module':d} for m in sorted(modules) for d in modules[m]],['module','imported_module'])
    completion_prefix = PREFIX + 'Completion.'
    boundary_edges = [{'module':m,'imported_module':d} for m in sorted(modules)
                      if m.startswith(PREFIX) and not m.startswith(completion_prefix)
                      for d in modules[m] if d.startswith(completion_prefix)]
    completion_modules = [m for m in modules if m.startswith(completion_prefix)]
    target = completion_prefix + 'KernelNodesWeighted'
    goal = PREFIX + 'Arithmetic.Gaussian.StandardGaussianFiniteFolds'
    queue = collections.deque([[target]]); seen = {target}; sample_path = None
    while queue:
        path = queue.popleft()
        if path[-1] == goal: sample_path = path; break
        for d in graph.get(path[-1], []):
            if d not in seen: seen.add(d); queue.append(path+[d])
    boundary = {
        'other_grh_families_importing_completion':boundary_edges,
        'kernel_nodes_to_standard_gaussian_folds_path':sample_path,
        'completion_prefix_counts':{k:sum(m.rsplit('.',1)[1].startswith(k) for m in completion_modules)
                                    for k in ['Semantic','PrimeWindow','SourceCoefficientReduction','Cyclotomic','KernelNodes','WideCap','Block','Retained','Terminal','ShortSide']},
        'prefix_count_caveat':'Filename-prefix groups are lexical; they are not a classification of all declarations by logical role.'}
    (args.out/'boundary_notes.json').write_text(json.dumps(boundary,indent=2)+'\n')
    # Two manually selected, longer repeated sequences. Unlike six-line windows,
    # these counts do not add overlapping windows from the same repeated region.
    case_specs = [
        ('marked_geometry', 'Contours/Residues/RetainedNonprincipalMarkedGeometry.lean',76,85),
        ('cyclotomic_selected_level_lets', 'Completion/CyclotomicCompositeLevel.lean',131,139),
    ]
    cases = []
    grh_root = src / Path(*PREFIX.rstrip('.').split('.'))
    normalize = lambda line: re.sub(r'\s+',' ',line.strip())
    target_texts = {r['path']:[normalize(line) for line in (repo/r['path']).read_text().splitlines()] for r in files}
    for name, relative_path, first, last in case_specs:
        case_path = grh_root / relative_path
        if not case_path.exists(): continue
        sequence = [normalize(line) for line in case_path.read_text().splitlines()[first-1:last]]
        locations = [{'path':p,'line':i+1} for p,lines in target_texts.items()
                     for i in range(len(lines)-len(sequence)+1) if lines[i:i+len(sequence)]==sequence]
        cases.append({'name':name,'source':case_path.relative_to(repo).as_posix(),'first':first,'last':last,
                      'line_count':len(sequence),'occurrences':len(locations),'files':len({r['path'] for r in locations}),
                      'snippet':'\n'.join(sequence),'locations':locations})
    (args.out/'selected_duplicate_blocks.json').write_text(json.dumps(cases,indent=2)+'\n')
    print(json.dumps({'commit':sha,'totals':totals,'families':families,'graph':summary['graph'],'largest_files':[{'path':r['path'],'lines':r['raw_lines']} for r in summary['largest_files'][:12]],'duplicates_ge_3_files':len(duplicates)},indent=2))


if __name__ == '__main__': main()
