#!/usr/bin/env python3
"""Reproduce small, static family-similarity and import-closure measurements.
Usage: python3 family_audit.py /path/to/RH [output.json]
Not a parser or Lean proof checker. Ratios only select manual-review candidates.
"""
import difflib
import json
import re
import sys
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

repo = Path(sys.argv[1])
base = repo / 'pra/Derivations/Lean'
grh = base / 'IPRADerivations/AnalyticNumberTheory/GRH'
family_names = {'Evaluators', 'Primes', 'Contours', 'Disk', 'Characters', 'ChangedLevel', 'Perron', 'Euler'}
groups = defaultdict(list)
for f in sorted(grh.rglob('*.lean')):
    if f.relative_to(grh).parts[0] not in family_names:
        continue
    name = re.sub('Quadratic|Quartic|Nonprincipal|Principal|Retained', 'X', f.name)
    source = re.sub('Quadratic|Quartic|Nonprincipal|Principal|Retained', 'X', f.read_text())
    # Deliberately simple text heuristic, not a nested-comment parser.
    source = re.sub(r'/--?.*?-/', '', source, flags=re.S)
    lines = [line.strip() for line in source.splitlines() if line.strip()
             and not line.startswith(('import ', 'open ', 'namespace ', 'end '))]
    groups[name].append((str(f.relative_to(grh)), lines))
pairs = []
for group in groups.values():
    for i, (path, lines) in enumerate(group):
        for other, other_lines in group[i + 1:]:
            ratio = difflib.SequenceMatcher(None, lines, other_lines, autojunk=False).ratio()
            pairs.append({'file_a': path, 'file_b': other, 'normalized_line_similarity': ratio,
                          'normalized_lines_a': len(lines), 'normalized_lines_b': len(other_lines)})
files = {str(p.relative_to(base)).replace('/', '.').removesuffix('.lean'): p for p in base.rglob('*.lean')}
imports = {n: [line.split()[1] for line in p.read_text().splitlines() if line.startswith('import ')]
           for n, p in files.items()}
@lru_cache(None)
def reach(module):
    out = set()
    for imported in imports.get(module, []):
        out.add(imported)
        out.update(reach(imported))
    return frozenset(out)
prefix = 'IPRADerivations.AnalyticNumberTheory.GRH.'
chosen = ['Evaluators.Principal.Taylor.PrincipalTaylorScheduledTable',
          'Evaluators.Quadratic.QuadraticTaylorScheduledTable',
          'Evaluators.Shared.GaussianTaylorRows',
          'Evaluators.Quartic.Taylor.QuarticTaylorBudgets',
          'Evaluators.Quartic.Taylor.QuarticTaylorScheduledTable']
closures = []
for short in chosen:
    module = prefix + short
    counts = {'module': short, 'reachable_import_names': len(reach(module)),
              'reachable_GRH_modules': sum(m.startswith(prefix) for m in reach(module)),
              'reachable_quartic_modules': sum('.Evaluators.Quartic.' in m for m in reach(module)),
              'direct_import_marginals': []}
    for imported in imports[module]:
        other = set()
        for alternative in imports[module]:
            if alternative != imported:
                other.add(alternative)
                other.update(reach(alternative))
        unique = ({imported} | set(reach(imported))) - other
        counts['direct_import_marginals'].append({'import': imported, 'unique_import_names': len(unique)})
    closures.append(counts)
report = {
    'scope': str(grh.relative_to(repo)),
    'limits': 'Source heuristic only. Imports outside materialized IPRADerivations stop at their names. No timings or Lean checks.',
    'top_normalized_pairs': sorted(pairs, key=lambda v: -v['normalized_line_similarity'])[:25],
    'import_closures': closures,
    'GRH_modules_transitively_depending_on_QuarticTaylorBudgets': sum(
        prefix + 'Evaluators.Quartic.Taylor.QuarticTaylorBudgets' in reach(m)
        for m in imports if m.startswith(prefix)),
    'selected_rectangle_existential_occurrences': sum(
        p.read_text().count('∃ a ≤ N, ∃ b ≤ M') for p in grh.rglob('*.lean')),
}
result = json.dumps(report, indent=2, ensure_ascii=False) + '\n'
if len(sys.argv) > 2:
    Path(sys.argv[2]).write_text(result)
else:
    print(result)
