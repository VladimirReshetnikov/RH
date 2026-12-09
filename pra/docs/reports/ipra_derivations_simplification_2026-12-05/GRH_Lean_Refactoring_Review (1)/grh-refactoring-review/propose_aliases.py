#!/usr/bin/env python3
"""Generate an exact-source-guarded *candidate* patch. No Lean verification here.
Run from any directory: python propose_aliases.py /path/to/RH > aliases.patch
Then: git -C /path/to/RH apply --check /absolute/path/aliases.patch
The tool does not modify the repository. All five blobs must match the review.
"""
import argparse
import difflib
import hashlib
from pathlib import Path
import re
import sys

ROOT = Path('pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH')
FILES = {
    'Completion/ChartRecentringAssembly.lean': ('bd3a0409f5bcc256e75515d612cf9182aa32b949', 7, 6),
    'Completion/ChartRecentringCoefficients.lean': ('38f8afddeaa334f8895491624df62b8a6c340074', 8, 6),
    'Completion/KernelNodesPole.lean': ('dbc23fdf60b1d75ba5bdefb969966cc98a65b779', 12, 6),
    'Completion/KernelNodesStage.lean': ('7da7887d032adb960522c8179ad56a523393e8b6', 10, 6),
    'Primes/Progressions/RetainedCharacterPerronGRHEndpoint.lean': ('6d3c4d7eb4cec6fce008b4c94272526e55326ce1', 21, 0),
}
A = 'horizon (demand (constantCap c) noSlack) (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)'
B = 'horizon (demand (constantCap c) noSlack) T P zero x'
AA = 'constantNextHorizon c T P x'
BB = 'constantStartHorizon c T P x'
MARKER = 'variable {n : ℕ} {Γ : List (Fm PTm n)}'
DEFS = ('\n\n/-- Backward demand at the next stage under the schedule binder. -/\n'
        'abbrev constantNextHorizon (c : PTm 1) (T P x : PTm n) : PTm (n+1) :=\n  ' + A +
        '\n\n/-- Backward demand at the initial stage. -/\n'
        'abbrev constantStartHorizon (c : PTm 1) (T P x : PTm n) : PTm n :=\n  ' + B)
OPEN = 'open ChartRecentringAssembly (constantNextHorizon constantStartHorizon)\n\n'
REPORT_MARKER = 'private abbrev reportPrecision : PTm 3 := Syn.shift comparatorWeightPrecision'
REPORT_DEFS = ("\n\n/-- Uniform input at the receiver's small-divisor rows. -/\n"
               'abbrev reportInputFormula (test : PTm 3 → PTm 3 → Fm PTm 3) : Fm PTm 2 :=\n'
               '  (largeRange ⋏ sieveLargeRange) ⟶\n'
               '    Fm.all (dvd (var 0) reportModulus ⟶\n'
               '      le (var 0) (isqrt reportCutoff) ⟶ test reportCutoff (var 0))')
REPORT_RE = re.compile(r'\(largeRange ⋏ sieveLargeRange\) ⟶\s+Fm\.all \(dvd \(var 0\) reportModulus ⟶\s+le \(var 0\) \(isqrt reportCutoff\) ⟶\s+([A-Za-z][A-Za-z0-9_]*) reportCutoff \(var 0\)\)')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def git_blob(data):
    return hashlib.sha1(f'blob {len(data)}\0'.encode('ascii') + data).hexdigest()


def transform(name, s):
    _, na, nb = FILES[name]
    if name.startswith('Completion/'):
        require(s.count(A) == na and s.count(B) == nb, f'{name}: unexpected occurrences')
        require(s.count(MARKER) == 1 and AA not in s and BB not in s, f'{name}: unexpected marker or alias')
        t = s.replace(A, AA).replace(B, BB)
        if name.endswith('/ChartRecentringAssembly.lean'):
            t = t.replace(MARKER, MARKER + DEFS)
            back = t.replace(MARKER + DEFS, MARKER)
        else:
            t = t.replace(MARKER, OPEN + MARKER)
            back = t.replace(OPEN + MARKER, MARKER)
        back = back.replace(AA, A).replace(BB, B)
    else:
        originals = [m.group(0) for m in REPORT_RE.finditer(s)]
        require(len(originals) == na and s.count(REPORT_MARKER) == 1 and 'reportInputFormula' not in s,
                f'{name}: unexpected report source')
        t = REPORT_RE.sub(lambda m: 'reportInputFormula ' + m.group(1), s)
        t = t.replace(REPORT_MARKER, REPORT_MARKER + REPORT_DEFS)
        it = iter(originals)
        back = re.sub(r'reportInputFormula [A-Za-z][A-Za-z0-9_]*', lambda _: next(it),
                      t.replace(REPORT_MARKER + REPORT_DEFS, REPORT_MARKER))
        require(next(it, None) is None, f'{name}: not all expansions used')
    require(back == s, f'{name}: reverse transformation failed')
    return t


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path)
    args = p.parse_args()
    patches = []
    total_before = total_after = 0
    for name, (sha, _, _) in FILES.items():
        path = ROOT / name
        data = (args.repo / path).read_bytes()
        require(git_blob(data) == sha, f'{path}: blob differs from reviewed snapshot; no patch emitted')
        s = data.decode('utf-8')
        require(s.endswith('\n') and '\r\n' not in s, f'{path}: unexpected line endings')
        t = transform(name, s)
        total_before += len(s); total_after += len(t)
        patches.extend(difflib.unified_diff(s.splitlines(keepends=True), t.splitlines(keepends=True),
                                           fromfile='a/'+path.as_posix(), tofile='b/'+path.as_posix()))
        print(f'{name}: {len(s)} -> {len(t)} Unicode characters; '
              f'{s.count(chr(10))} -> {t.count(chr(10))} lines; round trip OK', file=sys.stderr)
    print(f'Total: {total_before} -> {total_after} characters', file=sys.stderr)
    sys.stdout.buffer.write(''.join(patches).encode('utf-8'))


if __name__ == '__main__':
    main()
