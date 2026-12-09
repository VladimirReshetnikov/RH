#!/usr/bin/env python3
"""Read-only repository check of the two review patches.

Copies only the four target files to a temporary directory and applies the
patches there. Checks exact equality outside the six designated proof bodies.
This is textual validation, NOT Lean parsing, elaboration, or kernel checking.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SHA = '03f1cb4ca1db4a18a1c9b70b7d5c26127a741011'
BASE = 'pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/'
TARGETS = {
    'Completion/SlackScheduleGuard.lean': [
        'slack_guard_of_room', 'slack_stage_room', 'slack_truncation_on_schedule'],
    'Completion/CyclotomicCompositeValues.lean': ['embedded_congr'],
    'Completion/CyclotomicProgramMonicLists.lean': ['good_congr'],
    'Terminal/Filling/TerminalFillingProductAction.lean': ['selection_transport'],
}
PATCHES = ['slack_schedule_cleanup.patch', 'transport_cleanup.patch']

def run(args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True, check=True)

def mask_selected_bodies(text, names):
    spans = []
    for name in names:
        p = re.compile(r'^theorem\s+' + re.escape(name) + r'\b[\s\S]*?:= by\n', re.M)
        m = p.search(text)
        if not m:
            raise ValueError(f'Cannot identify by-proof header for {name}')
        nxt = re.search(r'^\S', text[m.end():], re.M)
        end = m.end() + nxt.start() if nxt else len(text)
        spans.append((m.end(), end, name))
    masked = text
    for start, end, name in sorted(spans, reverse=True):
        masked = masked[:start] + f'  <REVIEW_BODY:{name}>\n\n' + masked[end:]
    return masked

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=Path)
    p.add_argument('--out', type=Path, default=ROOT/'data/candidate_validation.json')
    a = p.parse_args()
    repo = a.repo.resolve()
    commit = run(['git','rev-parse','HEAD'],repo).stdout.strip()
    if commit != SHA:
        raise SystemExit(f'Expected pinned commit {SHA}; got {commit}')
    rows = []
    with tempfile.TemporaryDirectory(prefix='grh-review-patches-') as temp:
        dest = Path(temp)
        for rel in TARGETS:
            target = dest / BASE / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / BASE / rel, target)
        for patch in PATCHES:
            file = ROOT/'patches'/patch
            run(['git','apply','--check',str(file)],repo)
            run(['git','apply',str(file)],dest)
        for rel,names in TARGETS.items():
            original = (repo/BASE/rel).read_bytes()
            candidate = (dest/BASE/rel).read_bytes()
            old = original.decode('utf-8'); new = candidate.decode('utf-8')
            equal = mask_selected_bodies(old,names) == mask_selected_bodies(new,names)
            if not equal:
                raise ValueError(f'Text outside selected proof bodies changed: {rel}')
            rows.append({'path':BASE+rel,'selected_proofs':names,
                'old_lines':len(old.splitlines()),'new_lines':len(new.splitlines()),
                'old_sha256':digest(original),'candidate_sha256':digest(candidate),
                'exact_text_outside_selected_proof_bodies_unchanged':equal})
    report = {'commit':commit,'status':'STATIC_CHECKS_PASSED_UNCOMPILED',
        'checks':['git apply --check on pinned checkout',
                  'applied patches to temporary four-file copy',
                  'exact text equality outside six designated by-proof bodies'],
        'not_checked':['Lean parsing','elaboration','kernel checking','axiom dependencies','performance'],
        'patches':[{'name':f,'sha256':digest((ROOT/'patches'/f).read_bytes())} for f in PATCHES],
        'files':rows,
        'physical_lines_removed':sum(r['old_lines']-r['new_lines'] for r in rows)}
    a.out.parent.mkdir(parents=True,exist_ok=True)
    a.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'files':len(rows),
          'proof_bodies':sum(len(v) for v in TARGETS.values()),
          'physical_lines_removed':report['physical_lines_removed']},indent=2))

if __name__ == '__main__':
    main()
