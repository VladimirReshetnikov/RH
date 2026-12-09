#!/usr/bin/env python3
"""Compile the two small pilots and check the three patches without applying them.

Requires the repository's Lean 4.32.0 toolchain and its pinned dependencies.
This builds only ConciseIPRA.Deduction as a prerequisite, never GRH modules.
Usage: python3 scripts/validate_pilots.py /path/to/RH --out reproduced/pilots
"""
from __future__ import annotations
import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

PIN = '03f1cb4ca1db4a18a1c9b70b7d5c26127a741011'

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo', type=pathlib.Path)
    ap.add_argument('--out', type=pathlib.Path, default=pathlib.Path('reproduced/pilots'))
    ap.add_argument('--lake', default='lake', help='Lake executable; run with the pinned toolchain available')
    a = ap.parse_args(); repo = a.repo.resolve(); out = a.out.resolve(); out.mkdir(parents=True, exist_ok=True)
    bundle = pathlib.Path(__file__).resolve().parent.parent
    def run(cmd, log):
        result = subprocess.run(cmd, cwd=repo, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out/log).write_text(result.stdout, encoding='utf8')
        return result
    sha = subprocess.check_output(['git','rev-parse','HEAD'], cwd=repo, text=True).strip()
    if sha != PIN: ap.error('Expected '+PIN+', got '+sha)
    status = subprocess.check_output(['git','status','--porcelain','--untracked-files=no'], cwd=repo, text=True)
    if status.strip(): ap.error('Use a checkout without tracked modifications for the baseline patch checks.')
    version = run([a.lake,'env','lean','--version'],'lean_version.log')
    if version.returncode or 'version 4.32.0,' not in version.stdout:
        ap.error('The executable must be Lean 4.32.0; inspect lean_version.log.')
    build = run([a.lake,'build','ConciseIPRA.Deduction'],'deduction_build.log')
    if build.returncode:
        print('Foundation build failed; inspect deduction_build.log.', file=sys.stderr); return 1
    records=[]
    for name, log in [('GuardedChains.lean','guarded_chains_compile.log'),('SpecializeTactic.lean','specialize_compile.log')]:
        source=bundle/'proposals'/name; command=[a.lake,'env','lean',str(source)]
        r=run(command,log)
        axioms=re.findall(r'depends on axioms: (\[[^\]]*\])',r.stdout)
        records.append({'source':'proposals/'+name,'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
          'command':command,'exit_code':r.returncode,'log':log,'warnings':r.stdout.count('warning:'),
          'errors':r.stdout.count('error:'),'printed_axioms':axioms})
        print(name+': exit '+str(r.returncode))
    patches=[]
    for p in sorted((bundle/'proposals').glob('*.patch')):
        r=run(['git','apply','--check',str(p)],p.stem+'_apply_check.log')
        patches.append({'patch':'proposals/'+p.name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),
          'apply_check_exit_code':r.returncode,'lean_compiled':False})
        print(p.name+': applicability exit '+str(r.returncode))
    report={'repository_commit':sha,'lean_version':version.stdout.strip(),'pilots':records,'patches':patches,
      'full_grh_build':False,'whole_library_axiom_audit':False,'timings_or_speedups_measured':False}
    (out/'pilot_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    okay=all(r['exit_code']==0 and r['errors']==0 and r['warnings']==0 and
             r['printed_axioms'] and set(r['printed_axioms'])=={'[propext, Quot.sound]'} for r in records)
    return 0 if okay and all(p['apply_check_exit_code']==0 for p in patches) else 1

if __name__=='__main__': raise SystemExit(main())
