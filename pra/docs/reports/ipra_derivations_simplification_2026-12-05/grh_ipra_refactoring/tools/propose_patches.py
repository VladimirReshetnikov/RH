#!/usr/bin/env python3
"""Generate a unified diff for the small review candidates; never write by default.

Strictly checks file SHA-1 (git blob hash) and exact unique anchors by default.
--allow-drift permits changed blobs only if every anchor still matches exactly.
Neither mode verifies Lean elaboration. No network or external dependencies.
"""
from __future__ import annotations
import argparse, difflib, hashlib, json, pathlib, sys

BASE = 'pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion/'
HERE = pathlib.Path(__file__).resolve().parent.parent

def blob_sha(raw: bytes) -> str:
    return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()

def transform(s: str, edits: list[dict]) -> str:
    for e in edits:
        count = s.count(e['before'])
        if count != e.get('count', 1):
            raise ValueError(f"{e['label']}: expected {e.get('count', 1)} anchors, found {count}")
        s = s.replace(e['before'], e['after'])
    return s

def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('repo', type=pathlib.Path, help='RH repository root')
    p.add_argument('--candidate', action='append', choices=['amounts','cutoffs','frontier'], help='repeat to select; default all')
    p.add_argument('--allow-drift', action='store_true')
    p.add_argument('--output', type=pathlib.Path, help='write unified diff (otherwise stdout)')
    args = p.parse_args()
    spec=json.loads((HERE/'artifacts/patch_specs.json').read_text())
    selected=set(args.candidate or ['amounts','cutoffs','frontier'])
    pending={}
    try:
        for candidate in spec['candidates']:
            if candidate['id'] not in selected: continue
            for entry in candidate['files']:
                name=BASE+entry['file']; path=args.repo/name
                if name not in pending:
                    raw=path.read_bytes(); sha=blob_sha(raw)
                    if sha!=entry['blob_sha'] and not args.allow_drift:
                        raise ValueError(f'{name}: blob {sha} != reviewed {entry["blob_sha"]}; inspect drift')
                    if sha!=entry['blob_sha']:
                        print(f'warning: drift for {name}: {sha}',file=sys.stderr)
                    old=raw.decode('utf-8')
                    pending[name]=(old,old)
                old,current=pending[name]
                pending[name]=(old,transform(current,entry['edits']))
        diff=''.join(''.join(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile='a/'+name,tofile='b/'+name)) for name,(old,new) in sorted(pending.items()))
        for name,(old,new) in sorted(pending.items()):
            print(f'{name}: {len(old.splitlines())} -> {len(new.splitlines())} physical lines; {len(old.encode())} -> {len(new.encode())} bytes',file=sys.stderr)
        if not diff: raise ValueError('no changes')
        if args.output: args.output.write_text(diff,encoding='utf-8')
        else: sys.stdout.write(diff)
    except (OSError, ValueError) as e:
        print(f'error: {e}',file=sys.stderr); return 2
    return 0

if __name__=='__main__': raise SystemExit(main())
