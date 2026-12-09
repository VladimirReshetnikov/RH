#!/usr/bin/env python3
"""Static checks for the abbreviation-only candidate. Does NOT invoke Lean.

The patch is applied only in a temporary directory. The original repository is
read-only. This checks textual bodies and token equality after expanding the
two moved abbreviations. It is not a substitute for Lean elaboration.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from source_census import mask_noncode

REL = Path('pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Evaluators/Quartic/QuarticCharacter.lean')
TARGETS = ['quart_bound', 'quart_mul0', 'quart_mul1', 'quart_mul2', 'quart_mul3']
DECL = re.compile(r'^(?:(?:private|protected|noncomputable)\s+)?(?:theorem|lemma|def|abbrev)\s+(\w+)',re.M)

def parts(s):
    code=mask_noncode(s); ds=list(DECL.finditer(code)); out={}
    for i,d in enumerate(ds):
        end=ds[i+1].start() if i+1<len(ds) else len(code)
        block=code[d.start():end].rstrip()
        # These inspected declarations have no := inside the signature.
        if ':=' in block:
            sig,body=block.split(':=',1)
            out[d.group(1)] = (sig,body.strip())
    return out

def tokens(s):
    return re.findall(r'\w+|[^\w\s]',s,flags=re.UNICODE)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repository',type=Path)
    ap.add_argument('--patch',type=Path,default=Path(__file__).resolve().parents[1]/'examples/01_quartic_formula_abbreviations.patch')
    ap.add_argument('--out',type=Path,default=Path('patch_static_checks.json'))
    a=ap.parse_args(); root=a.repository.resolve(); patch=a.patch.resolve()
    subprocess.run(['git','-C',str(root),'apply','--check',str(patch)],check=True,capture_output=True,text=True)
    before=(root/REL).read_text()
    with tempfile.TemporaryDirectory(prefix='grh_review_') as td:
        base=Path(td); (base/REL).parent.mkdir(parents=True)
        shutil.copyfile(root/REL,base/REL)
        subprocess.run(['git','apply',str(patch)],cwd=base,check=True,capture_output=True,text=True)
        after=(base/REL).read_text()
    old,new=parts(before),parts(after)
    assert set(old)==set(new), 'Declaration name set changed'
    # Extract abbreviation body only; a section marker after it has been masked.
    mul_body=old['qchMulF'][1]
    bound_body=old['qchBoundF'][1]
    assert tokens(mul_body)==tokens(new['qchMulF'][1])
    assert tokens(bound_body)==tokens(new['qchBoundF'][1])
    reports=[]
    for name in TARGETS:
        sig,body=new[name]
        abbr='qchBoundF' if name=='quart_bound' else 'qchMulF'
        params=['c0','c1','c2','c3','q','t'] if abbr=='qchBoundF' else ['c','a0','b0','a1','b1','a2','b2','a3','b3','q','t']
        prefix,args=sig.rsplit(abbr,1)
        actual=args.split()
        assert len(actual)==len(params), (name,actual)
        subst=dict(zip(params,actual))
        rhs=bound_body if abbr=='qchBoundF' else mul_body
        expanded=re.sub(r'\b(?:'+ '|'.join(params) +r')\b',lambda m:subst[m.group()],rhs)
        assert tokens(prefix+expanded)==tokens(old[name][0]), 'Expanded signature differs: '+name
        assert body==old[name][1], 'Proof body differs: '+name
        reports.append(dict(name=name,expanded_signature_tokens_equal=True,proof_body_equal_after_comment_masking=True))
    report=dict(status='PASS_STATIC_ONLY',lean_compiled=False,
                git_apply_check=True,declaration_name_set_preserved=True,
                moved_abbreviation_tokens_equal=True,
                before_lines=len(before.splitlines()),after_lines=len(after.splitlines()),
                line_reduction=len(before.splitlines())-len(after.splitlines()),
                before_sha256=hashlib.sha256(before.encode()).hexdigest(),
                after_sha256=hashlib.sha256(after.encode()).hexdigest(),targets=reports,
                limitations='Token expansion and body comparisons do not prove Lean elaboration, axiom parity, or unchanged elaborated constants. Compile on Lean 4.32.0 before adopting.')
    a.out.parent.mkdir(parents=True,exist_ok=True)
    a.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__': main()
