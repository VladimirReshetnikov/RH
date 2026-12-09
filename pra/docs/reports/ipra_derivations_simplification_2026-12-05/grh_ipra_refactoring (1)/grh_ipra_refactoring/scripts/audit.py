#!/usr/bin/env python3
"""Read-only inventory and lexical audit of a GRH snapshot or working tree.

No Lean parser is used. Counts are navigation aids, not axiom/declaration audits.
For an immutable revision, stream exact git blobs via git cat-file --batch.
"""
from __future__ import annotations
import argparse, collections as C, csv, gzip, hashlib, json, re, subprocess, sys
from pathlib import Path

PREFIX = 'pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/'
MODULE_PREFIX = 'IPRADerivations.AnalyticNumberTheory.GRH.'
REV = '03f1cb4ca1db4a18a1c9b70b7d5c26127a741011'
TOKENS = ('ipra_subst ipra_congr ipra_congr! ipra_eqSubsts ipra_transport ipra_rw ipra_rw! '
          'ipra_enter ipra_enter_only ipra_elim ipra_step ipra_qfind ipra_qfind_at ipra_qfind_upto '
          'ipra_scope ipra_wk ipra_rcases ipra_tauto ipra_ring ipra_alg ipra_le ipra_le! ipra_zle! '
          'ipra_pos ipra_sum_lin ipra_sum_cut ipra_fubini ipra_split ipra_split! '
          'allI allE allOpen impI impE wk hyp0 andE₁ andE₂ have exact simp simpa sorry admit axiom').split()
DECL = re.compile(r'^\s*(?:@\[[^\]\n]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([^\s(:{]+)', re.M)
IMPORT = re.compile(r'^\s*(?:(?:public|private|meta)\s+)?import\s+([^\n]+)', re.M)
WORD = re.compile(r"[\w'!?]+", re.UNICODE)

def strip(s):
    """Preserve newlines and positions; remove nested comments and ordinary strings.
    Heuristic: not a complete lexer for Lean raw strings, quoted identifiers,
    interpolated strings or character literals. Results are not proof evidence.
    """
    out=[]; i=0; depth=0; q=False
    while i<len(s):
        c=s[i]; t=s[i:i+2]
        if depth:
            if t=='/-': depth+=1;out.append('  ');i+=2
            elif t=='-/': depth-=1;out.append('  ');i+=2
            else: out.append('\n' if c=='\n' else ' ');i+=1
        elif q:
            if c=='\\' and i+1<len(s): out.append(' '+('\n' if s[i+1]=='\n' else ' '));i+=2
            else:
                if c=='"':q=False
                out.append('\n' if c=='\n' else ' ');i+=1
        elif t=='/-': depth=1;out.append('  ');i+=2
        elif t=='--':
            j=s.find('\n',i);j=len(s) if j==-1 else j
            out.append(' '*(j-i));i=j
        elif c=='"':q=True;out.append(' ');i+=1
        else:out.append(c);i+=1
    return ''.join(out)

def blobs(repo, rev):
    if not rev:
        for p in sorted((repo/PREFIX).rglob('*.lean')):
            yield p.relative_to(repo).as_posix(),p.read_bytes()
        return
    tree=subprocess.check_output(['git','ls-tree','-r','-l','-z',rev,'--',PREFIX],cwd=repo)
    records=[]
    for row in tree.split(b'\0'):
        if not row:continue
        meta,p=row.split(b'\t',1);mode,typ,sha,size=meta.split();path=p.decode('utf-8')
        if typ==b'blob' and path.endswith('.lean'):records.append((path,sha,int(size)))
    proc=subprocess.Popen(['git','cat-file','--batch'],cwd=repo,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    try:
        for path,sha,size in records:
            proc.stdin.write(sha+b'\n');proc.stdin.flush()
            hdr=proc.stdout.readline().split()
            if len(hdr)!=3 or hdr[1]!=b'blob' or int(hdr[2])!=size:raise RuntimeError((path,hdr,size))
            raw=proc.stdout.read(size)
            if len(raw)!=size or proc.stdout.read(1)!=b'\n':raise RuntimeError('short git blob')
            yield path,raw
    finally:
        proc.stdin.close();proc.stdout.close();proc.wait()
        if proc.returncode:raise RuntimeError(f'git cat-file failed: {proc.returncode}')

def write_csv(path, rows):
    if not rows: return
    with path.open('w',newline='',encoding='utf-8') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

def analyze(repo, out, rev):
    out.mkdir(parents=True,exist_ok=True);rows=[];edges=[];decls=[];fam=C.defaultdict(C.Counter);sha_all=hashlib.sha256()
    gz_all=gzip.GzipFile(filename='',mode='wb',fileobj=(gfile:=(out/'source_stream.gz').open('wb')),mtime=0,compresslevel=9)
    try:
        for path,b in blobs(repo,rev):
            rel=path[len(PREFIX):];family=rel.split('/')[0];s=b.decode('utf-8');t=strip(s)
            tokens=C.Counter(WORD.findall(t));names=list(DECL.finditer(t));module=MODULE_PREFIX+rel[:-5].replace('/','.')
            imports=[x for m in IMPORT.finditer(t) for x in m[1].split()]
            row=dict(path=rel,family=family,blob_sha=hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),
                     bytes=len(b),gzip_bytes=len(gzip.compress(b,compresslevel=9,mtime=0)),
                     physical_lines=len(s.splitlines()),nonblank_code_lines=sum(bool(x.strip()) for x in t.splitlines()),
                     declarations_heuristic=len(names),manual_subst_names=sum(m[1].startswith('subst_') for m in names),
                     shift_names=sum(bool(re.search(r'^(shift_|.*_sh_)',m[1])) for m in names),imports=len(imports),
                     internal_imports=sum(x.startswith(MODULE_PREFIX) for x in imports),
                     **{k:tokens[k] for k in TOKENS})
            rows.append(row)
            for k,v in row.items():
                if isinstance(v,int):fam[family][k]+=v
            fam[family]['lean_files']+=1
            for imp in imports:edges.append(dict(module=module,imports=imp,internal=imp.startswith(MODULE_PREFIX)))
            for i,m in enumerate(names):
                line=t.count('\n',0,m.start())+1
                end=t.count('\n',0,names[i+1].start()) if i+1<len(names) else len(t.splitlines())
                decls.append(dict(path=rel,line=line,name=m[1],span_lines_heuristic=max(1,end-line+1)))
            # Prefix each byte stream by its path + length, so boundaries are unambiguous.
            data=path.encode('utf-8')+b'\0'+str(len(b)).encode()+b'\0'+b
            gz_all.write(data);sha_all.update(data)
    finally:gz_all.close();gfile.close()
    if not rows:raise SystemExit('No .lean files found: wrong repository or revision')
    modules={MODULE_PREFIX+r['path'][:-5].replace('/','.') for r in rows}
    dag={m:set() for m in modules};fanin=C.Counter()
    for e in edges:
        if e['imports'] in modules:
            if e['imports'] not in dag[e['module']]:fanin[e['imports']]+=1
            dag[e['module']].add(e['imports'])
    # Edges point to prerequisites. Kahn: process leaves first.
    pending={m:len(v) for m,v in dag.items()};reverse=C.defaultdict(set)
    for m,ds in dag.items():
        for d in ds:reverse[d].add(m)
    q=C.deque(sorted(m for m,x in pending.items() if not x));depth={m:1 for m in q};seen=0
    while q:
        x=q.popleft();seen+=1
        for m in sorted(reverse[x]):
            depth[m]=max(depth.get(m,1),depth[x]+1);pending[m]-=1
            if pending[m]==0:q.append(m)
    for r in rows:
        m=MODULE_PREFIX+r['path'][:-5].replace('/','.');r['internal_fanin']=fanin[m];r['internal_depth']=depth.get(m,'') if pending[m]==0 else ''
    write_csv(out/'files.csv',rows);write_csv(out/'imports.csv',edges);write_csv(out/'declarations_heuristic.csv',decls)
    write_csv(out/'families.csv',[dict(family=k,**dict(v)) for k,v in sorted(fam.items())])
    summary={'revision':rev or 'working tree','files':len(rows),'bytes':sum(r['bytes'] for r in rows),
             'physical_lines':sum(r['physical_lines'] for r in rows),'code_nonblank_lines':sum(r['nonblank_code_lines'] for r in rows),
             'gzip_per_file_sum':sum(r['gzip_bytes'] for r in rows),'gzip_framed_stream_bytes':(out/'source_stream.gz').stat().st_size,
             'source_stream_sha256':sha_all.hexdigest(),'resolved_internal_edges':sum(len(v) for v in dag.values()),
             'acyclic_resolved_internal_graph':seen==len(dag),'max_internal_depth':max(depth.values()) if seen==len(dag) else None,
             'caveat':'Lexical audit only. Not a Lean build, declaration inventory, or axiom audit.'}
    (out/'source_stream.gz').unlink() # Size only; do not export repository sources.
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n',encoding='utf-8');print(json.dumps(summary,indent=2))

def selftest():
    s='def a := 0 -- sorry\n/- outer /- inner -/ axiom -/\ntheorem b : True := by\n  exact True.intro\n"sorry"\n'
    t=strip(s);assert len(t)==len(s) and t.count('\n')==s.count('\n')
    assert 'sorry' not in t and 'axiom' not in t and 'theorem b' in t
    assert [m[1] for m in DECL.finditer(t)]==['a','b']
    print('Lexer smoke test passed (not a Lean parser).')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('repo',type=Path,nargs='?');p.add_argument('--out',type=Path,default=Path('audit-output'));p.add_argument('--rev',default=REV);p.add_argument('--working-tree',action='store_true');p.add_argument('--self-test',action='store_true');a=p.parse_args()
    if a.self_test:selftest()
    elif a.repo is None:p.error('supply repo or --self-test')
    else:analyze(a.repo.resolve(),a.out.resolve(),None if a.working_tree else a.rev)
