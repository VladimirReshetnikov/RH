#!/usr/bin/env python3
"""Build report.pdf with XeLaTeX; keep intermediate files in build/.

Run from anywhere: python3 scripts/build_pdf.py
Requires a TeX distribution with fontspec, unicode-math, Latin Modern fonts,
TikZ, fvextra, microtype, hyperref, bookmark, xurl and the other standard
packages named in report.tex; also the DejaVu Sans Mono system font.
"""
from pathlib import Path
import os, shutil, subprocess, sys

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / 'build'
BUILD.mkdir(exist_ok=True)
env = os.environ.copy()

def run(command, log):
    with log.open('w', encoding='utf-8') as handle:
        proc = subprocess.run(command, cwd=ROOT, env=env, stdout=handle, stderr=subprocess.STDOUT)
    if proc.returncode:
        print(log.read_text(errors='replace')[-10000:], file=sys.stderr)
        raise SystemExit(f'Build failed; inspect {log}')

if not shutil.which('xelatex') or not shutil.which('kpsewhich'):
    raise SystemExit('Install XeLaTeX and the required packages before running this script.')

# Some minimal container images contain TeX files but no ls-R database.
# Override only this child-process environment; do not alter the host installation.
probe = subprocess.run(['kpsewhich', 'article.cls'], env=env, capture_output=True)
if probe.returncode and Path('/usr/share/texlive/texmf-dist/tex/latex/base/article.cls').exists():
    roots = [str(p) for p in [Path('/usr/share/texmf'), Path('/usr/share/texlive/texmf-dist')] if p.exists()]
    env['TEXMF'] = '{' + ','.join(roots) + '}'

fmt = subprocess.run(['kpsewhich', 'xelatex.fmt'], env=env, capture_output=True)
if fmt.returncode:
    if not shutil.which('xetex'):
        raise SystemExit('No xelatex format or xetex executable is available.')
    fmtpath = BUILD/'xelatex.fmt'
    if not fmtpath.exists():
        run(['xetex','-ini','-etex','-interaction=nonstopmode','-halt-on-error',
             '-output-directory='+str(BUILD),'-jobname=xelatex','xelatex.ini'],BUILD/'format-build.txt')
    command = ['xetex','-fmt='+str(fmtpath)]
else:
    command = ['xelatex']

for i in range(1,4):
    run(command+['-interaction=nonstopmode','-halt-on-error','-file-line-error',
                 '-output-directory='+str(BUILD),'report.tex'], BUILD/f'pass-{i}.txt')
shutil.copy2(BUILD/'report.pdf', ROOT/'report.pdf')
print(ROOT/'report.pdf')
