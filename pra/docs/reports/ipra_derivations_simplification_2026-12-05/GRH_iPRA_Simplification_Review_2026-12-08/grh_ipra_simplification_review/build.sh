#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
# Standard XeLaTeX installation with Latin Modern Roman and DejaVu fonts.
for pass in 1 2 3; do
  xelatex -interaction=nonstopmode -halt-on-error report.tex
done
