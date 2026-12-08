#!/usr/bin/env bash
# Rebuild report.pdf locally with XeLaTeX (no shell escape).
set -euo pipefail
REPORT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd -- "$REPORT_DIR"

python3 scripts/build_plan_artifacts.py
if [[ $# -gt 0 ]]; then
  python3 scripts/check_source_anchors.py --repo "$1"
  python3 scripts/check_completion_refs.py "$1"
fi

xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode report.tex
xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode report.tex
printf 'Built report.pdf. Source and arithmetic checks do not constitute Lean verification.\n'
