#!/usr/bin/env bash
# Rebuild this document locally. No network resource downloads are requested.
set -euo pipefail
GRH_PLAN_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
cd -- "$GRH_PLAN_DIR"
python3 scripts/build_plan_artifacts.py
python3 scripts/check_expository_arithmetic.py > evidence/expository_check_console.txt
python3 scripts/check_report_schedule.py > evidence/report_schedule_diagnostic.json
python3 scripts/check_integer_windows.py > evidence/integer_window_diagnostic.txt
if [[ $# -gt 0 ]]; then
  python3 scripts/check_source_anchors.py "$1"
fi
if command -v tectonic >/dev/null 2>&1; then
  GRH_TEX_FLAGS=(--only-cached --keep-logs)
  # Reuse locally installed Computer Modern fonts when absent from the cache.
  # These are local search paths; shell escape and network downloads stay off.
  for GRH_FONT_FAMILY in cm cmextra symbols; do
    GRH_FONT_DIR=/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/$GRH_FONT_FAMILY
    if [[ -d $GRH_FONT_DIR ]]; then
      GRH_TEX_FLAGS+=(-Z "search-path=$GRH_FONT_DIR")
    fi
  done
  tectonic "${GRH_TEX_FLAGS[@]}" report.tex
elif command -v xelatex >/dev/null 2>&1; then
  xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode report.tex
  xelatex -no-shell-escape -halt-on-error -interaction=nonstopmode report.tex
else
  printf 'Install a local TeX distribution with XeLaTeX or a provisioned Tectonic cache.\n' >&2
  exit 1
fi
printf 'Built report.pdf. Source and arithmetic checks do not constitute Lean verification.\n'
