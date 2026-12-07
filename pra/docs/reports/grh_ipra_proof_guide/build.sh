#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
if [[ $# -gt 0 ]]; then
    python3 scripts/check_source_anchors.py --repo "$(realpath -- "$1")"
fi
for pass in 1 2 3; do
    xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error report.tex > "verification/build_pass_${pass}.txt"
done
printf 'Built report.pdf. This document build does not run Lean.\n'
