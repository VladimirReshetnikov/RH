#!/usr/bin/env python3
"""Verify all inline source references (\\src{file}{a}{b}) and record cited excerpt hashes."""
import argparse
import csv
import hashlib
import json
import re
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--repo", required=True, type=Path)
parser.add_argument("--report", type=Path, default=Path(__file__).resolve().parents[1])
args = parser.parse_args()

root = args.report.resolve()
repo = args.repo.resolve()
pin = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

rows = []
errors = []
for path in sorted((root / "sections").glob("*.tex")):
    text = path.read_text(encoding="utf-8")
    for m in re.finditer(r"\\src\{([^}]+)\}\{(\d+)\}\{(\d+)\}", text):
        source, a, b = m.group(1), int(m.group(2)), int(m.group(3))
        p = repo / source
        report_line = text.count("\n", 0, m.start()) + 1
        if not p.is_file():
            errors.append(f"{path.name}:{report_line}: missing {source}")
            continue
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        if not 1 <= a <= b <= len(lines):
            errors.append(f"{path.name}:{report_line}: invalid {source}:{a}-{b} (length {len(lines)})")
            continue
        excerpt = "\n".join(lines[a - 1 : b]) + "\n"
        rows.append(
            dict(
                report_file=path.relative_to(root).as_posix(),
                report_line=report_line,
                source=source,
                start=a,
                end=b,
                excerpt_sha256=hashlib.sha256(excerpt.encode()).hexdigest(),
                source_url=f"https://github.com/VladimirReshetnikov/RH/blob/{pin}/{source}#L{a}-L{b}",
            )
        )
    controls = [c for c in text if ord(c) < 32 and c not in "\n\t\r"]
    if controls:
        errors.append(f"{path.name}: nonprinting control characters {set(map(ord, controls))}")

(root / "artifacts").mkdir(exist_ok=True)
with (root / "artifacts/source_citations.csv").open("w", newline="", encoding="utf-8") as f:
    writer = csv.DictWriter(
        f, fieldnames=["report_file", "report_line", "source", "start", "end", "excerpt_sha256", "source_url"]
    )
    writer.writeheader()
    writer.writerows(rows)

summary = {
    "pin": pin,
    "citations": len(rows),
    "distinct_source_files": len({r["source"] for r in rows}),
    "errors": errors,
    "scope": "All explicit \\src citations in sections/*.tex; path/range/hash validation.",
}
(root / "artifacts/source_anchor_check.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print(json.dumps(summary, indent=2))
raise SystemExit(bool(errors))
