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
parser.add_argument("--pin", help="Git revision to check against (defaults to \\RepoPin in report.tex)")
parser.add_argument("--worktree", action="store_true", help="Read files from the live working tree instead of git --pin")
args = parser.parse_args()

root = args.report.resolve()
repo = args.repo.resolve()
if args.pin:
    pin = args.pin
elif args.worktree:
    pin = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
else:
    report_tex = (root / "report.tex").read_text(encoding="utf-8")
    m = re.search(r"\\newcommand\{\\RepoPin\}\{([0-9a-f]{40})\}", report_tex)
    if not m:
        raise SystemExit("Could not find \\RepoPin in report.tex")
    pin = m.group(1)

rows = []
errors = []
for path in sorted((root / "sections").glob("*.tex")):
    text = path.read_text(encoding="utf-8")
    for m in re.finditer(r"\\src\{([^}]+)\}\{(\d+)\}\{(\d+)\}", text):
        source, a, b = m.group(1), int(m.group(2)), int(m.group(3))
        report_line = text.count("\n", 0, m.start()) + 1
        if args.worktree:
            p = repo / source
            if not p.is_file():
                errors.append(f"{path.name}:{report_line}: missing {source}")
                continue
            lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        else:
            res = subprocess.run(
                ["git", "-C", str(repo), "cat-file", "-p", f"{pin}:{source}"],
                capture_output=True,
                text=True,
                errors="replace",
            )
            if res.returncode != 0:
                errors.append(f"{path.name}:{report_line}: missing {source} at {pin[:12]}")
                continue
            lines = res.stdout.splitlines()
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

summary = {
    "pin": pin,
    "citations": len(rows),
    "distinct_source_files": len({r["source"] for r in rows}),
    "errors": errors,
    "scope": "All explicit \\src citations in sections/*.tex; path/range/hash validation.",
}
if not errors:
    (root / "artifacts").mkdir(exist_ok=True)
    with (root / "artifacts/source_citations.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(
            f, fieldnames=["report_file", "report_line", "source", "start", "end", "excerpt_sha256", "source_url"]
        )
        writer.writeheader()
        writer.writerows(rows)
    (root / "artifacts/source_anchor_check.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
print(json.dumps(summary, indent=2))
raise SystemExit(bool(errors))
