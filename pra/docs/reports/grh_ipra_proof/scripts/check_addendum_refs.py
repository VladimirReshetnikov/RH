#!/usr/bin/env python3
r"""Check the links of the post-pin sections against the checkout.

Usage: check_addendum_refs.py /path/to/RH

The sections written after the pin of the body are sections/addendum.tex and sections/rh_*.tex.
They cite the library and the repository with these macros:

  \adecl{Module}{decl}             a declaration in GRH/Completion/Module.lean
  \amod{path}{display}             a module under IPRADerivations/, shown as `display`
  \asrc{repo path}{a}{b}           lines a to b of a file of the repository
  \href{\AmendURL/repo path}{..}   a file of the repository at the pin of these sections
  \href{\github/blob/REV/path#La}  a file at a fixed revision REV (a hash, \PlanPinA or \PlanPinB)
  \guide{chapter}{line}{..}        grh/docs/guide/chapters/<chapter>.tex at \PlanPinB
  \bp{path}{line}{..}              grh/Lean/grh/src/<path>.lean at \PlanPinB

For \adecl the script checks that the file exists and that the last component of `decl` occurs in
it as an identifier. For \amod it checks that the file exists and, when `display` names a
declaration (it contains a dot or an underscore), that its last component occurs in the file. For
\asrc it checks that the file exists and has at least b lines. It also checks plain
\code{Module.decl} mentions whose Module is the name of a file in the library. For a link through
\AmendURL it checks that the file or directory exists in the working tree. For a link to a fixed
revision it asks git whether that revision has the path and, when a line is given, whether the
file has that many lines there.

This is read-only and a text scan. It does not check that a line range still shows the intended
lines, and for everything but the fixed revisions it runs against the working tree, so run it at
the commit these sections are pinned to. Exit status 1 if a link has a problem.
"""
from pathlib import Path
import re
import subprocess
import sys


def occurs(path: Path, name: str):
    """None if the file is missing; otherwise whether `name` occurs in it as an identifier."""
    if not path.is_file():
        return None
    text = path.read_text(encoding="utf-8", errors="ignore")
    return re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text) is not None


def unescape(url: str) -> str:
    return url.replace("\\#", "#").replace("\\%", "%").replace("\\_", "_").replace("\\&", "&")


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    lib = root / "pra" / "Derivations" / "Lean" / "IPRADerivations"
    here = Path(__file__).resolve().parent.parent
    files = [here / "sections" / "addendum.tex"] + sorted((here / "sections").glob("rh_*.tex"))
    tex = "\n".join(f.read_text(encoding="utf-8") for f in files)
    report = (here / "report.tex").read_text(encoding="utf-8")
    pins = dict(re.findall(r"\\newcommand\{\\(PlanPin[AB])\}\{([0-9a-f]{40})\}", report))
    problems = []
    checked = 0
    for module, decl in re.findall(r"\\adecl\{([^}]*)\}\{([^}]*)\}", tex):
        checked += 1
        found = occurs(lib / "AnalyticNumberTheory" / "GRH" / "Completion" / (module + ".lean"),
                       decl.split(".")[-1])
        if found is not True:
            problems.append(f"\\adecl{{{module}}}{{{decl}}}: " + ("no such file" if found is None else "name not in the file"))
    for path, display in re.findall(r"\\amod\{([^}]*)\}\{([^}]*)\}", tex):
        checked += 1
        target = lib / (path + ".lean")
        if "." in display or "_" in display:
            found = occurs(target, display.split(".")[-1])
        else:
            found = True if target.is_file() else None
        if found is not True:
            problems.append(f"\\amod{{{path}}}{{{display}}}: " + ("no such file" if found is None else "name not in the file"))
    for path, first, last in re.findall(r"\\asrc\{([^}]*)\}\{(\d+)\}\{(\d+)\}", tex):
        checked += 1
        target = root / path
        if not target.is_file():
            problems.append(f"\\asrc{{{path}}}: no such file")
            continue
        with target.open(encoding="utf-8", errors="ignore") as handle:
            lines = sum(1 for _ in handle)
        if int(last) > lines or int(first) > int(last):
            problems.append(f"\\asrc{{{path}}}{{{first}}}{{{last}}}: the file has {lines} lines")
    for url in sorted(set(re.findall(r"\\href\{\\AmendURL/([^}]*)\}", tex))):
        checked += 1
        path = unescape(url).split("#")[0]
        if not (root / path).exists():
            problems.append(f"\\href{{\\AmendURL/{path}}}: not in the working tree")
    fixed = set()
    for rev, rest in re.findall(r"\\href\{\\github/(?:blob|tree)/(\\PlanPin[AB]|[0-9a-f]{7,40})/([^}]*)\}", tex):
        rest = unescape(rest)
        path, _, anchor = rest.partition("#")
        line = re.match(r"L(\d+)", anchor)
        fixed.add((pins.get(rev[1:], rev), path, int(line.group(1)) if line else 0))
    for chapter, line in re.findall(r"\\guide\{([^}]*)\}\{(\d+)\}", tex):
        fixed.add((pins.get("PlanPinB", ""), f"grh/docs/guide/chapters/{chapter}.tex", int(line)))
    for path, line in re.findall(r"\\bp\{([^}]*)\}\{(\d+)\}", tex):
        fixed.add((pins.get("PlanPinB", ""), f"grh/Lean/grh/src/{path}.lean", int(line)))
    sizes = {}
    for rev, path, line in sorted(fixed):
        checked += 1
        key = (rev, path)
        if key not in sizes:
            kind = subprocess.run(["git", "-C", str(root), "cat-file", "-t", f"{rev}:{path}"],
                                  capture_output=True, text=True)
            if kind.returncode != 0:
                sizes[key] = None
            elif kind.stdout.strip() != "blob":
                sizes[key] = 10 ** 9
            else:
                blob = subprocess.run(["git", "-C", str(root), "cat-file", "-p", f"{rev}:{path}"],
                                      capture_output=True)
                sizes[key] = blob.stdout.count(b"\n") + 1
        if sizes[key] is None:
            problems.append(f"{rev[:12]}:{path}: no such path at that revision")
        elif line > sizes[key]:
            problems.append(f"{rev[:12]}:{path}#L{line}: the file has {sizes[key]} lines there")
    by_stem = {}
    for path in lib.rglob("*.lean"):
        by_stem.setdefault(path.stem, []).append(path)
    plain = 0
    for module, decl in sorted(set(re.findall(r"\\code\{([A-Z]\w+)\.([a-z]\w*(?:\.\w+)?)\}", tex))):
        if module not in by_stem:
            continue
        plain += 1
        if not any(occurs(path, decl.split(".")[-1]) for path in by_stem[module]):
            problems.append(f"\\code{{{module}.{decl}}}: name not in {module}.lean")
    print(f"{len(files)} files; {checked} links and {plain} plain Module.decl mentions checked; {len(problems)} problems")
    for line in problems:
        print("  " + line)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
