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


def read_at(root: Path, rev: str | None, rel: str, cache: dict[tuple[str | None, str], str | None]) -> str | None:
    key = (rev, rel)
    if key not in cache:
        if rev is None:
            target = root / rel
            cache[key] = target.read_text(encoding="utf-8", errors="ignore") if target.is_file() else None
        else:
            res = subprocess.run(["git", "-C", str(root), "cat-file", "-p", f"{rev}:{rel}"],
                                 capture_output=True)
            cache[key] = res.stdout.decode("utf-8", errors="ignore") if res.returncode == 0 else None
    return cache[key]


def exists_at(root: Path, rev: str | None, rel: str) -> bool:
    if rev is None:
        return (root / rel).exists()
    res = subprocess.run(["git", "-C", str(root), "cat-file", "-e", f"{rev}:{rel}"],
                         capture_output=True)
    return res.returncode == 0


def occurs_in_text(text: str | None, name: str):
    """None if the file is missing; otherwise whether `name` occurs in it as an identifier."""
    if text is None:
        return None
    return re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text) is not None


def unescape(url: str) -> str:
    return url.replace("\\#", "#").replace("\\%", "%").replace("\\_", "_").replace("\\&", "&")


def main() -> int:
    if not 2 <= len(sys.argv) <= 4:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    rh_pin_override = None
    if len(sys.argv) == 4 and sys.argv[2] == "--pin":
        rh_pin_override = sys.argv[3]
    lib_rel = "pra/Derivations/Lean/IPRADerivations"
    lib = root / lib_rel
    here = Path(__file__).resolve().parent.parent
    report = (here / "report.tex").read_text(encoding="utf-8")
    pins = dict(re.findall(r"\\newcommand\{\\(PlanPin[AB])\}\{([0-9a-f]{40})\}", report))
    m_add = re.search(r"\\newcommand\{\\AddendumPin\}\{([0-9a-f]{40})\}", report)
    addendum_pin = m_add.group(1) if m_add else None
    file_groups = [
        (here / "sections" / "addendum.tex", addendum_pin),
    ] + [(f, rh_pin_override) for f in sorted((here / "sections").glob("rh_*.tex"))]
    cache: dict[tuple[str | None, str], str | None] = {}
    problems = []
    checked = 0
    plain = 0
    by_stem_work: dict[str, list[str]] = {}
    for path in lib.rglob("*.lean"):
        by_stem_work.setdefault(path.stem, []).append(path.relative_to(root).as_posix())
    by_stem_by_rev: dict[str | None, dict[str, list[str]]] = {None: by_stem_work}

    def get_by_stem(rev: str | None) -> dict[str, list[str]]:
        if rev not in by_stem_by_rev:
            ls = subprocess.run(["git", "-C", str(root), "ls-tree", "-r", "--name-only", rev, lib_rel],
                                capture_output=True, text=True)
            mapping: dict[str, list[str]] = {}
            for line in ls.stdout.splitlines():
                if line.endswith(".lean"):
                    mapping.setdefault(Path(line).stem, []).append(line)
            by_stem_by_rev[rev] = mapping
        return by_stem_by_rev[rev]

    fixed = set()
    for f, rev in file_groups:
        tex = f.read_text(encoding="utf-8")
        for module, decl in re.findall(r"\\adecl\{([^}]*)\}\{([^}]*)\}", tex):
            checked += 1
            rel = f"{lib_rel}/AnalyticNumberTheory/GRH/Completion/{module}.lean"
            found = occurs_in_text(read_at(root, rev, rel, cache), decl.split(".")[-1])
            if found is not True:
                problems.append(f"{f.name}: \\adecl{{{module}}}{{{decl}}}: " + ("no such file" if found is None else "name not in the file"))
        for path, display in re.findall(r"\\amod\{([^}]*)\}\{([^}]*)\}", tex):
            checked += 1
            rel = f"{lib_rel}/{path}.lean"
            if "." in display or "_" in display:
                found = occurs_in_text(read_at(root, rev, rel, cache), display.split(".")[-1])
            else:
                found = True if exists_at(root, rev, rel) else None
            if found is not True:
                problems.append(f"{f.name}: \\amod{{{path}}}{{{display}}}: " + ("no such file" if found is None else "name not in the file"))
        for path, first, last in re.findall(r"\\asrc\{([^}]*)\}\{(\d+)\}\{(\d+)\}", tex):
            checked += 1
            content = read_at(root, rev, path, cache)
            if content is None:
                problems.append(f"{f.name}: \\asrc{{{path}}}: no such file")
                continue
            lines = len(content.splitlines())
            if int(last) > lines or int(first) > int(last):
                problems.append(f"{f.name}: \\asrc{{{path}}}{{{first}}}{{{last}}}: the file has {lines} lines")
        for url in sorted(set(re.findall(r"\\href\{\\AmendURL/([^}]*)\}", tex))):
            checked += 1
            path = unescape(url).split("#")[0]
            if not exists_at(root, rev, path):
                label = rev[:9] if rev else "working tree"
                problems.append(f"{f.name}: \\href{{\\AmendURL/{path}}}: not in {label}")
        for rrev, rest in re.findall(r"\\href\{\\github/(?:blob|tree)/(\\PlanPin[AB]|[0-9a-f]{7,40})/([^}]*)\}", tex):
            rest = unescape(rest)
            path, _, anchor = rest.partition("#")
            line = re.match(r"L(\d+)", anchor)
            fixed.add((pins.get(rrev[1:], rrev), path, int(line.group(1)) if line else 0))
        for chapter, line in re.findall(r"\\guide\{([^}]*)\}\{(\d+)\}", tex):
            fixed.add((pins.get("PlanPinB", ""), f"grh/docs/guide/chapters/{chapter}.tex", int(line)))
        for path, line in re.findall(r"\\bp\{([^}]*)\}\{(\d+)\}", tex):
            fixed.add((pins.get("PlanPinB", ""), f"grh/Lean/grh/src/{path}.lean", int(line)))
        by_stem = get_by_stem(rev)
        for module, decl in sorted(set(re.findall(r"\\code\{([A-Z]\w+)\.([a-z]\w*(?:\.\w+)?)\}", tex))):
            if module not in by_stem:
                continue
            plain += 1
            if not any(occurs_in_text(read_at(root, rev, p, cache), decl.split(".")[-1]) for p in by_stem[module]):
                problems.append(f"{f.name}: \\code{{{module}.{decl}}}: name not in {module}.lean")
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
    print(f"{len(file_groups)} files; {checked} links and {plain} plain Module.decl mentions checked; {len(problems)} problems")
    for line in problems:
        print("  " + line)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
