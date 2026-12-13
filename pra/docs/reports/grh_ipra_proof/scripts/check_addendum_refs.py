#!/usr/bin/env python3
r"""Check the links of sections/addendum.tex against the checkout.

Usage: check_addendum_refs.py /path/to/RH

The addendum cites the library with three macros of its own:

  \adecl{Module}{decl}       a declaration in GRH/Completion/Module.lean
  \amod{path}{display}       a module under IPRADerivations/, shown as `display`
  \asrc{repo path}{a}{b}     lines a to b of a file of the repository

For \adecl the script checks that the file exists and that the last component of `decl` occurs in
it as an identifier. For \amod it checks that the file exists and, when `display` names a
declaration (it contains a dot or an underscore), that its last component occurs in the file. For
\asrc it checks that the file exists and has at least b lines. It also checks plain
\code{Module.decl} mentions whose Module is the name of a file in the library.

This is read-only and a text scan. It does not check that a line range still shows the intended
lines, and it runs against the working tree, so run it at the commit the addendum is pinned to.
Exit status 1 if a link has a problem.
"""
from pathlib import Path
import re
import sys


def occurs(path: Path, name: str):
    """None if the file is missing; otherwise whether `name` occurs in it as an identifier."""
    if not path.is_file():
        return None
    text = path.read_text(encoding="utf-8", errors="ignore")
    return re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text) is not None


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    lib = root / "pra" / "Derivations" / "Lean" / "IPRADerivations"
    tex = (Path(__file__).resolve().parent.parent / "sections" / "addendum.tex").read_text(encoding="utf-8")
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
    print(f"{checked} links and {plain} plain Module.decl mentions checked; {len(problems)} problems")
    for line in problems:
        print("  " + line)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
