#!/usr/bin/env python3
r"""Check the references to completion modules made in the report.

Usage: check_completion_refs.py /path/to/RH

The report names modules of GRH/Completion with \cmod{Module}, declarations with
\cdecl{Module}{name}, and, in generated tables, with \code{Module.name}. This script verifies that
each such module is a file of the checkout and that each such declaration occurs in it.
"""
from pathlib import Path
import re
import subprocess
import sys

REPORT = Path(__file__).resolve().parents[1]
COMPLETION = "pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion"
DECL = (
    r"^[ \t]*(?:(?:private|protected|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive)[ \t]+{name}(?![\w'.])"
)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    repo = Path(sys.argv[1])
    report_tex = (REPORT / "report.tex").read_text(encoding="utf-8")
    m = re.search(r"\\newcommand\{\\RepoPin\}\{([0-9a-f]{40})\}", report_tex)
    if not m:
        print("Could not find \\RepoPin in report.tex")
        return 2
    pin = m.group(1)
    ls = subprocess.run(
        ["git", "-C", str(repo), "ls-tree", "--name-only", f"{pin}:{COMPLETION}"],
        capture_output=True,
        text=True,
    )
    if ls.returncode != 0:
        print(f"no completion modules under {pin}:{COMPLETION}")
        return 2
    names = [n for n in ls.stdout.splitlines() if n.endswith(".lean")]
    modules: dict[str, str | None] = {n[:-5]: None for n in names}

    def read_module(stem: str) -> str:
        text = modules[stem]
        if text is None:
            blob = subprocess.run(
                ["git", "-C", str(repo), "cat-file", "-p", f"{pin}:{COMPLETION}/{stem}.lean"],
                capture_output=True,
                text=True,
                errors="replace",
            )
            text = blob.stdout if blob.returncode == 0 else ""
            modules[stem] = text
        return text

    sources = [
        p for p in sorted((REPORT / "sections").glob("*.tex"))
        if p.name != "addendum.tex" and not p.name.startswith("rh_")
    ]
    sources += sorted((REPORT / "generated").glob("*.tex")) if (REPORT / "generated").is_dir() else []
    sources.append(REPORT / "report.tex")
    mods, decls = set(), set()
    for tex in sources:
        text = tex.read_text(encoding="utf-8")
        mods.update(re.findall(r"\\cmod\{([A-Za-z0-9]+)\}", text))
        decls.update(re.findall(r"\\cdecl\{([A-Za-z0-9]+)\}\{([A-Za-z0-9_'.]+)\}", text))
        for mod, name in re.findall(r"\\code\{([A-Z][A-Za-z0-9]+)\.([A-Za-z0-9_']+)\}", text):
            if mod in modules and name != "lean":
                decls.add((mod, name))
    bad = [f"module {m}" for m in sorted(mods) if m not in modules]
    for mod, name in sorted(decls):
        if mod not in modules:
            bad.append(f"module {mod} (for {name})")
        elif not re.search(DECL.replace("{name}", re.escape(name)), read_module(mod), re.M):
            bad.append(f"declaration {mod}.{name}")
    referenced = mods | {m for m, _ in decls}
    print(
        f"{len(modules)} completion modules at {pin[:9]}; {len(referenced)} referenced; "
        f"{len(decls)} declarations referenced; {len(bad)} unresolved"
    )
    for b in bad:
        print("  unresolved:", b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
