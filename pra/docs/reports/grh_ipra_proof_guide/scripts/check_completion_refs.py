#!/usr/bin/env python3
r"""Check the references to completion modules made in the report.

Usage: check_completion_refs.py /path/to/RH

The report names modules of GRH/Completion with \cmod{Module}, declarations with
\cdecl{Module}{name}, and, in generated tables, with \code{Module.name}. This script verifies that
each such module is a file of the checkout and that each such declaration occurs in it. It checks
names only: it does not compile anything and it does not check what a theorem states.
"""
from pathlib import Path
import re
import sys

REPORT = Path(__file__).resolve().parents[1]
COMPLETION = "pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/Completion"
DECL = (r"^[ \t]*(?:(?:private|protected|noncomputable)[ \t]+)*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive)[ \t]+{name}(?![\w'.])")


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1]) / COMPLETION
    modules = {p.stem: p.read_text(encoding="utf-8") for p in root.glob("*.lean")}
    if not modules:
        print(f"no completion modules under {root}")
        return 2
    sources = sorted((REPORT / "sections").glob("*.tex"))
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
        elif not re.search(DECL.replace("{name}", re.escape(name)), modules[mod], re.M):
            bad.append(f"declaration {mod}.{name}")
    referenced = mods | {m for m, _ in decls}
    print(f"{len(modules)} completion modules; {len(referenced)} referenced; "
          f"{len(decls)} declarations referenced; {len(bad)} unresolved")
    for b in bad:
        print("  unresolved:", b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
