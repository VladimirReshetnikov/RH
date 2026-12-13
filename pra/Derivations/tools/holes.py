#!/usr/bin/env python3
r"""Scan the IPRADerivations sources for constructs that would leave a statement unproved.

Usage: holes.py /path/to/RH

The axiom audit of the library is Checks/Axioms.lean, which needs a full build. This script is a
quick text check that needs none. It reads every .lean file under IPRADerivations, with comments
and string literals removed, and reports:

  sorry, sorryAx           an admitted goal
  admit                    only where it stands as a tactic; `have admit : ...` and other uses of
                           the word as a name are not reported
  axiom                    an axiom declaration
  native_decide            a proof by compiled evaluation
  unsafe, implemented_by   code outside the kernel's checking
  opaque                   an opaque declaration
  ofReduceBool, reduceBool the kernel extensions behind native_decide

It is a text scan: a construct produced by a macro is not seen, and a hit is a place to look at,
not a verdict. Exit status 1 if anything is reported.
"""
from pathlib import Path
import re
import sys

PATTERNS = {
    "sorry": r"\bsorry\b",
    "sorryAx": r"\bsorryAx\b",
    "admit (tactic)": r"(?:^|\bby\b|;|<;>|·|=>)[ \t]*admit[ \t]*(?:$|;|\)|<;>)",
    "axiom": r"^[ \t]*(?:(?:private|protected|noncomputable)[ \t]+)*axiom[ \t]+[\w.']+",
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"^[ \t]*(?:(?:private|protected)[ \t]+)*unsafe[ \t]+",
    "implemented_by": r"\bimplemented_by\b",
    "opaque": r"^[ \t]*(?:(?:private|protected|noncomputable)[ \t]+)*opaque[ \t]+[\w.']+",
    "ofReduceBool": r"\bofReduceBool\b|\breduceBool\b",
}


def strip(text: str) -> str:
    """Remove block comments, line comments and string literals, keeping line breaks."""
    text = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return re.sub(r'"(?:\\.|[^"\\\n])*"', '""', text)


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    lean = Path(sys.argv[1]) / "pra" / "Derivations" / "Lean"
    lib = lean / "IPRADerivations"
    if not lib.is_dir():
        print(f"not found: {lib}")
        return 2
    compiled = {name: re.compile(pattern, re.M) for name, pattern in PATTERNS.items()}
    hits = []
    files = 0
    for path in sorted(lib.rglob("*.lean")):
        files += 1
        text = strip(path.read_text(encoding="utf-8", errors="ignore"))
        for name, pattern in compiled.items():
            for match in pattern.finditer(text):
                line = text.count("\n", 0, match.start()) + 1
                hits.append((name, path.relative_to(lean).as_posix(), line))
    print(f"{files} files; {len(hits)} places reported")
    for name, where, line in hits[:200]:
        print(f"  {name:16s} {where}:{line}")
    return 1 if hits else 0


if __name__ == "__main__":
    raise SystemExit(main())
