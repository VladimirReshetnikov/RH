#!/usr/bin/env python3
r"""List names cited in GRH-CLAIMS.md that occur in no Lean source.

Usage: ledger_names.py /path/to/RH

The ledger cites declarations in backticks, for example `rate_order` or
`SpreadWeightLogNear.far_cutoff_guards`. When a theorem is renamed, moved or removed, the citation
stays behind. The script collects every backticked identifier whose last component contains an
underscore and has at least five characters, and reports those whose last component occurs as an
identifier in no .lean file of IPRADerivations, ConciseIPRA or the reference project under
grh/Lean/grh/src.

It is a text scan. A name that still exists somewhere, but no longer in the module the ledger
attributes it to, is not reported; names without an underscore are not checked; and a backticked
word that is not a Lean name (a directory, a script) is reported although nothing is wrong. Read
each line of the output before changing the ledger. Exit status is always 0.
"""
from pathlib import Path
import collections
import re
import sys

WORD = re.compile(r"[A-Za-z][\w']*_[\w']+")
CITED = re.compile(r"`([A-Za-z][\w.']*_[\w.']*)`")


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    ledger = root / "pra" / "Derivations" / "GRH-CLAIMS.md"
    sources = [root / "pra" / "Derivations" / "Lean" / "IPRADerivations",
               root / "pra" / "ConciseIPRA" / "Lean",
               root / "grh" / "Lean" / "grh" / "src"]
    words = set()
    files = 0
    for base in sources:
        for path in base.rglob("*.lean"):
            files += 1
            words.update(WORD.findall(path.read_text(encoding="utf-8", errors="ignore")))
    missing = collections.defaultdict(list)
    cited = 0
    for number, line in enumerate(ledger.read_text(encoding="utf-8").split("\n"), 1):
        for token in CITED.findall(line):
            last = token.split(".")[-1].rstrip(".")
            if "_" not in last or len(last) < 5:
                continue
            cited += 1
            if last not in words:
                missing[token].append(number)
    print(f"{files} source files; {cited} cited names with an underscore; "
          f"{len(missing)} distinct names found in no source")
    for token, numbers in sorted(missing.items(), key=lambda item: item[1][0]):
        where = ", ".join(str(n) for n in numbers[:5])
        print(f"  {token}  (line {where})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
