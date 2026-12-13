#!/usr/bin/env python3
r"""List predicates that theorems assume and that no theorem concludes.

Usage: open_predicates.py /path/to/RH [N]

Scans the theorem statements of GRH/Completion and of the OrdinaryInvolution endpoint modules. For each
theorem it reads the heads of the judgements `Γ ⊢[PRAAx] head ...` among the hypotheses (binders and
premises before an arrow) and the head of the conclusion and of each conjunct of the conclusion. It
prints the names that are defined in the scanned files, occur as a hypothesis head in at least five
theorems of at least three files, and never occur as a conclusion head. The first N rows are printed
(default 60): number of theorems, number of files, name, defining modules.

This is a text scan. A predicate concluded under another name, through a structure field, or only
inside a proof is still listed; a conclusion hidden behind a definition is not seen. Comments and
docstrings are removed first.
"""
from pathlib import Path
import collections
import re
import sys

GRH = "pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH"
JUDGEMENT = re.compile(r"⊢\[PRAAx\]\s*\(?\s*([A-Za-z_][\w.']*)")
THEOREM = re.compile(r"^(?:private\s+|protected\s+)?theorem\s+(\S+)", re.M)
DEFINITION = re.compile(r"^(?:private\s+)?(?:def|abbrev)\s+([\w.']+)", re.M)


def statement(body: str) -> str:
    """The statement of a theorem: the text before the first top-level `:=` that is not a `let`."""
    depth = 0
    for i in range(len(body) - 1):
        ch = body[i]
        if ch in "([{⟨":
            depth += 1
        elif ch in ")]}⟩":
            depth -= 1
        elif depth <= 0 and ch == ":" and body[i + 1] == "=":
            line = body[body.rfind("\n", 0, i) + 1:i]
            if not re.match(r"^\s*let\s+[^:]*$", line):
                return body[:i]
        elif depth <= 0 and ch == "|" and body[body.rfind("\n", 0, i) + 1:i].strip() == "":
            return body[:i]
    return body


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    files = sorted((root / GRH / "Completion").glob("*.lean"))
    files += sorted((root / GRH / "Primes" / "Progressions").glob("OrdinaryInvolution*.lean"))
    assumed = collections.Counter()
    concluded = collections.Counter()
    where = collections.defaultdict(set)
    defined = collections.defaultdict(set)
    for path in files:
        text = path.read_text(encoding="utf-8", errors="ignore")
        text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
        text = re.sub(r"--[^\n]*", " ", text)
        for m in DEFINITION.finditer(text):
            defined[m.group(1)].add(path.stem)
        starts = list(THEOREM.finditer(text))
        for k, m in enumerate(starts):
            end = starts[k + 1].start() if k + 1 < len(starts) else len(text)
            st = statement(text[m.end():end])
            depth = 0
            split = -1
            for i, ch in enumerate(st):
                if ch in "([{⟨":
                    depth += 1
                elif ch in ")]}⟩":
                    depth -= 1
                elif ch == ":" and depth == 0 and st[i + 1:i + 2] != "=":
                    split = i
                    break
            if split < 0:
                continue
            binders, typ = st[:split], st[split + 1:]
            parts = typ.split("→")
            for part in parts[:-1]:
                for name in JUDGEMENT.findall(part)[:1]:
                    assumed[name] += 1
                    where[name].add(path.stem)
            final = parts[-1]
            heads = JUDGEMENT.findall(final)[:1]
            heads += re.findall(r"⋏\s*\(?\s*([A-Za-z_][\w.']*)", final)
            for name in heads:
                concluded[name] += 1
            for name in JUDGEMENT.findall(binders):
                assumed[name] += 1
                where[name].add(path.stem)
    rows = []
    for name, count in assumed.items():
        base = name.split(".")[-1]
        if concluded[name] or count < 5 or len(where[name]) < 3 or len(base) < 4:
            continue
        modules = defined.get(name) or defined.get(base)
        if not modules:
            continue
        rows.append((count, len(where[name]), name, sorted(modules)[:2]))
    rows.sort(reverse=True)
    print(f"{len(files)} files; {len(assumed)} hypothesis heads; {len(rows)} listed")
    for count, nfiles, name, modules in rows[:limit]:
        print(f"{count:4d} {nfiles:3d}  {name:34s} {', '.join(modules)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
