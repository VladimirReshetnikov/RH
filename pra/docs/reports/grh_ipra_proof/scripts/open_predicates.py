#!/usr/bin/env python3
r"""List predicates that theorems assume and that no theorem concludes.

Usage: open_predicates.py /path/to/RH [N] [MIN_THEOREMS] [MIN_FILES]

Scans the theorem statements of GRH/Completion and of the OrdinaryInvolution endpoint modules. For each
theorem it reads the heads of the judgements `Γ ⊢[PRAAx] head ...` among the hypotheses (binders and
premises before an arrow) and the head of the conclusion and of each conjunct of the conclusion. It
prints the names that occur as a hypothesis head in at least MIN_THEOREMS theorems (default 5) of at
least MIN_FILES files (default 3) and never occur as a conclusion head. The first N rows are printed
(default 60): number of theorems, number of files, name, defining module.

Names are resolved, as far as a text scan can, to the definition they refer to. Definitions are
recorded with the namespace in force where they stand. A head is matched against the definitions whose
qualified name ends with it; when several match, the choice follows the enclosing namespaces of the
theorem, then the `open` commands of the file that name the identifier, then the `open` commands
without a list. So `Rank.Doubled.selfAdjoint` in a conclusion counts for `selfAdjoint` in a
hypothesis of a file that opens `Rank.Doubled`, and two predicates of different modules that share
a name are counted apart.

A head that cannot be resolved (several definitions remain, or none: a field of a structure, a local
abbreviation) is compared by its last component only, and then it is listed only if no conclusion at
all has that last component. A resolved name is not listed either when an unresolved conclusion has
its last component. Rows of unresolved names are marked with `?`.

This is a text scan. A predicate concluded under another name, through a structure field, or only
inside a proof is still listed; a conclusion hidden behind a definition is not seen. A name leaves the
list as soon as one theorem concludes it, whatever that theorem assumes. Comments and docstrings are
removed first.
"""
from pathlib import Path
import collections
import re
import sys

GRH = "pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH"
NAME = r"[A-Za-z_][\w.']*"
JUDGEMENT = re.compile(r"⊢\[PRAAx\]\s*\(?\s*(" + NAME + ")")
CONJUNCT = re.compile(r"⋏\s*\(?\s*(" + NAME + ")")
COMMAND = re.compile(
    r"^(?:(?:private|protected|noncomputable)\s+)*(theorem|def|abbrev|namespace|section|end|open)\b[ \t]*([^\n]*)",
    re.M)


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


def heads(st: str):
    """Hypothesis heads and conclusion heads of a theorem statement."""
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
        return [], []
    binders, typ = st[:split], st[split + 1:]
    parts = typ.split("→")
    hyp = list(JUDGEMENT.findall(binders))
    for part in parts[:-1]:
        hyp += JUDGEMENT.findall(part)[:1]
    final = parts[-1]
    concl = JUDGEMENT.findall(final)[:1] + CONJUNCT.findall(final)
    return hyp, concl


def parse_open(text: str):
    """Namespaces of an `open` command with the identifiers it names (None: all)."""
    out = []
    text = re.sub(r"\bin\s*$", "", text.strip())
    pos = 0
    for m in re.finditer(r"(" + NAME + r")\s*(?:\(([^)]*)\)|hiding[^\n]*|renaming[^\n]*)?", text):
        if m.start() < pos:
            continue
        pos = m.end()
        names = None if m.group(2) is None else set(m.group(2).split())
        out.append((m.group(1), names))
    return out


def scan(path: Path):
    """Definitions, opens and theorems of a file, with the namespace in force at each."""
    text = path.read_text(encoding="utf-8", errors="ignore")
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    stack = []
    defs, opens, theorems = [], [], []
    commands = list(COMMAND.finditer(text))
    for k, m in enumerate(commands):
        kind, rest = m.group(1), m.group(2)
        space = ".".join(name for what, name in stack if what == "namespace")
        end = commands[k + 1].start() if k + 1 < len(commands) else len(text)
        if kind == "namespace":
            stack.append(("namespace", rest.split()[0] if rest.split() else ""))
        elif kind == "section":
            stack.append(("section", rest.split()[0] if rest.split() else ""))
        elif kind == "end":
            if stack:
                stack.pop()
        elif kind == "open":
            block = rest
            for line in text[m.end():end].split("\n")[1:]:
                if not line.startswith((" ", "\t")) or not line.strip():
                    break
                block += " " + line.strip()
            opens += parse_open(block)
        elif kind in ("def", "abbrev"):
            name = re.match(NAME, rest)
            if name:
                defs.append((space + "." + name.group(0)).lstrip("."))
        else:
            body = text[m.start(2):end]
            words = body.split(None, 1)
            theorems.append((space, statement(words[1]) if len(words) > 1 else ""))
    return defs, opens, theorems


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    least = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    least_files = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    files = sorted((root / GRH / "Completion").glob("*.lean"))
    files += sorted((root / GRH / "Primes" / "Progressions").glob("OrdinaryInvolution*.lean"))
    scanned = {path: scan(path) for path in files}
    home = {}
    by_base = collections.defaultdict(set)
    for path, (defs, _, _) in scanned.items():
        for full in defs:
            home.setdefault(full, path.stem)
            by_base[full.split(".")[-1]].add(full)

    def resolve(head: str, space: str, opens) -> str:
        """The qualified definition a head refers to, or `?base` when that is not determined."""
        base = head.split(".")[-1]
        found = [full for full in by_base.get(base, ()) if full == head or full.endswith("." + head)]
        if len(found) == 1:
            return found[0]
        if not found:
            return "?" + base
        parts = space.split(".") if space else []
        for k in range(len(parts), -1, -1):
            full = ".".join(parts[:k] + [head])
            if full in found:
                return full
        for listed in (True, False):
            hits = set()
            for name, names in opens:
                if listed != (names is not None) or (listed and base not in names):
                    continue
                for full in found:
                    prefix = full[:-len(head) - 1]
                    if prefix == name or prefix.endswith("." + name):
                        hits.add(full)
            if len(hits) == 1:
                return hits.pop()
        return "?" + base

    assumed = collections.Counter()
    where = collections.defaultdict(set)
    concluded = collections.Counter()
    loose = collections.Counter()
    any_base = collections.Counter()
    for path, (_, opens, theorems) in scanned.items():
        for space, st in theorems:
            hyp, concl = heads(st)
            for head in hyp:
                key = resolve(head, space, opens)
                assumed[key] += 1
                where[key].add(path.stem)
            for head in concl:
                key = resolve(head, space, opens)
                concluded[key] += 1
                any_base[head.split(".")[-1]] += 1
                if key.startswith("?"):
                    loose[key[1:]] += 1
    rows = []
    for key, count in assumed.items():
        base = key.split(".")[-1].lstrip("?")
        if count < least or len(where[key]) < least_files or len(base) < 4:
            continue
        if key.startswith("?"):
            if any_base[base] or base not in by_base:
                continue
            rows.append((count, len(where[key]), "? " + base, sorted({home[f] for f in by_base[base]})[:2]))
        else:
            if concluded[key] or loose[base]:
                continue
            space = key[:-len(base) - 1].split("GRH.")[-1]
            shown = base if space == home[key] else space + "." + base
            rows.append((count, len(where[key]), shown, [home[key]]))
    rows.sort(reverse=True)
    print(f"{len(files)} files; {len(assumed)} hypothesis heads; {len(rows)} listed")
    for count, nfiles, name, modules in rows[:limit]:
        print(f"{count:4d} {nfiles:3d}  {name:44s} {', '.join(modules)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
