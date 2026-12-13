#!/usr/bin/env python3
r"""For one theorem, list its hypotheses and the theorems that conclude each of them.

Usage: frontier.py /path/to/RH Module.theorem [MAX_PRODUCERS]
       frontier.py /path/to/RH Module.theorem --tree [DEPTH]
       frontier.py /path/to/RH --mentions NAME [NAME ...]
       frontier.py /path/to/RH --fields Module.Structure [MAX_PRODUCERS]
       frontier.py /path/to/RH --open Module.definition

`Module` is the file name without extension, in GRH/Completion or among the OrdinaryInvolution
endpoint modules; `theorem` is the name as written after the keyword `theorem` in that file. For each
hypothesis of the form `Γ ⊢[PRAAx] head ...`, including the section variables named by an `include`
command in force, the script prints the head, resolved to its definition
as in open_predicates.py, the number of theorems in the scanned files whose conclusion, or a conjunct
of it, has the same head, and the first MAX_PRODUCERS of them (default 3), those with the fewest
hypotheses first. A hypothesis that is an equation, an order relation or a divisibility is printed as
`relation`. A head defined outside the scanned files is printed as `external`, with the producers
whose conclusion is spelled the same way.

With `--tree` the script follows producers recursively. Every predicate gets a cost: 1 if no scanned
theorem concludes it, otherwise the least, over the theorems that conclude it, of the sum of the costs
of their predicate hypotheses (relations cost nothing). The tree printed for the theorem shows, for
each predicate hypothesis, the cheapest producer and its hypotheses in turn, down to DEPTH levels
(default 6), and ends with the list of predicates of cost 1 that the tree reaches: those are the
inputs for which the library has no producer along the cheapest chain.

With `--mentions` the script lists the scanned files in which every given identifier occurs as a
whole word outside comments, with the number of occurrences of each. Use it before writing a statement
that combines several predicates: a file that already mentions all of them is likely to contain the
combination, possibly behind the fields of a structure, where the other two modes do not see it.

With `--fields` the script reads the fields of a structure whose conditions are memberships
`statement ∈ Ω` in a set of formulas, such as a maximal consistent extension. For the head of each such
statement it lists the scanned theorems that conclude it as a derivation and those that conclude it as
a membership. A derivation gives the membership when its hypotheses are members. Fields without `∈`
are listed as data or as conditions on the set.

With `--open` the script reads a definition of a proposition, such as an existence criterion, and
lists what it asks for: its membership statements, its other conjuncts that mention the set, and for
each bound variable whose type is a structure of the scanned files, the conditions of that structure,
followed through nested structures. Data fields and relations are only counted. This gives the list
of open conditions of a criterion in one run.

A producer listed here concludes the predicate for some arguments, under its own hypotheses. Whether
it applies to the arguments of the theorem asked about is not checked, so the tree is an optimistic
reading: it can only understate what remains. This is a text scan with the limits stated in
open_predicates.py.
"""
from pathlib import Path
import collections
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import open_predicates as base  # noqa: E402

RELATIONS = {"le", "lt", "dvd", "prime", "neg", "zle", "zlt", "rem", "ZT.eq", "Primes.prime"}


def judgements(st: str):
    """The hypothesis judgements of a statement, as (head, text) pairs, and the conclusion heads."""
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
    hyps = []
    for m in base.JUDGEMENT.finditer(binders):
        tail = binders[m.end():]
        cut = tail.find(")")
        hyps.append((m.group(1), " ".join((m.group(1) + tail[:cut if cut >= 0 else 80]).split())[:110]))
    parts = typ.split("→")
    for part in parts[:-1]:
        m = base.JUDGEMENT.search(part)
        if m:
            hyps.append((m.group(1), " ".join(part[m.start(1):].split()).rstrip(") ")[:110]))
    final = parts[-1]
    concl = base.JUDGEMENT.findall(final)[:1] + base.CONJUNCT.findall(final)
    return hyps, concl


MEMBER = re.compile(r"∈\s*(?:theory\s+\w+\s+\w+|[A-ZΩ]\w*)")


def members(text: str):
    """The heads of the statements `head args ∈ Set` in a piece of a type."""
    heads = []
    for m in MEMBER.finditer(text):
        start = max(text.rfind(mark, 0, m.start()) + len(mark) for mark in ("∧", ",", "→", "⋏"))
        start = max(start, 0) if start >= 1 else 0
        raw = text[start:m.start()].strip()
        piece = raw.lstrip("(").strip()
        method = re.match(r"\([^()]*\)\.(" + base.NAME + ")", raw)
        head = method if method is None else re.match(base.NAME, method.group(1))
        head = head or re.match(base.NAME, piece)
        if head:
            heads.append((head.group(0), " ".join(piece.split())[:100]))
    return heads


def fields_of(path: Path, name: str):
    """The namespace in force and the fields (name, type) of a structure in a file."""
    text = path.read_text(encoding="utf-8", errors="ignore")
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    text = re.sub(r"--[^\n]*", " ", text)
    lines = text.split("\n")
    opening = re.compile(r"structure\s+" + re.escape(name) + r"(?![\w.'])")
    first = next((i for i, line in enumerate(lines) if opening.match(line)), None)
    if first is None:
        return None, []
    start = next((i for i in range(first, len(lines)) if re.search(r"\bwhere\s*$", lines[i])), None)
    if start is None:
        return None, []
    spaces = [m.group(1) for line in lines[:first] for m in [re.match(r"namespace\s+(\S+)", line)] if m]
    out = []
    for line in lines[start + 1:]:
        if line.strip() and not line.startswith((" ", "\t")):
            break
        if re.match(r"^  [^\W\d][\w']*\s*:", line):
            field, _, typ = line.strip().partition(":")
            out.append([field.strip(), typ.strip()])
        elif line.strip() and out:
            out[-1][1] += " " + line.strip()
    return (spaces[-1] if spaces else ""), out


def main() -> int:
    if len(sys.argv) < 3:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    if sys.argv[2] == "--mentions":
        names = sys.argv[3:]
        files = sorted((root / base.GRH / "Completion").glob("*.lean"))
        files += sorted((root / base.GRH / "Primes" / "Progressions").glob("OrdinaryInvolution*.lean"))
        rows = []
        for path in files:
            text = path.read_text(encoding="utf-8", errors="ignore")
            text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
            text = re.sub(r"--[^\n]*", " ", text)
            counts = [len(re.findall(r"(?<![\w.'])(?:[\w']+\.)*" + re.escape(name) + r"(?![\w'])", text))
                      for name in names]
            if all(counts):
                rows.append((sum(counts), path.stem, counts))
        rows.sort(reverse=True)
        print(f"{len(rows)} of {len(files)} files mention all of: {' '.join(names)}")
        for _, stem, counts in rows:
            print(f"  {stem:48s} {' '.join(str(c) for c in counts)}")
        return 0
    opening = sys.argv[2] == "--open"
    fields = sys.argv[2] == "--fields" or opening
    if fields and len(sys.argv) < 4:
        print(__doc__)
        return 2
    module, _, wanted = sys.argv[3 if fields else 2].partition(".")
    tree = not fields and len(sys.argv) > 3 and sys.argv[3] == "--tree"
    depth = int(sys.argv[4]) if tree and len(sys.argv) > 4 else 6
    most = int(sys.argv[4]) if fields and len(sys.argv) > 4 else (
        int(sys.argv[3]) if len(sys.argv) > 3 and not tree and not fields else 3)
    files = sorted((root / base.GRH / "Completion").glob("*.lean"))
    files += sorted((root / base.GRH / "Primes" / "Progressions").glob("OrdinaryInvolution*.lean"))
    by_base = collections.defaultdict(set)
    scanned = {path: base.scan(path) for path in files}
    for defs, _, _ in scanned.values():
        for full in defs:
            by_base[full.split(".")[-1]].add(full)

    def resolve(head: str, space: str, opens) -> str:
        last = head.split(".")[-1]
        found = [full for full in by_base.get(last, ()) if full == head or full.endswith("." + head)]
        named = [name for name, names in opens if names is not None and last in names]
        if named and "." not in head and not any(
                full[:-len(head) - 1] == name or full[:-len(head) - 1].endswith("." + name)
                for full in found for name in named):
            return ("?" if "last" == "base" else "!") + (named[0].split(".")[-1] + "." + head if "last" != "base" else last)
        if len(found) == 1:
            return found[0]
        if not found:
            return "!" + head
        parts = space.split(".") if space else []
        for k in range(len(parts), -1, -1):
            full = ".".join(parts[:k] + [head])
            if full in found:
                return full
        for listed in (True, False):
            hits = set()
            for name, names in opens:
                if listed != (names is not None) or (listed and last not in names):
                    continue
                for full in found:
                    prefix = full[:-len(head) - 1]
                    if prefix == name or prefix.endswith("." + name):
                        hits.add(full)
            if len(hits) == 1:
                return hits.pop()
        return "?" + last

    def relation(head: str, shown: str) -> bool:
        words = shown.split()
        return head in RELATIONS or "≐" in words[1:6] and head.split(".")[-1] not in by_base

    def label(key: str) -> str:
        if key.startswith("!"):
            return key[1:] + " (external)"
        if key.startswith("?"):
            return key[1:] + " (several definitions)"
        return key.split("GRH.")[-1]

    producers = collections.defaultdict(list)
    belongs = collections.defaultdict(list)
    needs = {}
    target = None
    for path, (_, opens, theorems) in scanned.items():
        for space, name, st, included in theorems:
            hyps, concl = judgements(st)
            hyps = included + hyps
            for head, _ in members(st.split("→")[-1]):
                belongs[resolve(head.split(".")[-1] if head[:1].islower() and "." in head else head,
                                space, opens)].append((len(hyps), path.stem, name))
            if path.stem == module and name == wanted:
                target = (space, opens, hyps)
            keys = [resolve(head, space, opens) for head, shown in hyps if not relation(head, shown)]
            needs[(path.stem, name)] = keys
            for head in concl:
                producers[resolve(head, space, opens)].append((len(hyps), path.stem, name))
    if fields:
        texts = {}

        def source(q: Path) -> str:
            if q not in texts:
                texts[q] = q.read_text(encoding="utf-8", errors="ignore")
            return texts[q]

        homes = {}

        def home(name: str, first: Path):
            """The scanned file that declares the structure `name`: `first` if it does, otherwise the
            only file that does. Several structures share short names such as Data, so a name declared
            in more than one other file is left unexpanded."""
            if name not in homes:
                pattern = re.compile(r"^structure\s+" + re.escape(name) + r"(?![\w.'])", re.M)
                homes[name] = [q for q in scanned if pattern.search(source(q))]
            found = homes[name]
            if first in found:
                return first
            return found[0] if len(found) == 1 else None

        def condition(shown_as: str, typ: str, space: str, opens, pad: str, verbose: bool):
            """Print one condition; return 'data', 'relation' or 'other'."""
            found = members(typ)
            if not found:
                kind = "condition" if re.search(r"\bΩ\b|\bProp\b", typ) else "data"
                if verbose or kind == "condition":
                    print(f"{pad}{kind:14s} {shown_as}{typ[:90]}")
                return "other" if kind == "condition" else "data"
            head, shown = found[-1]
            if relation(head, shown) or "≐" in shown.split():
                if verbose:
                    print(f"{pad}relation       {shown_as}{shown}")
                return "relation"
            short = head.split(".")[-1] if head[:1].islower() and "." in head else head
            key = resolve(short, space, opens)
            made = sorted(producers.get(key, []))
            held = sorted(belongs.get(key, []))
            print(f"{pad}{len(made):3d} derivations, {len(held):2d} memberships  {shown_as}{label(key)}")
            for count, stem, name in made[:most]:
                print(f"{pad}               {stem}.{name} ({count} hypotheses)")
            for count, stem, name in held[:most]:
                print(f"{pad}               {stem}.{name} (membership)")
            return "other"

        def structure(q: Path, name: str, pad: str, verbose: bool, seen: tuple) -> bool:
            space, listed = fields_of(q, name)
            if not listed:
                return False
            opens = scanned[q][1]
            print(f"{pad}{q.stem}.{name}: {len(listed)} fields")
            counts = collections.Counter()
            for field, typ in listed:
                inner = re.match(r"([A-Z][\w']*)\b", typ)
                nested = home(inner.group(1), q) if inner and inner.group(1) not in seen else None
                if nested is not None and not members(typ):
                    print(f"{pad}  structure      {field} : {typ[:80]}")
                    structure(nested, inner.group(1), pad + "    ", verbose, seen + (name,))
                    counts["other"] += 1
                    continue
                counts[condition(f"{field} : ", typ, space, opens, pad + "  ", verbose)] += 1
            if not verbose:
                print(f"{pad}  ({counts['data']} data fields and {counts['relation']} relations not listed)")
            return True

        path = next((q for q in scanned if q.stem == module), None)
        if opening:
            text = re.sub(r"/-.*?-/", " ", source(path), flags=re.S) if path else ""
            text = re.sub(r"--[^\n]*", " ", text)
            m = re.search(r"^def\s+" + re.escape(wanted) + r"(?![\w.'])(.*?)(?=^\S)", text, flags=re.M | re.S)
            if not m:
                print(f"definition {wanted} not found in {module}")
                return 1
            body = " ".join(m.group(1).split())
            body = body.split(":=", 1)[1] if ":=" in body else body
            spaces = re.findall(r"^namespace\s+(\S+)", text[:m.start()], flags=re.M)
            space = spaces[-1] if spaces else ""
            opens = scanned[path][1]
            print(f"{module}.{wanted}")
            bound = re.findall(r"∃\s+(\w+)\s*:\s*([A-Z][\w']*)([^,]*),", body)
            flat = re.sub(r"∃[^,]*,", " ∧ ", body)
            for part in [x.strip() for x in flat.split("∧") if x.strip()]:
                if ":=" in part or "∀" in part:
                    part = re.split(r":=[^∈]*?(?=\b(?:le|lt)\b|\()", part)[-1] if "∈" in part else ""
                    part = part.rsplit("→", 1)[-1].strip()
                if part:
                    condition("", part, space, opens, "  ", True)
            for variable, name, rest in bound:
                q = home(name, path)
                if q is None:
                    print(f"  data           {variable} : {name}{rest[:60]}")
                    continue
                print(f"  structure      {variable} : {name}{rest[:70]}")
                structure(q, name, "    ", False, ())
            return 0
        if path is None or not structure(path, wanted, "", True, ()):
            print(f"structure {wanted} not found in {module}")
            return 1
        return 0
    if target is None:
        print(f"theorem {wanted} not found in {module}")
        return 1
    space, opens, hyps = target
    if tree:
        big = 10 ** 9
        cost = collections.defaultdict(lambda: 1)
        for key in producers:
            cost[key] = big
        best = {}
        for _ in range(60):
            changed = False
            for key, made in producers.items():
                for count, stem, name in made:
                    total = sum(cost[k] for k in needs[(stem, name)])
                    if total < cost[key]:
                        cost[key] = total
                        best[key] = (stem, name)
                        changed = True
            if not changed:
                break
        leaves = collections.Counter()

        def show(key: str, level: int, seen: tuple) -> None:
            pad = "  " * level
            if key not in producers:
                leaves[key] += 1
                print(f"{pad}OPEN  {label(key)}")
                return
            if cost[key] >= big or key in seen:
                leaves[key] += 1
                print(f"{pad}LOOP  {label(key)}")
                return
            stem, name = best[key]
            print(f"{pad}{label(key)}  <- {stem}.{name}  [cost {cost[key]}]")
            if level >= depth:
                if cost[key]:
                    print(f"{pad}  ... {cost[key]} open below")
                return
            for sub in dict.fromkeys(needs[(stem, name)]):
                show(sub, level + 1, seen + (key,))

        total = 0
        print(f"{module}.{wanted}")
        for head, shown in hyps:
            if relation(head, shown):
                continue
            key = resolve(head, space, opens)
            total += cost[key] if cost[key] < big else 1
            show(key, 1, ())
        print(f"cost {total}; predicates without a producer on the cheapest chains: {len(leaves)}")
        for key, count in sorted(leaves.items(), key=lambda kv: (-kv[1], kv[0])):
            print(f"  {label(key)}")
        return 0
    print(f"{module}.{wanted}: {len(hyps)} hypotheses")
    for head, shown in hyps:
        key = resolve(head, space, opens)
        if relation(head, shown):
            print(f"  relation       {shown}")
            continue
        made = sorted(p for p in producers.get(key, []) if not (p[1] == module and p[2] == wanted))
        print(f"  {len(made):3d} producers  {label(key)}")
        for count, stem, name in made[:most]:
            print(f"                 {stem}.{name} ({count} hypotheses)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
