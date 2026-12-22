#!/usr/bin/env python3
r"""Check, and optionally repair, links to Lean files in the ledger and the module catalogs.

Usage: links.py /path/to/RH [--apply]

Scan pra/Derivations/GRH-CLAIMS.md and every MODULES.md under pra/Derivations/Lean/IPRADerivations.
For a missing Lean target, follow Git's rename history (`git log -M`) and fall back to a unique file name.

By default, report proposed repairs. With --apply, perform these updates.

  * Repair links in GRH-CLAIMS.md and update backticked module paths used as link text.
  * Move each stale catalog row to the MODULES.md nearest to its new location and
    recompute its relative links. If that directory has no catalog, repair the row in place.
  * Recount the distinct Lean modules listed in catalogs with an explicit total.

Descriptions are never changed. The script is idempotent. Exit status 1 if unresolved links remain.
"""
from pathlib import Path
import collections
import os
import re
import subprocess
import sys

LINK = re.compile(r"\]\(([^)#\s]+)((?:#[^)]*)?)\)")


CATALOG_COUNT = re.compile(r"(?P<prefix>This catalog (?:lists|covers)|Catalog of) [\d,]+ modules\b")
MODULE_ROW = re.compile(r"^\| \[`[^`]+`\]\(([^)#\s]+\.lean)\)", re.MULTILINE)


def update_catalog_count(text: str) -> str:
    """Count distinct Lean files in the first column. Some catalogs list only selected modules."""
    intro, table, rest = text.partition("\n| Module |")
    if not table or not CATALOG_COUNT.search(intro):
        return text
    total = len(set(MODULE_ROW.findall(rest)))
    intro = CATALOG_COUNT.sub(lambda m: f"{m['prefix']} {total:,} modules", intro, count=1)
    return intro + table + rest


def posix(path) -> str:
    return str(path).replace("\\", "/")


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    root = Path(sys.argv[1]).resolve()
    apply = "--apply" in sys.argv[2:]
    deriv = root / "pra" / "Derivations"
    lib = deriv / "Lean" / "IPRADerivations"
    by_name = collections.defaultdict(list)
    for path in lib.rglob("*.lean"):
        by_name[path.name].append(posix(path.relative_to(root)))
    cache = {}

    def git(*args):
        return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True,
                              encoding="utf-8", errors="replace").stdout

    def moved(rel):
        """Current repository path of a missing target, or None."""
        rel = rel.rstrip("/")
        if rel in cache:
            return cache[rel]
        result = None
        if rel.endswith(".lean"):
            cur = rel
            for _ in range(8):
                if (root / cur).exists():
                    result = cur
                    break
                commit = git("log", "-1", "--format=%H", "--", cur).strip()
                if not commit:
                    break
                new = None
                for line in git("show", "--name-status", "-M40%", "--format=", commit).splitlines():
                    parts = line.split("\t")
                    if parts[0].startswith("R") and len(parts) == 3 and parts[1] == cur:
                        new = parts[2]
                        break
                if new is None:
                    break
                cur = new
            if result is None and len(by_name.get(os.path.basename(rel), [])) == 1:
                result = by_name[os.path.basename(rel)][0]
        cache[rel] = result
        return result

    def is_external(link):
        # also skips bracketed mathematics such as "[... A_j](i)", which is not a path
        return link.startswith(("http://", "https://", "mailto:")) or ("/" not in link and "." not in link)

    def module_name(rel):
        return posix((root / rel).relative_to(lib))[:-5]

    def nearest_catalog(rel):
        d = (root / rel).parent
        while lib in d.parents or d == lib:
            if (d / "MODULES.md").exists():
                return d / "MODULES.md"
            d = d.parent
        return None

    stats = collections.Counter()
    unresolved = []
    tables = {}

    def load(path):
        if path not in tables:
            tables[path] = path.read_text(encoding="utf-8").split("\n")
        return tables[path]

    catalogs = sorted(lib.rglob("MODULES.md"))
    changed = set()
    for md in catalogs:
        keep = []
        for line in load(md):
            m = re.match(r"^\| \[`([^`]+)`\]\(([^)#\s]+)\)", line)
            target = (md.parent / m.group(2)) if m else None
            if not m or not m.group(2).endswith(".lean") or os.path.exists(os.path.normpath(target)):
                keep.append(line)
                continue
            new = moved(posix(os.path.relpath(os.path.normpath(target), root)))
            dest = nearest_catalog(new) if new else None
            if not new or dest is None or dest == md:
                keep.append(line)
                continue
            first = [True]

            def sub(mm, md=md, dest=dest, new=new, first=first):
                link, frag = mm.group(1), mm.group(2)
                if is_external(link):
                    return mm.group(0)
                absolute = os.path.normpath(md.parent / link)
                if first[0]:
                    absolute, first[0] = str(root / new), False
                elif not os.path.exists(absolute):
                    other = moved(posix(os.path.relpath(absolute, root)))
                    if other:
                        absolute = str(root / other)
                tail = "/" if link.endswith("/") else ""
                return "](" + posix(os.path.relpath(absolute, dest.parent)) + tail + frag + ")"

            row = LINK.sub(sub, line).replace("[`" + m.group(1) + "`]", "[`" + module_name(new) + "`]", 1)
            rows = load(dest)
            here = "](" + posix(os.path.relpath(root / new, dest.parent)) + ")"
            if not any(here in x for x in rows):
                last = max((i for i, x in enumerate(rows) if x.startswith("| [")), default=len(rows) - 1)
                rows.insert(last + 1, row)
                changed.add(dest)
            stats["catalog rows moved"] += 1
            changed.add(md)
        tables[md] = keep
    if apply:
        for path in changed:
            path.write_text("\n".join(tables[path]), encoding="utf-8", newline="")

    for md in catalogs + [deriv / "GRH-CLAIMS.md"]:
        text = md.read_text(encoding="utf-8") if md not in changed or apply else "\n".join(tables[md])

        def repoint(mm, md=md):
            link, frag = mm.group(1), mm.group(2)
            if is_external(link):
                return mm.group(0)
            target = os.path.normpath(md.parent / link)
            if os.path.exists(target):
                return mm.group(0)
            new = moved(posix(os.path.relpath(target, root)))
            if not new:
                unresolved.append((posix(md.relative_to(root)), link))
                return mm.group(0)
            stats["links re-pointed"] += 1
            tail = "/" if link.endswith("/") else ""
            return "](" + posix(os.path.relpath(root / new, md.parent)) + tail + frag + ")"

        fixed = LINK.sub(repoint, text)

        def display(mm, md=md):
            shown, link = mm.group(1), mm.group(2)
            target = Path(os.path.normpath(md.parent / link))
            if "/" not in shown or not target.exists() or lib not in target.parents:
                return mm.group(0)
            full = posix(target.relative_to(lib))[:-5]
            if full.endswith(shown):
                return mm.group(0)
            stats["link texts updated"] += 1
            return "[`" + full + "`](" + link + ")"

        fixed = re.sub(r"\[`([\w./]+)`\]\(([^)#\s]+\.lean)\)", display, fixed)
        if md.name == "MODULES.md":
            counted = update_catalog_count(fixed)
            if counted != fixed:
                stats["catalog totals updated"] += 1
                fixed = counted
        if apply and fixed != text:
            md.write_text(fixed, encoding="utf-8", newline="")

    mode = "applied" if apply else "dry run"
    print(f"{mode}: {dict(stats)}; unresolved: {len(unresolved)}")
    for md, link in unresolved[:40]:
        print(f"  {md}: {link}")
    return 1 if unresolved else 0


if __name__ == "__main__":
    raise SystemExit(main())
