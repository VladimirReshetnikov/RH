#!/usr/bin/env python3
r"""Find imports of IPRADerivations modules that have no source file in the checkout.

Usage: missing_imports.py /path/to/RH

A module that imports a file which was never committed compiles on the machine where the file
exists and nowhere else. Every module that depends on it, the umbrella IPRADerivations.lean
included, then fails from a clean checkout with "unknown module prefix" or "object file ... does
not exist". The usual cause is a new file that was not added to the commit that imports it.

For each such import the script prints the importing module and the number of modules that depend
on it, directly or through other modules. It also reports umbrella imports without a source and
modules that the umbrella does not reach through its imports (the modules under Checks/ import the
umbrella and are not expected there).
Three further checks of the same import graph:

* a source file that is imported but that git does not track. On the machine where the file was
  written nothing is missing, so the check above is silent there; this one is the check to run
  before pushing. It needs git and is skipped without it.
* an import that matches a module only when letter case is ignored, and two modules whose names
  differ only in case. The first builds on Windows and macOS and fails on Linux; the second cannot
  be checked out on Windows.
* import cycles.

Only `import IPRADerivations...` lines are checked; imports of other packages are not. It is a text
scan of the import lines at the head of each file. Exit status 1 on any finding except modules that
the umbrella does not reach.
"""
from pathlib import Path
import collections
import re
import subprocess
import sys

IMPORT = re.compile(r"^import\s+(IPRADerivations[\w.]*)", re.M)


def head(path: Path) -> str:
    """The part of a file before its first declaration-like line: the imports live there."""
    text = path.read_text(encoding="utf-8", errors="ignore")
    cut = re.search(r"^(namespace|theorem|def|open|set_option|variable|section)\b", text, re.M)
    return text[:cut.start()] if cut else text


def untracked(root: Path):
    """Modules whose source file git does not track, or None when git cannot be asked."""
    try:
        out = subprocess.run(
            ["git", "-C", str(root), "ls-files", "--others", "--exclude-standard", "--",
             "pra/Derivations/Lean"], capture_output=True, text=True, encoding="utf-8", check=True)
    except (OSError, subprocess.CalledProcessError):
        return None
    prefix = "pra/Derivations/Lean/"
    return {line[len(prefix):-5].replace("/", ".") for line in out.stdout.splitlines()
            if line.startswith(prefix) and line.endswith(".lean")}


def cycles(imports):
    """Import cycles, each as a list of modules that ends where it starts."""
    done, found = set(), []
    for start in imports:
        if start in done:
            continue
        path, on_path = [start], {start}
        stack = [iter(imports[start])]
        while stack:
            for name in stack[-1]:
                if name not in imports or name in done:
                    continue
                if name in on_path:
                    found.append(path[path.index(name):] + [name])
                    continue
                path.append(name)
                on_path.add(name)
                stack.append(iter(imports[name]))
                break
            else:
                node = path.pop()
                on_path.discard(node)
                done.add(node)
                stack.pop()
    return found


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    lean = Path(sys.argv[1]) / "pra" / "Derivations" / "Lean"
    lib = lean / "IPRADerivations"
    if not lib.is_dir():
        print(f"not found: {lib}")
        return 2
    imports = {}
    for path in lib.rglob("*.lean"):
        module = ".".join(path.relative_to(lean).with_suffix("").parts)
        imports[module] = IMPORT.findall(head(path))
    umbrella = IMPORT.findall(head(lean / "IPRADerivations.lean"))
    users = collections.defaultdict(set)
    for module, wanted in imports.items():
        for name in wanted:
            users[name].add(module)
    missing = sorted((name, module) for module, wanted in imports.items()
                     for name in wanted if name not in imports and name != "IPRADerivations")
    folded = collections.defaultdict(list)
    for module in imports:
        folded[module.lower()].append(module)
    print(f"{len(imports)} modules; imports without a source file: {len(missing)}")
    for name, module in missing:
        if name.lower() in folded:
            print(f"  {module}")
            print(f"    imports {name}; the source is {folded[name.lower()][0]}: letter case differs")
            continue
        seen = {module}
        stack = [module]
        while stack:
            for user in users[stack.pop()]:
                if user not in seen:
                    seen.add(user)
                    stack.append(user)
        print(f"  {module}")
        print(f"    imports {name}, which has no source file")
        print(f"    {len(seen)} modules depend on it, itself included")
    dangling = sorted(name for name in umbrella if name not in imports)
    reached = set()
    stack = [name for name in umbrella if name in imports]
    while stack:
        name = stack.pop()
        if name not in reached:
            reached.add(name)
            stack.extend(n for n in imports[name] if n in imports)
    left_out = sorted(m for m in imports if m not in reached and ".Checks." not in m)
    print(f"umbrella: {len(umbrella)} imports, {len(dangling)} without a source file, "
          f"{len(umbrella) - len(set(umbrella))} repeated; "
          f"{len(left_out)} modules outside Checks/ not reached")
    for name in dangling[:20]:
        print(f"  no source: {name}")
    for name in left_out[:20]:
        print(f"  not reached: {name}")
    twins = sorted(names for names in folded.values() if len(names) > 1)
    loops = cycles(imports)
    outside = untracked(Path(sys.argv[1]))
    floating = [] if outside is None else sorted(
        [(name, module) for module, wanted in imports.items() for name in wanted if name in outside]
        + [(name, "the umbrella IPRADerivations.lean") for name in umbrella if name in outside])
    tracked = "not a git checkout, not checked" if outside is None else str(len(floating))
    print(f"imports of a source file that git does not track: {tracked}; "
          f"module names that differ only in letter case: {len(twins)}; import cycles: {len(loops)}")
    for name, module in floating[:20]:
        print(f"  {module} imports {name}, which is not tracked: commit it with its importer")
    for names in twins[:20]:
        print(f"  same name up to case: {', '.join(names)}")
    for loop in loops[:10]:
        print("  cycle: " + " -> ".join(loop))
    return 1 if missing or dangling or floating or twins or loops else 0


if __name__ == "__main__":
    raise SystemExit(main())
