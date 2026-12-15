#!/usr/bin/env python3
r"""Repair citations of the post-pin sections after a module moves out of GRH/Completion.

Usage: fix_moved_decls.py /path/to/RH [--apply]

The sections cite a declaration of `GRH/Completion/<Module>.lean` as `\adecl{Module}{decl}`, which
builds the path from the module name. General theorems are being moved out of `GRH` into
`Analysis/`, `Algebra/` and `Core`, and every `\adecl` of a moved module then points at a file that
is gone. For each such citation this script finds `<Module>.lean`, or the file that now declares
`decl`, elsewhere under `IPRADerivations` and rewrites the citation to

  \amod{<path under IPRADerivations, without .lean>}{<new file stem>.<decl>}

which cites the declaration where it now lives. A citation whose module is still in
`GRH/Completion` is left alone, and so is one whose declaration cannot be found in exactly one
file: those are reported for a human. Without --apply nothing is written.
"""
from pathlib import Path
import re
import sys


def main() -> int:
    if not 2 <= len(sys.argv) <= 3:
        print(__doc__)
        return 2
    root = Path(sys.argv[1])
    apply = "--apply" in sys.argv
    lib = root / "pra" / "Derivations" / "Lean" / "IPRADerivations"
    completion = lib / "AnalyticNumberTheory" / "GRH" / "Completion"
    by_stem: dict[str, list[Path]] = {}
    declares: dict[str, list[Path]] = {}
    name = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*"
                      r"(?:theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w']+)", re.M)
    for path in lib.rglob("*.lean"):
        by_stem.setdefault(path.stem, []).append(path)
        try:
            text = path.read_text(encoding="utf-8", errors="ignore")
        except OSError:
            continue
        for decl in set(name.findall(text)):
            declares.setdefault(decl, []).append(path)


    import subprocess

    def moved_to(rel: str):
        """Where the declarations of a module that no longer exists now live.

        The module existed at the revision the sections are pinned to. Its declarations are read
        there, and the files that declare them now are collected; if they agree on one file, the
        content moved there.
        """
        pin = re.search(r"\\newcommand\{\\AmendPin\}\{([0-9a-f]{40})\}",
                        (Path(__file__).resolve().parent.parent / "report.tex").read_text(encoding="utf-8"))
        if not pin:
            return []
        blob = subprocess.run(["git", "-C", str(root), "show",
                               f"{pin.group(1)}:pra/Derivations/Lean/IPRADerivations/{rel}.lean"],
                              capture_output=True)
        if blob.returncode != 0:
            return []
        old_decls = set(name.findall(blob.stdout.decode("utf-8", "replace")))
        hits: dict[Path, int] = {}
        for decl in old_decls:
            for p in declares.get(decl, []):
                hits[p] = hits.get(p, 0) + 1
        if not hits:
            return []
        if len(hits) == 1:
            return list(hits)
        best = max(hits.values())
        return [p for p, n in hits.items() if n == best]

    def qualifier(path: Path, leaf: str) -> str:
        """The last component of the namespace in force where `leaf` is declared in `path`.

        Several modules can share one namespace (e.g. `Algebra/FiniteSeries`), so the file stem is
        not always the qualifier of the Lean name. Falls back to the stem.
        """
        text = path.read_text(encoding="utf-8", errors="ignore")
        stack: list[str | None] = []
        for line in text.splitlines():
            m = name.match(line)
            if m and m.group(1) == leaf:
                for ns in reversed(stack):
                    if ns:
                        return ns.split(".")[-1]
                return path.stem
            s = line.strip()
            if s.startswith("namespace "):
                stack.append(s.split()[1])
            elif s.startswith("section"):
                stack.append(None)
            elif (s == "end" or s.startswith("end ")) and stack:
                stack.pop()
        return path.stem

    here = Path(__file__).resolve().parent.parent / "sections"
    fixed = problems = kept = 0
    for tex in [here / "addendum.tex"] + sorted(here.glob("rh_*.tex")):
        text = tex.read_text(encoding="utf-8")
        out = []
        last = 0
        for m in re.finditer(r"\\adecl\{([^}]*)\}\{([^}]*)\}", text):
            module, decl = m.group(1), m.group(2)
            leaf = decl.split(".")[-1]
            target_file = completion / (module + ".lean")
            if target_file.is_file():
                if re.search(r"(?<![\w.'])" + re.escape(leaf) + r"(?![\w'])",
                             target_file.read_text(encoding="utf-8", errors="ignore")):
                    kept += 1
                    continue
                # the module is still there but the declaration moved out of it
                moved_out = True
            else:
                moved_out = False
            target = None
            if moved_out and len(declares.get(leaf, [])) == 1:
                target = declares[leaf][0]
            elif len(by_stem.get(module, [])) == 1:
                target = by_stem[module][0]
            elif len(declares.get(leaf, [])) == 1:
                target = declares[leaf][0]
            if target is None and not moved_out:
                # several files declare the name: follow the old module's content from the pin
                cands = [p for p in moved_to(f"AnalyticNumberTheory/GRH/Completion/{module}")
                         if p in declares.get(leaf, [])]
                if len(cands) == 1:
                    target = cands[0]
            if target is None:
                problems += 1
                where = by_stem.get(module, []) or declares.get(leaf, [])
                print(f"  {tex.name}: \\adecl{{{module}}}{{{decl}}}: "
                      + ("no file declares it" if not where else
                         "declared in " + ", ".join(str(p.relative_to(lib)) for p in where[:4])))
                continue
            rel = target.relative_to(lib).as_posix()[:-len(".lean")]
            out.append((m.start(), m.end(), "\\amod{%s}{%s.%s}" % (rel, qualifier(target, leaf), leaf)))
            fixed += 1
        # plain links to a library file, and \amod citations, whose file has moved
        for pat, kind in ((r"\\href\{\\AmendURL/pra/Derivations/Lean/IPRADerivations/([^}#]*)\.lean", "href"),
                          (r"\\amod\{([^}]*)\}", "amod")):
            for m in re.finditer(pat, text):
                rel = m.group(1)
                if (lib / (rel + ".lean")).is_file():
                    kept += 1
                    continue
                stem = rel.rsplit("/", 1)[-1]
                cands = by_stem.get(stem, [])
                if not cands:
                    cands = moved_to(rel)
                if len(cands) != 1:
                    problems += 1
                    print(f"  {tex.name}: {kind} {rel}: "
                          + ("no file of that name" if not cands else
                             "several: " + ", ".join(str(p.relative_to(lib)) for p in cands[:4])))
                    continue
                newrel = cands[0].relative_to(lib).as_posix()[:-len(".lean")]
                out.append((m.start(1), m.end(1), newrel))
                fixed += 1
        out.sort()
        if out and apply:
            pieces = []
            for a, b, rep in out:
                pieces.append(text[last:a]); pieces.append(rep); last = b
            pieces.append(text[last:])
            tex.write_text("".join(pieces), encoding="utf-8", newline="\n")
    print(f"{kept} citations still in GRH/Completion; {fixed} repointed{'' if apply else ' (dry run)'}; "
          f"{problems} to look at")
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
