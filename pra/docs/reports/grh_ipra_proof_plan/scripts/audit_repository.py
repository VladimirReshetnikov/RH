#!/usr/bin/env python3
"""Reproduce the source inventory used by the GRH-in-iPRA completion plan.

This is a lexical source audit, NOT a Lean parser, typechecker, or proof checker.
It strips nested Lean comments and strings, preserves line numbers, records imports,
and reports suspicious tokens without interpreting their trust significance.
"""
from __future__ import annotations
import argparse
import csv
import hashlib
import json
import re
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

PIN = "bb340eabd4a6273da7729533fa1e95d1bfc8a0c9"
SCOPES = {
    "concise": "pra/ConciseIPRA/Lean/ConciseIPRA",
    "derivations": "pra/Derivations/Lean/IPRADerivations",
    "analytic": "grh/Lean/grh/src",
}
ENDPOINT = "IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronGRHEndpoint"


def strip_comments_strings(text: str) -> str:
    out = list(text)
    i, n, depth, in_string, in_line = 0, len(text), 0, False, False
    while i < n:
        c = text[i]
        if in_line:
            if c == "\n":
                in_line = False
            else:
                out[i] = " "
            i += 1
        elif depth:
            if text.startswith("/-", i):
                out[i:i+2] = [" ", " "]; depth += 1; i += 2
            elif text.startswith("-/", i):
                out[i:i+2] = [" ", " "]; depth -= 1; i += 2
            else:
                if c != "\n": out[i] = " "
                i += 1
        elif in_string:
            if c == "\\" and i + 1 < n:
                out[i] = " "
                if text[i+1] != "\n": out[i+1] = " "
                i += 2
            else:
                if c != "\n": out[i] = " "
                if c == '"': in_string = False
                i += 1
        elif text.startswith("--", i):
            out[i:i+2] = [" ", " "]; in_line = True; i += 2
        elif text.startswith("/-", i):
            out[i:i+2] = [" ", " "]; depth = 1; i += 2
        elif c == '"':
            out[i] = " "; in_string = True; i += 1
        else:
            i += 1
    return "".join(out)


def module_name(scope: str, path: Path, base: Path) -> str:
    suffix = ".".join(path.relative_to(base).with_suffix("").parts)
    return suffix if scope == "analytic" else SCOPES[scope].split("/")[-1] + "." + suffix


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repository", type=Path)
    ap.add_argument("output", type=Path)
    args = ap.parse_args()
    root, output = args.repository.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    commit = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
    if commit != PIN:
        raise SystemExit(f"Expected pinned revision {PIN}, found {commit}")
    dirty = subprocess.check_output(["git", "-C", str(root), "status", "--porcelain"], text=True).strip()
    if dirty:
        raise SystemExit("Use a clean checkout for the pinned source audit")
    rows, edges, hits = [], [], []
    counts = defaultdict(Counter)
    modules = {}
    decl_re = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|inductive|structure|axiom|opaque)\s+([^\s(:{]+)", re.M)
    risk_re = re.compile(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b|debug\.skipKernelTC|Lean\.ofReduceBool")
    for scope, rel in SCOPES.items():
        base = root / rel
        for path in sorted(base.rglob("*.lean")):
            raw = path.read_bytes()
            source = raw.decode("utf-8")
            code = strip_comments_strings(source)
            module = module_name(scope, path, base)
            key = (scope, module)
            modules[key] = path.relative_to(root).as_posix()
            declarations = Counter(m.group(1) for m in decl_re.finditer(code))
            record = {
                "scope": scope, "module": module, "path": path.relative_to(root).as_posix(),
                "bytes": len(raw), "lines": len(source.splitlines()),
                "nonblank_code_lines": sum(bool(s.strip()) for s in code.splitlines()),
                "theorems_lemmas": declarations["theorem"] + declarations["lemma"],
                "sha256": hashlib.sha256(raw).hexdigest(),
            }
            rows.append(record)
            group_names = [scope]
            if scope == "derivations" and "AnalyticNumberTheory/GRH/" in record["path"]:
                group_names.append("ipra_grh")
                group_names.append("ipra_grh/" + path.relative_to(base).parts[2])
            for group in group_names:
                counts[group].update(files=1, bytes=record["bytes"], lines=record["lines"],
                                     nonblank_code_lines=record["nonblank_code_lines"],
                                     theorems_lemmas=record["theorems_lemmas"])
            for match in re.finditer(r"^\s*(?:public\s+)?import\s+([^\n]+)", code, re.M):
                for imported in match.group(1).split():
                    if re.fullmatch(r"[A-Za-z_][\w.']*", imported):
                        edges.append({"scope": scope, "module": module, "import": imported})
            for match in risk_re.finditer(code):
                hits.append({"scope": scope, "path": record["path"], "line": code.count("\n", 0, match.start()) + 1, "token": match.group()})
    root_deps = defaultdict(list)
    for edge in edges:
        if edge["scope"] != "analytic": root_deps[edge["module"]].append(edge["import"])
    local_modules = {mod: path for (scope, mod), path in modules.items() if scope != "analytic"}
    seen, pending, external = set(), [ENDPOINT], set()
    while pending:
        name = pending.pop()
        if name in seen: continue
        if name not in local_modules:
            external.add(name); continue
        seen.add(name)
        pending.extend(root_deps[name])
    closure = [{"module": name, "path": local_modules[name]} for name in sorted(seen)]
    def write_tsv(name, records, fields):
        with (output / name).open("w", newline="", encoding="utf-8") as f:
            writer = csv.DictWriter(f, fieldnames=fields, delimiter="\t")
            writer.writeheader(); writer.writerows(records)
    write_tsv("source_inventory.tsv", rows, list(rows[0]))
    write_tsv("import_edges.tsv", edges, ["scope", "module", "import"])
    write_tsv("lexical_token_hits.tsv", hits, ["scope", "path", "line", "token"])
    write_tsv("endpoint_import_closure.tsv", closure, ["module", "path"])
    summary = {
        "audit_kind": "lexical source inventory; no Lean elaboration or kernel checking",
        "repository": "https://github.com/VladimirReshetnikov/RH", "commit": commit,
        "report_pin": PIN, "matches_report_pin": commit == PIN,
        "counts": {key: dict(val) for key, val in sorted(counts.items())},
        "lexical_hits_by_scope_and_token": {scope: dict(Counter(x["token"] for x in hits if x["scope"] == scope)) for scope in SCOPES},
        "endpoint_module": ENDPOINT, "endpoint_local_module_import_closure": len(closure),
        "endpoint_external_imports": sorted(external),
        "limitations": ["Module imports are an upper bound on theorem dependencies.",
                       "Declaration counts are lexical, not environment counts.",
                       "No absence of trust tokens proves kernel acceptance.",
                       "Analytic scope excludes Challenge.lean outside src."]
    }
    (output / "audit_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
