#!/usr/bin/env python3
"""Check the built PDF's source links, page bounds, and LaTeX diagnostics.

Requires PyMuPDF (imported as fitz). This is document quality assurance, not
mathematical verification or Lean checking. Visual inspection is separate.
"""
import csv
import hashlib
import json
import re
from pathlib import Path

import fitz


root = Path(__file__).resolve().parents[1]
pdf_path = root / "report.pdf"
pdf = fitz.open(pdf_path)
citations = list(csv.DictReader((root / "artifacts/source_citations.csv").open()))
expected_urls = {row["source_url"] for row in citations}
links = [link for page in pdf for link in page.get_links()]
actual_urls = {link["uri"] for link in links if link.get("uri")}
outside = []
for index, page in enumerate(pdf):
    for block in page.get_text("blocks"):
        if block[4].strip() and (
            block[0] < 0 or block[1] < 0
            or block[2] > page.rect.width + 1
            or block[3] > page.rect.height + 1
        ):
            outside.append({"pdf_page": index + 1, "bounds": list(block[:4]),
                            "text_prefix": block[4][:160]})
log = (root / "report.log").read_text(errors="replace")
result = {
    "scope": "Document checks only; no Lean elaboration or mathematical proof verification.",
    "pdf_sha256": hashlib.sha256(pdf_path.read_bytes()).hexdigest(),
    "pdf_bytes": pdf_path.stat().st_size,
    "physical_pages": len(pdf),
    "source_citation_occurrences": len(citations),
    "distinct_source_urls": len(expected_urls),
    "missing_source_urls": sorted(expected_urls - actual_urls),
    "link_annotations": len(links),
    "invalid_internal_links": [link for link in links if "page" in link
                               and not 0 <= link["page"] < len(pdf)],
    "text_blocks_outside_page": outside,
    "overfull_box_warnings": log.count("Overfull"),
    "underfull_box_warnings": log.count("Underfull"),
    "undefined_reference_warning": bool(re.search(r"(?:Reference.*undefined|undefined references)", log)),
    "missing_character_warning": "Missing character" in log,
}
failures = (result["missing_source_urls"] or result["invalid_internal_links"]
            or outside or result["overfull_box_warnings"]
            or result["undefined_reference_warning"] or result["missing_character_warning"])
result["status"] = "failed" if failures else "passed"
(root / "verification").mkdir(exist_ok=True)
(root / "verification/pdf_checks.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
raise SystemExit(bool(failures))
