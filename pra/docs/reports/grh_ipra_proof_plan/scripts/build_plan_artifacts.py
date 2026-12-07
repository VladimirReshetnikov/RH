#!/usr/bin/env python3
"""Build the task registry and dependency figure. Uses Python's stdlib and Graphviz."""
from pathlib import Path
import csv
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
# All rows describe proposed work, even when their starting interfaces already exist.
TASKS = [
 ("G0", "Baseline", "Pin and build both projects", "", "Existing declarations; fresh build required", "Record both toolchains/manifests, build logs, and axiom reports at the pinned commit.", "Repository root and grh/Lean/grh", "Engineering"),
 ("G1", "Baseline", "Freeze the literal target and uniform input", "G0", "Receiver present", "A reviewed target alias and exact expanded residual formula; no changed constants, free variables, or object hypotheses.", "RetainedCharacterPerronGRHEndpoint; Hypotheses", "Low"),
 ("G2", "Baseline", "Resolve ambient rank versus selected family rank", "G1", "Potential assembly mismatch", "Either prove the source specialization or generalize power/cofinal wrappers to independent familyRank with 1<=familyRank<=dim.", "PrimeRemainderNearPowerBound; PrimeRemainderCofinalNearScale", "High"),
 ("F1", "Uniform arithmetic", "Verify bounded reflection and residual-formula readback", "G1", "Original scans and bounded compiler present", "Reflection relates each fixed bounded syntax tree to the existing principal/retained formula with all shifts verified; reuse the original scans.", "BoundedSyntax; RetainedStrictLeftReport; CountedDiskPrincipalRawReport", "Moderate"),
 ("F2", "Uniform arithmetic", "Freeze finite source data and valid-code predicate", "G1", "Several source codecs present", "All dimensions, coefficient words, character ordinals and source layout become numerical data of fixed PR programs.", "Terminal/Source; Terminal/Rows; HeckeColength", "Moderate"),
 ("F3", "Uniform arithmetic", "Internal source coefficient reduction", "F2", "Standard-model reduction present", "An object derivation proves the leading-coefficient/shortening recurrence on every valid bounded profile.", "TerminalSourceBorelFiniteRows; TerminalSourceFamilyTable", "High"),
 ("F4", "Uniform arithmetic", "Uniform source basis and original marking-search success", "F3", "Numeral success present", "A free-variable Prf PRAAx derivation of the original search-result formula, with computed witness-code bounds.", "TerminalSourceDiagramComputedSearch", "High"),
 ("A1", "Local construction", "Short projected columns with exact integrality", "F4", "Finite local APIs present", "One compiled table of original projected columns with source readback, local valuation bounds and denominator support.", "HeckeColength; Terminal/Comparison", "High"),
 ("A2", "Local construction", "Exact local colength and original coefficient weight", "A1", "Partial source connection", "Local determinant/index losses sum to the exact prime-remainder terms used by terminalComparisons.", "HeckeColength; Terminal/Comparison", "High"),
 ("B1", "Rank construction", "Bounded translate/family enumeration", "F4,G2", "Source selection available externally", "A total PR enumeration with proved bounds covering the required source translates, not only an arbitrary family.", "Terminal/Source; source New/LowerBound", "High"),
 ("B2", "Rank construction", "Source-specific large-rank family", "B1", "Required producer", "Prove the near-full-rank fraction and simultaneous translate cost (#translates)*sourceDim <= 3*targetDim*logB on the same selected family, in cleared arithmetic.", "TerminalSignedComparison; source MainInequality", "High"),
 ("C0", "Source height", "Finite algebraicity or adequate elimination", "F2", "Source all-embedding argument remains", "Present the actual global scalar with proved algebraicity, degree/height/support and nonzero norm, or prove an internal elimination theorem that yields the same sharp height input.", "HeightLe.nonneg_of_one; TerminalLongFormBudget", "Very high"),
 ("C1", "Long construction", "Generic finite support and regular twists", "F4", "Partial finite infrastructure", "For supplied coefficient data in the fixed F2 representation, bound the twist family and local places; prove every omitted prime has zero local cost. C2 specializes after C0.", "source FitTwistsExist; Terminal/Completion", "High"),
 ("C2", "Long construction", "Long integral completion and source height", "C0,C1,B2", "Required producer", "Specialize C1 to the actual scalar/norm identified by C0; prove integral completion and sharp global height for the same original family.", "source LongForms; Terminal/Comparison", "High"),
 ("C3", "Covolume", "Represent one shared squared covolume", "A2,C2", "Named comparison APIs present", "Read the identical Gram/determinant expression in both bounds, with positive denominator and rank guards.", "TerminalWeightedGramNamedCovolume", "High"),
 ("C4", "Covolume", "Uniform terminalComparisons producer", "C3,P2,P3", "Consumer present", "Derive exact rank, upper/lower volume and 10*(eu+el)<=r*loss at the selected far cutoff and shared center.", "TerminalNamedCovolumeComparison; PrimeRemainderPairedNearBound", "High"),
 ("P1", "Prime supply", "Unconditional fixed-base prime-window availability", "G1", "allAvailable premise remains", "Derive literal allAvailable uniformly in the actual free conductor/base; track fixed-base near-one bounds and avoid dependence on unfinished GRH.", "PrincipalLevelPrimeWindowScan; PrimeWindowReal/Nonreal modules", "High"),
 ("P2", "Prime supply", "Complete principal level at the selected cutoff", "P1,P3", "Conditional construction present", "Instantiate unconditional window supply at the selected cutoff and construct the principal level on the already frozen place list.", "PrimeRemainderCofinalPrincipalLevel; BehrendSelectedOriginalPlaces", "High"),
 ("P3", "Signed selection", "Specialize shared-window selector to original sources", "G1", "paired_integer_window present", "Reuse the existing near-scale fixed places, freeze their ratio and selector clocks, and prove all source/scale guards for the original paired selector.", "PrimeRemainderPairedIntegerWindow", "Moderate"),
 ("P4", "Near estimate", "Close the cofinal remainder estimate", "C4,P3,G2", "Conditional estimate present", "Remove terminal/source producer hypotheses; retain explicit t-dependent cutoffFloor and exponent slack.", "PrimeRemainderCofinalNearScale", "High"),
 ("M0", "Early feasibility", "Audit original-clock margin payments", "G1", "Exact schedules and payment receivers present", "Compute the candidate loss against original counted floors at both cutoffs; reject coarse character-product caps when the growing-modulus obstruction applies.", "CountedGridResolutionTerm; RetainedReportVertexMinimum", "Moderate"),
 ("ZP", "Analytic pilot", "Finite continuation and certified pole-witness interface", "G1,F1", "Finite step receiver present", "Prove a free-variable finite implication on the actual positive quadrature and coded bad box; isolate every remaining positivity, twist, and source-identity input.", "PrimeRemainderPositiveLaplaceFiniteStep; source Criterion", "High"),
 ("Z0", "Zero exclusion", "Bounded good auxiliary quadratic-twist supply", "G1", "Separate from principal-level supply", "Prove a PR bound and uniform success for a prime in the prescribed residue class whose twists of all original characters have the required half-strip certificates; or an equivalent finite density contradiction with those guards.", "source QuadraticTwist; Criterion; OneSidedBound", "Very high"),
 ("Z1", "Zero exclusion", "Finite pole-detection contradiction", "P4,Z0,ZP", "Research obligation", "A rational bad-box witness contradicts the actual finite remainder inequality at a proved PR cutoff; supply every positivity, twist, coverage and source-identity premise isolated by ZP, leaving only public arithmetic guards.", "source OneSidedBound; finite Disk/Euler/Contours", "Very high"),
 ("Z2", "Zero exclusion", "Original root-clearance production and counted-margin reuse", "Z1", "Remainder, vertex cap and bin marks present", "Produce the actual root-clearance inputs; reuse paid principal remainder/circle cap and nonprincipal cap/mark theorems, preserving their original polynomials.", "CountedDisk and GeneratedVertexNormSamples interfaces", "Very high"),
 ("Z3", "Zero exclusion", "Original-schedule adequacy or verified revised receiver", "Z2,M0", "Must be proved", "Prove vertex-to-chart-node/exact-clearance-bit routing and signed-bin-to-stored-vertex alignment; do not substitute principalAt for leftCertificateBit. Any changed schedule must repay downstream errors.", "CountedGridResolutionTerm; OneSidedReportScaleTerms", "High"),
 ("R1", "Principal reports", "Uniform principal reports or original certificate bits", "Z3,F1", "Root-clearance/remaining-node producer open", "Supply computedPowerReport at both cutoffs, or prove the exact leftCertificateBit consumed by the older receiver; root clearance or principalAt alone is insufficient without an additional bridge.", "CountedDiskPrincipalAllModuliRealReport.computedPowerReport", "High"),
 ("R2", "Retained reports", "Uniform remaining retained vertex minima", "Z3,F1", "Open residual producer", "Every live retained squared norm is at least 1/D^2 at the scheduled stored samples; handle empty block separately.", "RetainedStrictLeftReport.remainingOutsideWideOrdinate", "High"),
 ("R3", "Assembly", "Uniform residual-report input", "R1,R2", "Exact receiver present", "One two-free-variable derivation proves the exact four residual reports, or the exact four accepted bits, for each eligible divisor; use the corresponding receiver.", "RetainedCharacterPerronGRHEndpoint", "Moderate"),
 ("R4", "Assembly", "Closed literal GRH derivation", "R3", "Endpoint application present", "A declaration with exactly Prf PRAAx [] RiemannIPRA.GRH and no outer mathematical assumptions.", "grh_of_reports_with_computed_principal; grh_of_shifted_report_certificates", "Low after R3"),
 ("S1", "Interpretation", "Program-to-log and higher-layer comparison", "G1", "Proposed bridge", "Derive real-cutoff O_m(sqrt(x)*log(x)^2) dyadic gaps for the character-product Chebyshev sum from the literal sentence.", "RootCount; FactorBudget; StandardReading", "Moderate"),
 ("S2", "Interpretation", "Dyadic Mellin pole exclusion", "S1", "Proposed bridge", "Prove the (2^s-2)/s transform identity and exclusion of zero poles in 1/2<Re(s)<1 without importing Main.", "New independent semantic module", "Moderate"),
 ("S3", "Interpretation", "Conventional Dirichlet GRH consequence", "S2", "Proposed bridge", "Apply character reflection, imprimitive-factor reading and independent boundary nonvanishing.", "Independent analytic statement", "Moderate"),
 ("S4", "Interpretation", "Exact semantic converse by numeral endpoints", "G1", "Existing zero-free and numeral consumers", "Assumed usual GRH gives ReportBoxesZeroFree, both literal numeral branches, then naturalTerms_sound and grh_reading; no internal omega-rule.", "LiteralCharacterBoundsOfZeroFree; StandardReading", "Moderate; parallel semantic task"),
 ("V1", "Validation", "Final statement and axiom audit", "R4", "Required final gate", "Rebuild, print full declaration/type, expand target, check allowed axioms and absence of residual section variables.", "Final module and Checks/Axioms", "Engineering"),
 ("V2", "Validation", "Independent kernel replay and interpretation audit", "V1,S3,S4", "Required release evidence", "Replay actual final proof closure with a compatible checker; independently review both planned semantic directions and their import boundary.", "Both pinned toolchains", "Engineering"),
 ("V3", "Validation", "Optional portable native certificate export", "V1", "Separate engineering project", "Define trace format, export/reconstruct and replay fixed proof; do not confuse native existence transfer with a serializer.", "NativeBiInterpretation; existing checkers", "Optional"),
]


def tex(s: str) -> str:
    replacements = {"\\":r"\textbackslash{}", "&":r"\&", "%":r"\%", "$":r"\$", "#":r"\#", "_":r"\_", "{":r"\{", "}":r"\}", "~":r"\textasciitilde{}", "^":r"\textasciicircum{}"}
    return "".join(replacements.get(c,c) for c in s)


def main():
    (ROOT / "artifacts").mkdir(exist_ok=True)
    (ROOT / "figures").mkdir(exist_ok=True)
    (ROOT / "generated").mkdir(exist_ok=True)
    columns = ["id","stream","task","depends_on","starting_status","acceptance","starting_interfaces","risk"]
    records = [dict(zip(columns, row)) for row in TASKS]
    with (ROOT / "artifacts/work_packages.csv").open("w",newline="") as f:
        w=csv.DictWriter(f,fieldnames=columns); w.writeheader(); w.writerows(records)
    (ROOT / "artifacts/work_packages.json").write_text(json.dumps(records,indent=2)+"\n")
    row_end = chr(92) * 2
    lines = [r"\small",r"\begin{longtable}{P{0.055\textwidth}P{0.18\textwidth}P{0.12\textwidth}P{0.52\textwidth}}",r"\toprule", "ID & Work package & Depends on & Acceptance criterion " + row_end, r"\midrule\endfirsthead",r"\toprule", "ID & Work package & Depends on & Acceptance criterion " + row_end, r"\midrule\endhead",r"\bottomrule\endfoot"]
    for rec in records:
        lines.append(tex(rec["id"])+" & "+tex(rec["task"])+" & "+tex(rec["depends_on"] or "--")+" & "+tex(rec["acceptance"])+" "+row_end)
    lines += [r"\end{longtable}",r"\normalsize"]
    (ROOT / "generated/work_packages.tex").write_text("\n".join(lines)+"\n")
    dot = '''digraph Completion {
 graph [rankdir=TB, bgcolor="white", pad="0.16", nodesep="0.20", ranksep="0.25", fontname="DejaVu Sans", fontsize=11];
 node [shape=box, style="rounded,filled", fontname="DejaVu Sans", fontsize=11, margin="0.12,0.09", color="#D6A863", fillcolor="#FFF2D9", fontcolor="#19364C"];
 edge [color="#64798A", arrowsize=0.7];
 source [label="Analytic source argument\nReference mathematics", fillcolor="#EDF1F5", color="#9DAAB5"];
 algebra [label="Uniform source algebra\nBasis, columns, local index"];
 places [label="Unconditional prime supply\nFixed admissible places"];
 determinant [label="Same selected-family determinant\nLower + upper covolume"];
 windows [label="Shared signed cutoff\nCofinal near estimate\nPresent with producer premises", fillcolor="#E3F1EE", color="#529287"];
 twist [label="Good quadratic twist\nPrescribed residue class"];
 exclusion [label="Finite zero exclusion\nQuantitative lower margins"];
 principal [label="Principal residual reports\nAt N and 2N"];
 retained [label="Retained residual reports\nAt N and 2N"];
 receiver [label="Reports → harmonic gaps\n→ ratios → arithmetic sentence\nReceiver present in source", fillcolor="#E3F1EE", color="#529287"];
 literal [label="Closed arithmetic derivation\nPrf PRAAx [] GRH"];
 semantic [label="Independent interpretation\nDyadic Mellin bridge"];
 usual [label="Conventional Dirichlet GRH\nMeaning + validation", fillcolor="#DBE8F3", color="#46779D"];
 algebraicity [label="Actual scalar algebraicity\\nFinite presentation or elimination"];
 feasibility [label="Early budget and finite-pole pilots"];
 source -> algebra [style=dashed]; source -> places [style=dashed]; source -> algebraicity [style=dashed];
 algebraicity -> determinant; feasibility -> exclusion;
 algebra -> determinant; determinant -> windows; places -> windows;
 source -> twist [style=dashed]; windows -> exclusion; twist -> exclusion; exclusion -> principal; exclusion -> retained;
 principal -> receiver; retained -> receiver; receiver -> literal;
 literal -> usual; semantic -> usual;
 {rank=same; algebra; places;} {rank=same; principal; retained;} {rank=same; literal; semantic;}
}'''
    dotpath = ROOT / "figures/completion_dependencies.dot"
    dotpath.write_text(dot)
    for ext in ("pdf","svg","png"):
        subprocess.run(["dot",f"-T{ext}",str(dotpath),"-o",str(ROOT / f"figures/completion_dependencies.{ext}")],check=True)
    print(json.dumps({"work_packages":len(records),"figure":"figures/completion_dependencies.pdf"}))


if __name__ == "__main__": main()
