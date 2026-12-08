#!/usr/bin/env python3
"""Build the unified work-package registry and LaTeX status tables.

Uses Python's standard library only.
"""
from pathlib import Path
import csv
import json

ROOT = Path(__file__).resolve().parents[1]
STATUS_COMMIT = "22f696fb31ca5f396fe728952001dacb638a5bd5"

TASKS = [
 ("G0", "Baseline", "Pin and build both projects", "", "Record both toolchains/manifests, build logs, and axiom reports at the pinned commit.", "Repository root and grh/Lean/grh", "Engineering"),
 ("G1", "Baseline", "Freeze the literal target and uniform input", "G0", "A reviewed target alias and exact expanded residual formula; no changed constants, free variables, or object hypotheses.", "RetainedCharacterPerronGRHEndpoint; Hypotheses", "Low"),
 ("G2", "Baseline", "Resolve ambient rank versus selected family rank", "G1", "Generalize power/cofinal wrappers to independent familyRank with 1<=familyRank<=dim while preserving the old specialization as a corollary.", "PrimeRemainderNearPowerBound; PrimeRemainderCofinalNearScale", "High"),
 ("F1", "Uniform arithmetic", "Verify bounded reflection and residual-formula readback", "G1", "Reflection relates each fixed bounded syntax tree to the existing principal/retained formula with all shifts verified; reuse the original scans.", "BoundedSyntax; RetainedStrictLeftReport; CountedDiskPrincipalRawReport", "Moderate"),
 ("F2", "Uniform arithmetic", "Freeze finite source data and valid-code predicate", "G1", "All dimensions, coefficient words, character ordinals and source layout become numerical data of fixed PR programs.", "Terminal/Source; Terminal/Rows; HeckeColength", "Moderate"),
 ("F3", "Uniform arithmetic", "Internal source coefficient reduction", "F2", "An object derivation proves the leading-coefficient/shortening recurrence on every valid bounded profile.", "TerminalSourceBorelFiniteRows; TerminalSourceFamilyTable", "High"),
 ("F4", "Uniform arithmetic", "Uniform source basis and original marking-search success", "F3", "A free-variable Prf PRAAx derivation of the original search-result formula, with computed witness-code bounds.", "TerminalSourceDiagramComputedSearch", "High"),
 ("A1", "Local construction", "Short projected columns with exact integrality", "F4", "One compiled table of original projected columns with source readback, local valuation bounds and denominator support.", "HeckeColength; Terminal/Comparison", "High"),
 ("A2", "Local construction", "Exact local colength and original coefficient weight", "A1", "Local determinant/index losses sum to the exact prime-remainder terms used by terminalComparisons.", "HeckeColength; Terminal/Comparison", "High"),
 ("B1", "Rank construction", "Bounded translate/family enumeration", "F4,G2", "A total PR enumeration with proved bounds covering the required source translates, not only an arbitrary family.", "Terminal/Source; source New/LowerBound", "High"),
 ("B2", "Rank construction", "Source-specific large-rank family", "B1", "Prove the near-full-rank fraction and simultaneous translate cost (#translates)*sourceDim <= 3*targetDim*logB on the same selected family, in cleared arithmetic.", "TerminalSignedComparison; source MainInequality", "High"),
 ("C0", "Source height", "Finite algebraicity or adequate elimination", "F2", "Present the actual global scalar with proved algebraicity, degree/height/support and nonzero norm, or prove an internal elimination theorem that yields the same sharp height input.", "HeightLe.nonneg_of_one; TerminalLongFormBudget", "Very high"),
 ("C1", "Long construction", "Generic finite support and regular twists", "F4", "For supplied coefficient data in the fixed F2 representation, bound the twist family and local places; prove every omitted prime has zero local cost. C2 specializes after C0.", "source FitTwistsExist; Terminal/Completion", "High"),
 ("C2", "Long construction", "Long integral completion and source height", "C0,C1,B2", "Specialize C1 to the actual scalar/norm identified by C0; prove integral completion and sharp global height for the same original family.", "source LongForms; Terminal/Comparison", "High"),
 ("C3", "Covolume", "Represent one shared squared covolume", "A2,C2", "Read the identical Gram/determinant expression in both bounds, with positive denominator and rank guards.", "TerminalWeightedGramNamedCovolume", "High"),
 ("C4", "Covolume", "Uniform terminalComparisons producer", "C3,P2,P3", "Derive exact rank, upper/lower volume and 10*(eu+el)<=r*loss at the selected far cutoff and shared center.", "TerminalNamedCovolumeComparison; PrimeRemainderPairedNearBound", "High"),
 ("P1", "Prime supply", "Unconditional fixed-base prime-window availability", "G1", "Derive literal allAvailable uniformly in the actual free conductor/base; track fixed-base near-one bounds and avoid dependence on unfinished GRH.", "PrincipalLevelPrimeWindowScan; PrimeWindowReal/Nonreal modules", "High"),
 ("P2", "Prime supply", "Complete principal level at the selected cutoff", "P1,P3", "Instantiate unconditional window supply at the selected cutoff and construct the principal level on the already frozen place list, identifying the field discriminant.", "PrimeRemainderCofinalPrincipalLevel; BehrendSelectedOriginalPlaces", "High"),
 ("P3", "Signed selection", "Specialize shared-window selector to original sources", "G1", "Reuse the existing near-scale fixed places, freeze their ratio and selector clocks, and prove all source/scale guards for the original paired selector.", "PrimeRemainderPairedIntegerWindow", "Moderate"),
 ("P4", "Near estimate", "Close the cofinal remainder estimate", "C4,P3,G2", "Remove terminal/source producer hypotheses; retain explicit t-dependent cutoffFloor and exponent slack.", "PrimeRemainderCofinalNearScale", "High"),
 ("M0", "Early feasibility", "Audit original-clock margin payments", "G1", "Compute the candidate loss against original counted floors at both cutoffs; reject coarse character-product caps when the growing-modulus obstruction applies.", "CountedGridResolutionTerm; RetainedReportVertexMinimum", "Moderate"),
 ("ZP", "Analytic pilot", "Finite continuation and certified pole-witness interface", "G1,F1", "Prove a free-variable finite implication on the actual positive quadrature and coded bad box; isolate every remaining positivity, twist, and source-identity input.", "PrimeRemainderPositiveLaplaceFiniteStep; source Criterion", "High"),
 ("Z0", "Zero exclusion", "Bounded good auxiliary quadratic-twist supply", "G1", "Prove a PR bound and uniform success for a prime in the prescribed residue class whose twists of all original characters have the required half-strip certificates; or an equivalent finite density contradiction with those guards.", "source QuadraticTwist; Criterion; OneSidedBound", "Very high"),
 ("Z1", "Zero exclusion", "Finite pole-detection contradiction", "P4,Z0,ZP", "A rational bad-box witness contradicts the actual finite remainder inequality at a proved PR cutoff; supply every positivity, twist, coverage and source-identity premise isolated by ZP, leaving only public arithmetic guards.", "source OneSidedBound; finite Disk/Euler/Contours", "Very high"),
 ("Z2", "Zero exclusion", "Original root-clearance production and counted-margin reuse", "Z1", "Produce the actual root-clearance inputs; reuse paid principal remainder/circle cap and nonprincipal cap/mark theorems, preserving their original polynomials.", "CountedDisk and GeneratedVertexNormSamples interfaces", "Very high"),
 ("Z3", "Zero exclusion", "Original-schedule adequacy or verified revised receiver", "Z2,M0", "Prove vertex-to-chart-node/exact-clearance-bit routing and signed-bin-to-stored-vertex alignment; do not substitute principalAt for leftCertificateBit. Any changed schedule must repay downstream errors.", "CountedGridResolutionTerm; OneSidedReportScaleTerms", "High"),
 ("R1", "Principal reports", "Uniform principal reports or original certificate bits", "Z3,F1", "Supply computedPowerReport at both cutoffs, or prove the exact leftCertificateBit consumed by the older receiver.", "CountedDiskPrincipalAllModuliRealReport.computedPowerReport", "High"),
 ("R2", "Retained reports", "Uniform remaining retained vertex minima", "Z3,F1", "Every live retained squared norm is at least 1/D^2 at the scheduled stored samples; handle empty block separately.", "RetainedStrictLeftReport.remainingOutsideWideOrdinate", "High"),
 ("R3", "Assembly", "Uniform residual-report input", "R1,R2", "One two-free-variable derivation proves the exact four residual reports for each eligible divisor.", "RetainedCharacterPerronGRHEndpoint", "Moderate"),
 ("R4", "Assembly", "Closed literal GRH derivation", "R3", "A declaration with exactly Prf PRAAx [] RiemannIPRA.GRH and no outer mathematical assumptions.", "grh_of_reports_with_computed_principal; RetainedMeshFloorGoal.grh_of_mesh_floors", "Low after R3"),
 ("S1", "Interpretation", "Program-to-log and higher-layer comparison", "G1", "Derive real-cutoff O_m(sqrt(x)*log(x)^2) dyadic gaps for the character-product Chebyshev sum from the literal sentence.", "RootCount; FactorBudget; StandardReading", "Moderate"),
 ("S2", "Interpretation", "Dyadic Mellin pole exclusion", "S1", "Prove the (2^s-2)/s transform identity and exclusion of zero poles in 1/2<Re(s)<1 without importing Main.", "SemanticForwardMellin", "Moderate"),
 ("S3", "Interpretation", "Conventional Dirichlet GRH consequence", "S2", "Apply character reflection, imprimitive-factor reading and independent boundary nonvanishing.", "SemanticForward", "Moderate"),
 ("S4", "Interpretation", "Exact semantic converse by numeral endpoints", "G1", "Assumed usual GRH gives ReportBoxesZeroFree, both literal numeral branches, then naturalTerms_sound and grh_reading; no internal omega-rule.", "LiteralCharacterBoundsOfZeroFree; StandardReading", "Moderate"),
 ("V1", "Validation", "Final statement and axiom audit", "R4", "Rebuild, print full declaration/type, expand target, check allowed axioms and absence of residual section variables.", "Final module and Checks/Axioms", "Engineering"),
 ("V2", "Validation", "Independent kernel replay and interpretation audit", "V1,S3,S4", "Replay actual final proof closure with a compatible checker; independently review both semantic directions and their import boundary.", "Both pinned toolchains", "Engineering"),
 ("V3", "Validation", "Optional portable native certificate export", "V1", "Define trace format, export/reconstruct and replay fixed proof; do not confuse native existence transfer with a serializer.", "NativeBiInterpretation; existing checkers", "Optional"),
]

STATUS = {
 "G0": ("partly", "Each completion module was compiled individually with Lean 4.32.0 and its main theorems checked with `#print axioms`. No full library build or reference-project build is recorded here."),
 "G1": ("done", "`CompletionInput.uniformReportInput_iff` (by `Iff.rfl`) and the four local goals; `CompletionPointwise` opens their bounded scans."),
 "G2": ("done", "The power and cofinal wrappers take an independent `familyRank` with `1 <= familyRank <= dim` (`near_bound_with_computed_places`); the old specialization is `near_bound_at_auxiliary_rank`."),
 "F1": ("done", "`CompletionPointwise.retained_of_vertices`, `principal_of_nodes`; `PrincipalSourceFloorNode.computed_power_node_eq` reads the principal node test as thirteen guards ending in `nodeFloor`."),
 "F2": ("done", "`SourceCoefficientReductionInputs` defines `sourceInputsValid`; `SourceCoefficientReductionCellDiagram` gives the diagram and fibres of a table cell as terms."),
 "F3": ("done", "`SourceCoefficientReductionPivotProduct.product_top_coefficient` and `SourceCoefficientReductionUniqueClass.class_uniqueness`."),
 "F4": ("done", "`SourceCoefficientReductionUniqueSource.source_search_result_closed`: one closed derivation, all six inputs quantified in the object language."),
 "A1": ("reduced", "`ShortSideCapClass.cap_of_class_caps`, `ShortSideCapProjected.cap_of_projected_caps`. Open: caps on lifted columns (`classCaps`, `chainCaps`, packet bounds)."),
 "A2": ("reduced", "`ShortSideCapBudget.short_budget_of_identification`; `EffectiveIndexBound.effective_product_le`. Open: `columnIdentification` and the lattice-index bound."),
 "B1": ("reduced", "`SpreadSelectionDecay` treats selected ranks as a program `rho(k)`. Open: no translate enumeration and no such program is constructed (`rankSequence`)."),
 "B2": ("reduced", "`SpreadWeightLogNear.near_selection_of_first_step` proves rank fraction, `1 <= r <= dim`, translate count, and the logarithm inequality (`near_log_enough`). Open: `spreadShare` (second-moment theorem)."),
 "C0": ("open", "Named as `scalarFullRank` in `TerminalJoinCeiling`. No presentation of the actual scalar exists."),
 "C1": ("open", "Named as `denominatorCoverage`, `primeCertificates`, `finiteCapsPositive`. In the reference proof, regular twists rest on Selmer groups and Galois representations."),
 "C2": ("open", "Named as `archimedeanRootCap`, `finitePlaceBudget`. `EffectiveIndexPayment.index_charge_pay` pays the index charge from the translate count."),
 "C3": ("reduced", "`TerminalJoinComparison.terminal_at_short_halves`, `TerminalJoinNamedCovolume.near_bound_of_named_covolume`: both routes reach the literal formula. Open: one named real with both a floor and a cap."),
 "C4": ("reduced", "`TerminalScalarReduction`: `terminalComparisons` is equivalent to one scalar inequality `T <= W + 10 U` (`terminal_of_scalar`, `scalar_of_terminal`). Open: that inequality."),
 "P1": ("done", "`PrimeWindowTowerFinalSupply.tower_supply` (no hypothesis) and `principal_norm_above_cutoff`."),
 "P2": ("done", "`SelectedLevelFinalPrime.selected_level_at_pi_bracket` removes supply hypotheses; `CyclotomicProgramTable.cyclotomicRow` computes `Phi_{q1}` by course-of-values recursion, `CyclotomicProgramDivisorLevel` removes the cofactor hypothesis, and `CyclotomicProgramCyclotomicLevel.selected_level_at_cyclotomic_program` leaves only two exactness hypotheses (`cyclotomicDegree` and `zeroRemainder`)."),
 "P3": ("done", "Present in the tree: `paired_integer_window` at the original sources with the computed places."),
 "P4": ("reduced", "`TerminalScalarReduction.near_bound_of_scalar`: only the scalar inequality of C4 remains."),
 "M0": ("partly", "`PrincipalSourceFloor` matches the comparator's exact threshold; `RetainedCountedMarginStored.stored_margin` pays the counted resolution for retained characters; `RetainedMeshFloorLipschitz` provides a fine mesh via coefficient caps (a Cauchy estimate would shrink it)."),
 "ZP": ("done", "`ActualLaplaceStep.clocked_disk_agreement`, `ActualLaplacePole.actual_pole_contradiction` at the actual quadrature; every remaining input is a named hypothesis."),
 "Z0": ("open", "Nothing in iPRA beyond table arithmetic. The reference proof has two non-effective steps."),
 "Z1": ("partly", "`BlockGridPole.chosen_pole_contradiction` discharges all six base-datum guards of `BlockCoverPole`; `WideCapAssembly.wide_pole_contradiction` derives chart overlap from a radius-32 germ cap; `ChartRecentringGuard.truncation_on_schedule` discharges `truncationGuard` and `ChartRecentringCoefficients.coefficient_pole_contradiction` reduces `chartRecentring` to `coefficientRecentring`. Open: `coefficientRecentring`, germ inputs, pole test, cross-block windows, P4, Z0."),
 "Z2": ("open", "`RetainedVertexCapGoal.root_count` and `remainder_lower` hold without hypothesis; the root clearance itself has no producer."),
 "Z3": ("open", "`PrincipalSourceFloor` and `RetainedMeshFloorNode` fix the exact finite-mesh floor targets at displaced chart nodes."),
 "R1": ("reduced", "`PrincipalSourceFloor.principal_goals_of_source_floor`. Open: `SourceNodeFloor` at `N` and `2N`."),
 "R2": ("reduced", "`RetainedMeshFloorGoal.vertex_goal_of_mesh_floor` reduces the retained contract through `RetainedSourceClearanceGoal.RetainedSourceFloor` and `RetainedVertexCapGoal` to finitely many mesh nodes. Open: `RetainedMeshFloor` at `N` and `2N`."),
 "R3": ("reduced", "`RetainedMeshFloorGoal.grh_of_mesh_floors` (and `CompletionFrontier.grh_of_floors_and_guards`, `RetainedSourceClearanceFrontier.grh_of_four_floors`): the closed judgment from four finite-mesh polynomial floors."),
 "R4": ("open", "No declaration of type `Prf PRAAx [] RiemannIPRA.GRH` without hypotheses exists."),
 "S1": ("done", "`SemanticForwardChebyshev.dyadic_gap_bound`."),
 "S2": ("done", "`SemanticForwardMellin.lProduct_ne_zero_of_dyadic_isBigO`."),
 "S3": ("done", "`SemanticForward.dirichlet_grh_of_literal_grh`."),
 "S4": ("done", "`SemanticConverse.literal_grh_of_dirichlet_grh`; `SemanticForward.literal_grh_iff_dirichlet_grh` is the biconditional."),
 "V1": ("open", "Waits for R4."),
 "V2": ("open", "No kernel replay. The two semantic directions were checked by compilation only."),
 "V3": ("open", "Not started."),
}
STATUS_LABEL = {"done": "Done", "partly": "Partly", "reduced": "Reduced", "open": "Open"}


def tex(s: str) -> str:
    replacements = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#", "_": r"\_", "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}
    return "".join(replacements.get(c, c) for c in s)


def tex_note(s: str) -> str:
    parts = s.split("`")
    out = []
    for i, part in enumerate(parts):
        out.append("\\code{" + part + "}" if i % 2 else tex(part))
    return "".join(out)


def main():
    (ROOT / "artifacts").mkdir(exist_ok=True)
    (ROOT / "generated").mkdir(exist_ok=True)
    columns = ["id", "stream", "task", "depends_on", "acceptance", "starting_interfaces", "risk"]
    records = [dict(zip(columns, row)) for row in TASKS]
    missing = [r["id"] for r in records if r["id"] not in STATUS]
    assert not missing and len(STATUS) == len(records), missing
    for rec in records:
        rec["status"], rec["status_note"] = STATUS[rec["id"]]
    columns = columns + ["status", "status_note"]
    with (ROOT / "artifacts/work_packages.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=columns)
        w.writeheader()
        w.writerows(records)
    (ROOT / "artifacts/work_packages.json").write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8", newline="\n")

    row_end = chr(92) * 2
    lines = [
        r"\small",
        r"\begin{longtable}{P{0.055\textwidth}P{0.19\textwidth}P{0.11\textwidth}P{0.525\textwidth}}",
        r"\toprule",
        "ID & Work package & Depends on & Acceptance criterion " + row_end,
        r"\midrule\endfirsthead",
        r"\toprule",
        "ID & Work package & Depends on & Acceptance criterion " + row_end,
        r"\midrule\endhead",
        r"\bottomrule\endfoot",
    ]
    for rec in records:
        lines.append(tex(rec["id"]) + " & " + tex(rec["task"]) + " & " + tex(rec["depends_on"] or "--") + " & " + tex(rec["acceptance"]) + " " + row_end)
    lines += [r"\end{longtable}", r"\normalsize"]
    (ROOT / "generated/work_packages.tex").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")

    status_lines = [
        r"\small",
        r"\begin{longtable}{P{0.05\textwidth}P{0.19\textwidth}P{0.10\textwidth}P{0.56\textwidth}}",
        r"\toprule",
        "ID & Work package & Status & Checked result and what remains " + row_end,
        r"\midrule\endfirsthead",
        r"\toprule",
        "ID & Work package & Status & Checked result and what remains " + row_end,
        r"\midrule\endhead",
        r"\bottomrule\endfoot",
    ]
    for rec in records:
        status_lines.append(tex(rec["id"]) + " & " + tex(rec["task"]) + " & \\status{" + STATUS_LABEL[rec["status"]] + "} & " + tex_note(rec["status_note"]) + " " + row_end)
    status_lines += [r"\end{longtable}", r"\normalsize"]
    (ROOT / "generated/work_package_status.tex").write_text("\n".join(status_lines) + "\n", encoding="utf-8", newline="\n")

    counts = {k: sum(1 for r in records if r["status"] == k) for k in STATUS_LABEL}
    print(json.dumps({"work_packages": len(records), "status_commit": STATUS_COMMIT, "status_counts": counts}))


if __name__ == "__main__":
    main()
