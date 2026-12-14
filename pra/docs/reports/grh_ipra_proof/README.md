# Dirichlet GRH in iPRA: Architecture, Existing Derivations, and Completion Roadmap

Back to [`pra/docs/reports/README.md`](../README.md).

**PDF:** [`report.pdf`](report.pdf) | **Source:** [`report.tex`](report.tex)

## What this report covers

This unified document describes both the existing Lean formalization under [`pra/Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/`](../../../Derivations/Lean/IPRADerivations/AnalyticNumberTheory/GRH/README.md) and the remaining work needed to prove the existence of a closed, unconditional derivation `Prf PRAAx [] RiemannIPRA.GRH` (since `Prf` is a Lean `Prop`, proving existence in Lean's classical metatheory suffices without necessarily constructing an explicit proof term, though it remains distinct from truth in `ℕ` alone). Each mathematical subsystem is covered once — presenting what is proved, by which methods, and what remains open — so new Lean commits update a single place.

- **Pinned revision:** `22f696fb31ca` (8 December 2026; 2,928 Lean files in the GRH subtree, including 313 in `GRH/Completion`).
- **Key checked frontiers:**
  - *Report branch:* `RetainedMeshFloorGoal.grh_of_mesh_floors` derives `Prf PRAAx [] RiemannIPRA.GRH` from four finite-mesh polynomial floors (`SourceNodeFloor` and `RetainedMeshFloor` at $N$ and $2N$).
  - *Determinant / cofinal branch:* `TerminalScalarReduction.near_bound_of_scalar` reduces the cofinal prime-remainder estimate to one scalar inequality `T ≤ W + 10 U`; the uniform source basis (`SourceCoefficientReductionUniqueSource`), fixed-base prime supply (`PrimeWindowTowerFinalSupply`), and course-of-values cyclotomic program discriminant rows (`CyclotomicProgramCyclotomicLevel`) are proved.
  - *Zero-exclusion continuation:* `BlockGridPole.chosen_pole_contradiction` discharges all six base-datum guards of `BlockCoverPole`, `WideCapAssembly.wide_pole_contradiction` derives chart overlap from a radius-32 germ cap, and `ChartRecentringGuard` + `ChartRecentringCoefficients.coefficient_pole_contradiction` discharge the truncation guard and reduce `chartRecentring` to `coefficientRecentring`.
  - *Semantic equivalence:* `SemanticForward.literal_grh_iff_dirichlet_grh` proves the biconditional with conventional Dirichlet GRH in the standard model, independently of `grh/Lean/grh`.
- **Work packages:** 37 packages tracked in [`artifacts/work_packages.csv`](artifacts/work_packages.csv) and [`artifacts/work_packages.json`](artifacts/work_packages.json) (14 done, 3 partly done, 10 reduced to named hypotheses, 10 open).

For live progress beyond the pinned revision, see [`pra/Derivations/GRH-CLAIMS.md`](../../../Derivations/GRH-CLAIMS.md).

## Addendum of 12 to 14 December 2026

The body of the report is still pinned to `22f696fb31ca`. A final section, [`sections/addendum.tex`](sections/addendum.tex), is pinned to commit `fc322da93` and has its own links to that commit. It records:

- where the body is out of date (first target `RiemannIPRA.RH`, source census, later CM-jet and lattice modules);
- the state of the RH milestone in one table (sentence, means of existence, exactness of the reduction, criteria, the open step of each route, truth in the natural numbers, the judgment), and what the sentence means: it is true in the natural numbers exactly when Mathlib's `RiemannHypothesis` holds (`SemanticEquivalenceOrdinary.literal_rh_iff_riemannHypothesis`), and the judgment holds exactly when that hypothesis holds and the matrix holds at every nonstandard element of every countable model (`OrdinaryHypothesisDerivability.derivable_iff_riemannHypothesis`);
- the second route, root exclusion (`RHRootGuardExclusion.rh_of_root_exclusion`), with the unconditional exclusion of roots of ordinate at most 1/16 and the contour form `WeightedContourChartPrincipal.rh_of_chart_frontier_principal`; and a map of the local estimate under construction for the determinant route (`TerminalNull...`, `TerminalJet...`), with the ledger's own statement that the determinant estimate is open;
- a stand-alone axiom audit of the modules that state the means of existence (`Checks/ExistenceMeans.lean`);
- what has to be proved, namely that a derivation exists, and the means this allows, each with the library theorem that provides it: choices in the metatheory, classical logic through the negative translation, reasoning in each maximal consistent extension (`TerminalMaximalContext.of_maximal`), truth in all countable models (`ModelCompleteness.pra_of_models`), truth at numerals, and a threshold that is not computed (`OrdinaryDerivability.rh_of_eventual`, `derivable_iff`); and what it does not allow (truth of a universal sentence does not give its derivability);
- the ordinary RH milestone and its checked endpoints, `rh_of_scalar11` and `rh_of_local` (along with the post-pin non-uniform maximal-consistent-context criterion `OrdinaryInvolutionBounded.rh_of_local_scalars`), whose witnesses remain open, and the criterion of 13 December, `OrdinaryInvolutionBounded.rh_of_determinant_witnesses`, which asks in each generated model for one of two determinant claims and for no orbit sample;
- the fields used by the lattice route, `K = Q(sqrt(-d))` and `E = K(zeta)`, with the reference citations, and the integer trace form of one summand as a Kronecker product (paper-level), with the checked instance for `d = 9239`, the modules that now build on it, the prime powers and totient of the ordinary conductor, and the discriminant condition of the row tests, with the argument and the modules that now prove it for the conductor lattice, and the modules that compute the local data at a split prime;
- the producers of the scalar witness: the signed height producer `TerminalSignedProducer.scalar_short`, whose inputs have producers, and the product-formula interface, reduced to the greedy data and four hypotheses on the long completion; with a correction of earlier versions;
- a table of predicates that the derivations assume and never conclude, computed by `scripts/open_predicates.py`, with a correction of its first version (`scripts/frontier.py` lists, for one theorem, the statements that conclude each hypothesis, with `--fields` does the same for the membership conditions of a structure, and with `--open` lists everything a criterion asks for, following nested structures);
- the fragments checked after the pin that bear on work packages A1-A2 and B2;
- seven modules of 14 December that bound the determinant of `Yᵀ H Y` by caps on column norms and derive from the bound the size bound `under` that the criterion `rh_of_gram_norms` asks for and the product comparison that `rh_of_reserved_ceilings` asks for (`RationalGramFrame.framed_hadamard`, `RationalGramHadamard.gram_hadamard`, `RationalGramBound.fraction_bounded`, `RationalGramDiagonal.certified_bounded`, `RationalGramCertificate.factored_bounded`, `TerminalDeterminantGramCap.certified_under`, `TerminalDeterminantGramCeiling.certified_ceiling`). They were compiled here. The two criteria that use them and the caps for an actual family are open;
- the second review, [`rh_ipra_frontier`](../rh_ipra_frontier/README.md) (14 December): what it changes, what of it was checked here and what was not.

The addendum changes the status of no work package, so the registry under `artifacts/` and the generated tables are unchanged. The check scripts read `\cmod`, `\cdecl` and `\src`; the addendum uses the separate macros `\amod`, `\adecl` and `\asrc`, which `scripts/check_addendum_refs.py` checks against the checkout: the file exists, the cited name occurs in it, and a line range lies within the file.

## Layout

| Path | Contents |
|---|---|
| [`report.tex`](report.tex), [`report.pdf`](report.pdf) | Main XeLaTeX driver and compiled PDF. |
| `sections/` | 12 unified section files covering executive overview, status, foundations, arithmetic target, certificates/contours, report branch, source/Hecke, determinant branch, zero exclusion, semantic equivalence, roadmap/validation, and appendices. |
| `generated/` | Generated LaTeX tables (`work_package_status.tex`, `work_packages.tex`). |
| `artifacts/` | Machine-readable work-package registry (`work_packages.csv`, `work_packages.json`) and anchor check records. |
| `figures/` | Family import heatmap (`family_imports.*`); architectural and status diagrams are rendered natively via TikZ in the LaTeX source. |
| `scripts/` | Registry builder (`build_plan_artifacts.py`), anchor and completion-reference verifiers (`check_source_anchors.py`, `check_completion_refs.py`), source census (`audit_sources.py`), and expository arithmetic checks. `open_predicates.py` lists predicates that are assumed and never concluded (used by the addendum). |
| [`verification/`](verification/README.md) | Recipe (`CheckExistingEndpoints.lean`, `reproduce_lean_checks.sh`) for printing endpoint types and axioms in Lean. |
| `build.sh` | Regenerates tables, optionally checks source anchors and completion refs against a checkout, and compiles `report.pdf` with XeLaTeX. |
