# Dirichlet GRH in iPRA (Work in Progress)

Back to [`AnalyticNumberTheory/README.md`](../README.md) and [`IPRADerivations/README.md`](../../README.md).

This directory contains the **work-in-progress formalization of Dirichlet's Generalized Riemann Hypothesis inside intuitionistic primitive recursive arithmetic (iPRA)** (**11,445 Lean modules** on 20 December 2026, namespace `LeanProofs.IPRA.AnalyticNumberTheory.GRH`).

The target is a Lean proof of the proposition:

```lean
Prf PRAAx [] RiemannIPRA.GRH
```

for the literal arithmetic sentence `RiemannIPRA.GRH` defined in [`../Riemann/Hypotheses.lean`](../Riemann/Hypotheses.lean) (expressing a quantitative dyadic prime-product bound for all moduli and cutoffs). Because `Prf` is a Lean `Prop`, we only need to prove in Lean (under `[propext, Classical.choice, Quot.sound]`) that an iPRA derivation *exists* — we do not necessarily need to construct an explicit or computable proof term (distinct from standard-model truth `NaturalSentenceHolds` in `ℕ`, which does not by itself rule out nonstandard models/extensions). The standalone classical/Mathlib proof in [`grh/Lean/grh/`](../../../../../../grh/Lean/grh/README.md) serves as a **read-only mathematical reference** and is not imported here.

## Ordinary RH in iPRA

The active milestone is `Prf PRAAx [] RiemannIPRA.RH`, the existence of an iPRA derivation of ordinary RH. **It is not proved.** State on 13 December 2026:

**What the sentence means.** `RiemannIPRA.RH` is true in the standard natural numbers exactly when Mathlib's `RiemannHypothesis` holds ([`SemanticEquivalenceOrdinary.literal_rh_iff_riemannHypothesis`](Completion/SemanticEquivalenceOrdinary.lean)), so a derivation would imply the hypothesis ([`SemanticForwardOrdinary.riemannHypothesis_of_derivation`](Completion/SemanticForwardOrdinary.lean)).

**When a derivation exists.** The judgment holds if and only if the sentence holds in every countable model of the axioms ([`OrdinaryModelDerivability.derivable_iff_models`](Completion/OrdinaryModelDerivability.lean)); if and only if its matrix holds at the query of every generated model whose cutoff dominates the query ([`OrdinaryDominantDerivability`](Completion/OrdinaryDominantDerivability.lean), `derivable_iff_dominant_queries`); and if and only if `RiemannHypothesis` holds and the matrix holds at every nonstandard element of every countable model ([`OrdinaryHypothesisDerivability.derivable_iff_riemannHypothesis`](Completion/OrdinaryHypothesisDerivability.lean)). The means that make such existence arguments available are audited on their own in [`Checks/ExistenceMeans.lean`](../../Checks/ExistenceMeans.lean).

The [general model criterion](../../Foundations/ModelCriteria.lean) applies to the universal closure of any quantifier-free formula. The [ordinary RH](Completion/OrdinaryModelDerivability.lean) and [Dirichlet GRH](Completion/DirichletModelDerivability.lean) criteria specialize it to one and two variables.

**Two routes, both open.**

1. *Scalar and determinant route.* [`OrdinaryInvolutionBounded.rh_of_scalar11`](Primes/Progressions/OrdinaryInvolutionScalarEndpoint.lean) reduces the judgment to two guarded derivations of the eleven-unit scalar estimate. Later criteria weaken the witness: per maximal consistent extension ([`rh_of_local_scalars`](Primes/Progressions/OrdinaryInvolutionLocalScalar.lean)), per generated model with one of two determinant claims ([`OrdinaryQueryDeterminant.rh_of_determinant_witnesses`](Completion/OrdinaryQueryDeterminant.lean)), or as a finite list of cases proved directly in iPRA ([`OrdinaryQueryDeterminantCases.rh_of_determinant_cases`](Completion/OrdinaryQueryDeterminantCases.lean)). The local estimate meant to supply the determinant claim is under construction in the `TerminalNull*` and `TerminalJet*` modules of [`Completion/`](Completion/README.md); the ledger states that the determinant estimate is open. The plan in the last thirteen sections of the report [`grh_ipra_proof`](../../../../../docs/reports/grh_ipra_proof/README.md) takes the criterion `rh_of_local_norms` as the target and orders the remaining work in nine items; since then [`OrdinaryQueryValuationNorms`](Completion/OrdinaryQueryValuationNorms.lean) (`rh_of_valuation_norms`) computes the per-prime row from the proposed norm, so that what remains at each query is one nonzero rational norm with its archimedean bound, the rank fraction and the net inequality for that norm's own valuation row. The [Gram criterion](Completion/OrdinaryQueryGramNorms.lean) computes the norm from a metric and basis, then derives the net inequality from local certificates and [four estimates on the same price schedule](Completion/TerminalDeterminantValuationNet.lean). The [maximum height](Completion/OrdinaryQueryMaximum.lean) is determined by the exact valuation row and the dimensions. The [integer tests](Completion/OrdinaryQueryCeilings.lean) give a necessary bound and a sufficient one with a single unit of rounding room.
2. *Root-exclusion route.* [`RHRootGuardExclusion.rh_of_root_exclusion`](Completion/RHRootGuardExclusion.lean) derives the judgment from the exclusion, at two cutoffs, of a crossed root of the principal split to the right of the cut. Roots with `|Im s| ≤ 1/16` are excluded unconditionally ([`OrdinaryPrimePowerRootOrdinate`](Primes/Progressions/OrdinaryPrimePowerRootOrdinate.lean), `crossed_root_ordinate_gt_sixteenth`), so only higher roots remain ([`OrdinaryPrimePowerHighOrdinate`](Primes/Progressions/OrdinaryPrimePowerHighOrdinate.lean), `rh_of_high_root_exclusion`). The contour form of the same route asks for one proposition of twelve conjuncts ([`WeightedContourChartPrincipal`](Completion/WeightedContourChartPrincipal.lean), `rh_of_chart_frontier_principal`), which the root exclusions imply ([`WeightedContourChartExclusion`](Completion/WeightedContourChartExclusion.lean)). The exclusion above `1/16` is open.

The [RH milestone in the ledger](../../../../GRH-CLAIMS.md#the-rh-milestone) traces the checked reductions; Section 23 of the report [`grh_ipra_proof`](../../../../../docs/reports/grh_ipra_proof/README.md) tabulates the state.

## Essential documentation

| Document | Role |
|---|---|
| [`grh_ipra_proof`](../../../../../docs/reports/grh_ipra_proof/README.md) | Unified architecture guide and completion roadmap covering existing derivations, the `Completion` modules (313 at its pin of 8 December; an addendum covers the later ones), all 37 work packages, and the current frontier. |
| [`GRH-CLAIMS.md`](../../../../GRH-CLAIMS.md) | Live obligation-by-obligation and module-by-module status ledger, kept current with the code. |
| [`grh/Lean/grh/GUIDE.md`](../../../../../../grh/Lean/grh/GUIDE.md) | Reading guide to the complete classical Lean 4 + Mathlib GRH proof (read-only reference). |

## Current architecture and frontier

No closed, hypothesis-free declaration of type `Prf PRAAx [] RiemannIPRA.GRH` exists yet. The development is organized around two major conditional assemblies, a staged continuation link, and a standard-model equivalence (full details in [`grh_ipra_proof`](../../../../../docs/reports/grh_ipra_proof/README.md)):

1. **Report branch (report receiver → literal GRH):** `RetainedMeshFloorGoal.grh_of_mesh_floors` (factoring through `RetainedCharacterPerronGRHEndpoint.grh_of_reports_with_computed_principal`) derives `Prf PRAAx [] RiemannIPRA.GRH` from **four finite-mesh polynomial floors** (`SourceNodeFloor` and `RetainedMeshFloor` at cutoffs $N$ and $2N$). Everything between those four finite-node bounds and the literal GRH sentence is checked.
2. **Determinant / cofinal branch (main inequality → prime-remainder estimate):** `TerminalScalarReduction.near_bound_of_scalar` reduces the cofinal prime-remainder estimate (`near_bound_with_computed_places`) to **one scalar inequality** `T ≤ W + 10 U`, while the prime supply (`PrimeWindowTowerFinalSupply.tower_supply`), uniform source basis (`SourceCoefficientReductionUniqueSource.source_search_result_closed`), and monic-divisor discriminant rows (`CyclotomicRowsDivisorLevel.selected_level_at_integer_divisor`) are proved.
3. **Zero-exclusion continuation:** `BlockCoverPole.block_pole_contradiction` connects the cofinal estimate (through `T ≤ W + 10 U`) into staged continuation on a scale block, and `WideCapAssembly.wide_pole_contradiction` derives consecutive chart overlap from a germ cap on the disk of radius 32.
4. **Semantic equivalence (standard model):** `SemanticForward.literal_grh_iff_dirichlet_grh` proves in ordinary Lean mathematics that `RiemannIPRA.GRH` holds in $\mathbb{N}$ if and only if Mathlib's Dirichlet L-functions have no zeros with $\operatorname{Re}(s) > 1/2$ (this is a semantic theorem, not an object derivation of GRH). `SemanticEquivalenceOrdinary` states the equivalence one modulus at a time and, for `RiemannIPRA.RH`, with Mathlib's `RiemannHypothesis`.
5. **Open mathematical core:** proving the four finite-mesh floors, proving the scalar determinant inequality (lifted-column caps, second-moment spread selection, and long-completion/height bounds), and closing the remaining zero-exclusion obligations (good quadratic twist, `chartRecentring`, truncation guard, germ inputs, pole test, cross-block windows, and root-clearance routing).

## The 13 subdirectories (families)

| Family | Lean files | Mathematical responsibility |
|---|---:|---|
| [`Arithmetic/`](Arithmetic/README.md) | 71 | Finite counting/algebra, polynomial factor budgets, residue words, Gaussian arithmetic, and exact identities supporting the target and finite analysis. |
| [`Certificates/`](Certificates/README.md) | 22 | Arithmetic target receivers, accepted-report and zero-free-box interfaces, and explicit standard-model margin theorems. |
| [`ChangedLevel/`](ChangedLevel/README.md) | 70 | Generated character transport between dividing moduli, literal Euler corrections, common meshes/resolutions, and report-margin transfer. |
| [`Characters/`](Characters/README.md) | 123 | Finite character tables, exact exponent codes, generated retained ordinals, Machin phase arithmetic, sampled roots, and quantitative separation. |
| [`Completion/`](Completion/README.md) | 8,798 | Completion-frontier modules: semantic equivalence, unconditional prime supply, uniform source basis, monic-divisor discriminant rows, report mesh-floor reductions, terminal scalar reduction, spread selection, and block-covered / wide-cap finite continuation. |
| [`Contours/`](Contours/README.md) | 357 | Finite rational grids, side and rectangle decompositions, logarithmic-derivative integrals, pole/winding contributions, report schedules, and error bounds. |
| [`Disk/`](Disk/README.md) | 131 | Finite root-count and margin arithmetic, Poisson and Mercator components, counted-disk certificates, and principal-character real-region reports. |
| [`Euler/`](Euler/README.md) | 129 | Finite prime-power tables, reciprocal and Euler-factor estimates, sample comparisons, and scheduled right-line bounds. |
| [`Evaluators/`](Evaluators/README.md) | 473 | Primitive-recursive principal, nonprincipal, quadratic, and quartic evaluators, Taylor tables/tails, Horner samples, clocks, and analytic reading comparisons. |
| [`HeckeColength/`](HeckeColength/README.md) | 266 | Local residue algebras, source coordinates, carrying matrices, bounded Smith elimination, determinant/exponent invariants, and realized factorizations. |
| [`Perron/`](Perron/README.md) | 71 | Finite scalar kernels, paired closures, averaged sums, literal common meshes, residue contributions, and prescribed schedules. |
| [`Primes/`](Primes/README.md) | 703 | Prime-product and progression reductions, harmonic comparators, report-to-GRH assembly (`RetainedCharacterPerronGRHEndpoint`), paired windows, cofinal scales, and remainder estimates. |
| [`Terminal/`](Terminal/README.md) | 231 | Finite source families, rows and fillings, local-to-global carrying constructions, rank/height/covolume comparisons, and exact terminal arithmetic. |
