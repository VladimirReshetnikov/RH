# `Analysis/Polynomials/Valuations`

Back to [`Analysis/Polynomials/README.md`](../README.md) and [`Analysis/README.md`](../../README.md).

This directory contains **9 Lean modules** (`LeanProofs.IPRA.Analysis.Polynomials.Valuations`). It provides constructive valuation theory inside iPRA (`Prf PRAAx`), outside `GRH/` with zero `GRH` imports.

## Modules

- [Synthetic division](NewtonDeflation.lean) with a high remainder lowers the last minimizing index. [A Newton coefficient](NewtonCoefficientBound.lean) must therefore have small valuation.
- [Consecutive divided differences](DividedDifferenceComparison.lean) transfer the bound to an evaluation. [At a prime-power radius](PrimePowerDividedDifferences.lean) the summed denominator cost can be made at most 1/C under the local grid conditions.

- [One valuation drop](PrimePowerGaussDrop.lean) bounds the loss from a large last minimizing index when the denominator doubles.
- [Dyadic blocks](PrimePowerGaussBlocks.lean) make the total loss exceed the initial bound if every level fails.
- [Bounded search](PrimePowerGaussSearch.lean) selects a level with a small last minimizing index and a short Newton segment.

- [`ExtendedRationalValuation.lean`](ExtendedRationalValuation.lean) — extended nonnegative rational valuations $\mathbb{Q}_{\ge 0} \cup \{\infty\}$ represented inside iPRA via `pairT flag (pairT num denPred)`:
  - **Section 0 (`valIte`)**: Primitive-recursive conditional branch helper on natural flags.
  - **Section 1 (Codes, Order & Equivalence)**: `valFin`, `valInf`, `valZero`, `valOne`, `valNum`, `valDen`, `valIsFin`, `valIsInf`, total/decidable order (`valLE`, `valLT`, `valEq`, `valLE_refl`, `valLE_trans`, `valLE_total`, `valLE_or_valLT`, `valLT_trans`), cross-multiplication characterizations, and boolean reflection (`valLEBool`, `valEqBool`).
  - **Section 2 (Arithmetic & Lattice)**: `valAdd`, `valNatMul`, `valMul`, `valMin`, `valMax`, with commutativity, associativity, identities, monotonicity, strict monotonicity on finite arguments, cancellation, and distribution laws.
  - **Section 3 (Finite Valuation Sums, Splitting & Fubini Swap)**: `valSum`, congruences, monotonicity, strict sum comparison (`valSum_lt_of_lt`), single-term isolation (`valSum_single_hit`), index splitting (`valSum_split_at`, `valSum_le_add_split`, `valSum_shift_split`), and finite double-sum swapping (`valSum_swap`).
  - **Section 4 (Constructive Bounded Extrema & Search)**: `valArgmin` (`valArgmin_lt`, `valArgmin_le`, `valArgmin_strict_before`, `valArgmin_avg_le`), `valArgmax` (`valArgmax_lt`, `valArgmax_ge`, `valArgmax_avg_ge`), and `valFirstLE` (`valFirstLE_le`, `valFirstLE_minimal`, `valFirstLE_of_sum_le`, `valFirstLE_of_sum_lt`).
- [`GaussValuationSpecialization.lean`](GaussValuationSpecialization.lean) — constructive Gauss valuation, Newton polygon slope geometry, ultrametric Gauss's Lemma, specialization, and $p$-adic instantiation inside iPRA:
  - **Section 0 (`valMinOver` & `valArgminLast`)**: Generic bounded minimum and largest-index minimizing search over `ℚ≥0 ∪ {∞}`, plus strict addition/cancellation helpers.
  - **Section 1 (Gauss Valuation & Extremal Indices)**: `gaussWeight`, `gaussVal`, `gaussMinIdx`, `gaussMaxIdx`, `gaussSegLen`, strict dominance outside the minimizing segment, and unique-minimum criteria.
  - **Section 2 (Newton Polygon Slope Geometry)**: Slope monotonicity, shift invariance, supporting-line inequalities, and slope-break bracketing (`gaussMaxIdx(s₂) ≤ gaussMinIdx(s₁)` for $s_1 < s_2$).
  - **Section 3 (Ultrametric Gauss's Lemma)**: Cauchy product convolution (`cauchyMask`, `cauchyTermVal`, `cauchyMin`), additivity of `gaussMinIdx`, `gaussMaxIdx`, and `gaussSegLen`, and linear factor formulas.
  - **Section 4 (Specialization, Root-Slope Theorem & Averaging)**: `gauss_specialize_ge`, `gauss_specialize_eq_of_unique`, `gauss_root_implies_slope_break`, and finite-family averaging / slack bounds (`gauss_family_sum_le`, `gauss_family_avg_min_witness`, `gauss_family_avg_max_witness`, `gauss_family_sum_le_split_upper`, `gauss_family_pointwise_slack`).
  - **Section 5 (Concrete $p$-Adic & Integer Polynomial Instantiation)**: `padicExtVal`, coded integer operations (`zCode*`, `zPadicExtVal`), polynomial evaluation (`zPolyEval`, `zPolyHomEval`), and Cauchy product multiplicativity (`zPolyCauchyCoeff`).
