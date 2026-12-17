# `Analysis/Polynomials/Valuations`

Back to [`Analysis/Polynomials/README.md`](../README.md) and [`Analysis/README.md`](../../README.md).

This directory contains **1 Lean module** (`LeanProofs.IPRA.Analysis.Polynomials.Valuations`). It provides constructive valuation theory inside iPRA (`Prf PRAAx`), outside `GRH/` with zero `GRH` imports.

## Modules

- [`ExtendedRationalValuation.lean`](ExtendedRationalValuation.lean) — extended nonnegative rational valuations $\mathbb{Q}_{\ge 0} \cup \{\infty\}$ represented inside iPRA via `pairT flag (pairT num denPred)`:
  - **Section 0 (`valIte`)**: Primitive-recursive conditional branch helper on natural flags.
  - **Section 1 (Codes, Order & Equivalence)**: `valFin`, `valInf`, `valZero`, `valOne`, `valNum`, `valDen`, `valIsFin`, `valIsInf`, total/decidable order (`valLE`, `valLT`, `valEq`, `valLE_refl`, `valLE_trans`, `valLE_total`, `valLE_or_valLT`, `valLT_trans`), cross-multiplication characterizations, and boolean reflection (`valLEBool`, `valEqBool`).
  - **Section 2 (Arithmetic & Lattice)**: `valAdd`, `valNatMul`, `valMul`, `valMin`, `valMax`, with commutativity, associativity, identities, monotonicity, strict monotonicity on finite arguments, cancellation, and distribution laws.
  - **Section 3 (Finite Valuation Sums, Splitting & Fubini Swap)**: `valSum`, congruences, monotonicity, strict sum comparison (`valSum_lt_of_lt`), single-term isolation (`valSum_single_hit`), index splitting (`valSum_split_at`, `valSum_le_add_split`, `valSum_shift_split`), and finite double-sum swapping (`valSum_swap`).
  - **Section 4 (Constructive Bounded Extrema & Search)**: `valArgmin` (`valArgmin_lt`, `valArgmin_le`, `valArgmin_strict_before`, `valArgmin_avg_le`), `valArgmax` (`valArgmax_lt`, `valArgmax_ge`, `valArgmax_avg_ge`), and `valFirstLE` (`valFirstLE_le`, `valFirstLE_minimal`, `valFirstLE_of_sum_le`, `valFirstLE_of_sum_lt`).
