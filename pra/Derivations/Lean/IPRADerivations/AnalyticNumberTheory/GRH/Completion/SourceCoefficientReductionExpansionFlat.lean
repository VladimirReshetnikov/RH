import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionExpansionRows

/-!
# The per-row statement for fillings without boxes

The base of the induction on the row count for the per-row statement
`SourceCoefficientReductionExpansionRows.rowExpansion`: in the seed table the only nonempty cell has
all heights zero, and a filling all of whose columns have height zero has the constant polynomial
one.

Proved, for arbitrary terms in an arbitrary context:

* `flat_coefficients_equal`: two fillings whose first `d` columns have height zero
  (`zeroHeights`) have the same coefficient at every degree, at every radix;
* `same_row_of_flat`: hence the row of such a filling in one coefficient table and the row of such
  a filling in another coefficient table at the same horizon have the same canonical cells;
* `row_expansion_of_flat`: if the table `G` has a row `0` and the rows `F[i]` and `G[0]` are such
  fillings, then the row `i` of the coefficient table of `F` is a combination of the rows of the
  coefficient table of `G`: it is the row `0`.

The hypotheses that the two rows have height zero in every column are stated explicitly; they are
not derived here from a diagram.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionFlat

open_ipra
open LeanProofs.ConciseIPRA.PTm (succ)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalLowCoefficientConvolution (exponent_outside)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode recode_congr)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SourceCoefficientReductionExpansionRows (sameRow rowExpansion row_expansion_of_member)
open SourceCoefficientReductionPivotProduct (prefixCoefficient prefix_coefficient_congr)
open SourceCoefficientReductionPivotSeed (zeroHeights subst_zeroHeights zero_height_horizon zero_height_coefficient)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two fillings whose first `d` columns have height zero have the same coefficients: both
polynomials are the constant one. -/
theorem flat_coefficients_equal (F G b d e : PTm n) (hF : Γ ⊢[PRAAx] zeroHeights F d)
    (hG : Γ ⊢[PRAAx] zeroHeights G d) :
    Γ ⊢[PRAAx] prefixCoefficient F b d e ≐ prefixCoefficient G b d e := by
  refine .orE (lt_or_le zero e) ?_ ?_
  · have outF := exponent_outside (Γ := lt zero e :: Γ) (TerminalFillingPolynomialProduct.fillingPolynomial F b d)
      (TerminalFillingPolynomialProduct.fillingHorizon F b d) e
      (lt_congr (zero_height_horizon F b d hF.wk).eqSymm (.eqRefl e) Prf.hyp0)
    have outG := exponent_outside (Γ := lt zero e :: Γ) (TerminalFillingPolynomialProduct.fillingPolynomial G b d)
      (TerminalFillingPolynomialProduct.fillingHorizon G b d) e
      (lt_congr (zero_height_horizon G b d hG.wk).eqSymm (.eqRefl e) Prf.hyp0)
    exact outF.eqTrans outG.eqSymm
  · have he : le e zero :: Γ ⊢[PRAAx] e ≐ zero := le_antisymm Prf.hyp0 (zero_le e)
    exact (prefix_coefficient_congr F b d he).eqTrans
      ((zero_height_coefficient F b d hF.wk).eqTrans
        ((zero_height_coefficient G b d hG.wk).eqSymm.eqTrans (prefix_coefficient_congr G b d he.eqSymm)))

private theorem flat_cell (F G b d R N H i t e : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (ht : Γ ⊢[PRAAx] lt t N)
    (hF : Γ ⊢[PRAAx] zeroHeights (entry F i) d) (hG : Γ ⊢[PRAAx] zeroHeights (entry G t) d)
    (he : Γ ⊢[PRAAx] le e H) :
    Γ ⊢[PRAAx] cell (coefficientTable F b d R H) i e ≐ cell (coefficientTable G b d N H) t e :=
  (coefficient_table_at F b d R H i e hi he).eqTrans
    ((flat_coefficients_equal (entry F i) (entry G t) b d e hF hG).eqTrans
      (coefficient_table_at G b d N H t e ht he).eqSymm)

/-- The rows of two fillings without boxes, in two coefficient tables at the same horizon, have the
same canonical cells. -/
theorem same_row_of_flat (F G b d R N H i t : PTm n) (hi : Γ ⊢[PRAAx] lt i R) (ht : Γ ⊢[PRAAx] lt t N)
    (hF : Γ ⊢[PRAAx] zeroHeights (entry F i) d) (hG : Γ ⊢[PRAAx] zeroHeights (entry G t) d) :
    Γ ⊢[PRAAx] sameRow (coefficientTable F b d R H) (coefficientTable G b d N H) (succ H) i t := by
  unfold sameRow
  ipra_enter [hj] with [hi, ht, hF, hG] using [subst_coefficientTable, subst_zeroHeights, subst_entry,
    ConciseIPRA.PTm.subst_succ]
  exact recode_congr (flat_cell _ _ _ _ _ _ _ _ _ (var 0) hi ht hF hG (Order.le_of_lt_succ hj))

/-- The base case of the per-row statement: if the rows `F[i]` and `G[0]` are fillings without
boxes and `G` has a row `0`, the row `i` of the coefficient table of `F` is a combination of the
rows of the coefficient table of `G`. -/
theorem row_expansion_of_flat (F G b d R N H i : PTm n) (hN : Γ ⊢[PRAAx] lt zero N)
    (hi : Γ ⊢[PRAAx] lt i R) (hF : Γ ⊢[PRAAx] zeroHeights (entry F i) d)
    (hG : Γ ⊢[PRAAx] zeroHeights (entry G zero) d) :
    Γ ⊢[PRAAx] rowExpansion (coefficientTable F b d R H) (coefficientTable G b d N H) R (succ H) N i :=
  row_expansion_of_member _ _ R (succ H) N zero i hN hi (same_row_of_flat F G b d R N H i zero hi hN hF hG)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionExpansionFlat
