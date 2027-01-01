import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SourceCoefficientReductionPivotSeed

/-! An empty product of filling spaces has exactly one retained row.
The row's constant coefficient survives at every common horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticDivision (qone)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingPolynomialRows (coefficientTable coefficient_table_at)
open SourceCoefficientReductionPivotSeed (zeroHeights zero_height_coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_rows (F : PTm n) :
    Γ ⊢[PRAAx] retainedFillingCount F zero ≐ one :=
  GaussianFillingAction.empty_rows F

theorem empty_coefficient (F b R H : PTm n) (h : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] cell (coefficientTable F b zero R H) zero zero ≐ qone := by
  refine (coefficient_table_at F b zero R H zero zero h (zero_le H)).eqTrans ?_
  refine zero_height_coefficient _ b zero ?_
  unfold zeroHeights
  ipra_enter [hj]
  exact lt_zero_absurd _ hj

#print axioms empty_rows
#print axioms empty_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalReferenceGram
