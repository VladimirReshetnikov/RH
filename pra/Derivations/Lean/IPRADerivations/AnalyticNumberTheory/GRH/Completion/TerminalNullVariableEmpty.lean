import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableSplit

/-! The empty filling evaluates to the unit for arbitrary slot values. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteProduct (product_zero)
open GaussianRationalSyntheticDivision (qone_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon empty_filling_horizon)
open private fold_zero from
  IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialProduct
open MinorSubst (fillingValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem empty_value (w b N F : PTm n) :
    Γ ⊢[PRAAx] value w b N (fillingPolynomial F b zero) (fillingHorizon F b zero) ≐
      fillingValue w F zero := by
  refine (value_congr w b N (fold_zero F b) (empty_filling_horizon F b)).eqTrans ?_
  refine Prf.eqTrans ?_ (product_zero MinorSubst.evaluateBody (pairT w F)).eqSymm
  exact (value_singleton _ _ _ _).eqTrans (recode_eq _ qone_canonical)

#print axioms empty_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
