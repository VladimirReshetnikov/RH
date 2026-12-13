import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariablePrefix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFillingColumns

/-! Evaluate every labelled filling under a single bound on its total number of boxes. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalFiniteProduct (product_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon filling_horizon_succ)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open private fold_succ from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingPolynomialProduct
open MinorSubst (fillingValue subst_fillingValue evaluateBody evaluate_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_step (w T N F r i : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F r r) T) (hi : Γ ⊢[PRAAx] lt i r)
    (ih : Γ ⊢[PRAAx] value w (succ T) N (fillingPolynomial F (succ T) i)
      (fillingHorizon F (succ T) i) ≐ fillingValue w F i) :
    Γ ⊢[PRAAx] value w (succ T) N (fillingPolynomial F (succ T) (succ i))
      (fillingHorizon F (succ T) (succ i)) ≐ fillingValue w F (succ i) := by
  have bounds := filling_column_labels F r N i labels hi
  refine (value_congr _ _ _ (fold_succ _ _ _) (filling_horizon_succ _ _ _)).eqTrans ?_
  refine (adjoin_value w T N F i (entry F i) (prefix_labels F r N i labels hi) bounds
    (prefix_room F r T i radix hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (product_succ evaluateBody i (pairT w F)).eqSymm
  exact qmul_congr ih ((minor_value w T N _ bounds (filling_column_height F r T i radix hi)).eqTrans
    (evaluate_at w F i).eqSymm)

theorem filling_value (w T N F r : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum F r r) T) :
    Γ ⊢[PRAAx] value w (succ T) N (fillingPolynomial F (succ T) r)
      (fillingHorizon F (succ T) r) ≐ fillingValue w F r := by
  ipra_induct_upto r using [subst_value,subst_fillingPolynomial,subst_fillingHorizon,subst_fillingValue]
  · exact empty_value _ _ _ _
  · ipra_step [ih,hi] with [labels,radix] using [subst_value,subst_fillingPolynomial,
      subst_fillingHorizon,subst_fillingValue,subst_columnsLabelRange,subst_traceHeightSum]
    exact filling_step _ _ _ _ _ _ labels radix hi ih

#print axioms filling_step
#print axioms filling_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
