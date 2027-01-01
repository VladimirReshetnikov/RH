import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalNullVariableFilling
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalFillingPolynomialRows

/-! # Evaluating a padded coefficient table of products of minors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (monomialColumn value_dot)
open GaussianRationalMatrixFiniteSums (scalarDot)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open TerminalNullFrame.MinorSubst (fillingValue)
open TerminalNullFrame.MonomialValue (filling_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_table_value (F w d T N r H i : PTm n) (hi : Γ ⊢[PRAAx] lt i r)
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry F i) d N)
    (radix : Γ ⊢[PRAAx] le (traceHeightSum (entry F i) d d) T)
    (bound : Γ ⊢[PRAAx] le (fillingHorizon (entry F i) (succ T) d) H) :
    Γ ⊢[PRAAx] fillingValue w (entry F i) d ≐ scalarDot
      (coefficientTable F (succ T) d r H) (monomialColumn w (succ T) N (succ H)) (succ H) i zero := by
  refine (filling_value w T N _ _ labels radix).eqSymm.eqTrans
    (value_dot _ _ _ _ _ _ _ _ (Order.succ_le_succ bound) ?_)
  ipra_enter [hj] with [hi] using [subst_coefficientTable, subst_fillingPolynomial, subst_fillingHorizon]
  exact coefficient_table_at _ _ _ _ _ _ _ hi (Order.le_of_lt_succ hj)

#print axioms filling_table_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
