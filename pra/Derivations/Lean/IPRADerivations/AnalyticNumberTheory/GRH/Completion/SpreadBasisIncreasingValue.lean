import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortExpansion

/-! # Evaluate the retained coefficient table at an arbitrary label assignment

Use the same radix and padded width as the expansion certificate. The
original diagram code bounds all the selected labels, independently of
the particular increasing filling.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingAction (monomialColumn value_dot)
open GaussianRationalMatrixFiniteSums (scalarDot)
open SourceCoefficientReductionPivotLayout (columnsLabelRange columnLabelRange columnLabelRangeAt)
open TerminalDiagramRadix (diagramDegree diagramRadix diagramLabelCount marked_column_height
  marked_label_lt_count marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (diagramPolynomials subst_diagramPolynomials increasingFillings)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable coefficient_table_at
  degree_le_common_left)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon)
open TerminalFillingProductAction (retainedFillingCount)
open TerminalFillingTraceLabelCounts (traceHeightSum full_trace_height_sum)
open TerminalNullFrame.MinorSubst (fillingValue)
open TerminalNullFrame.MonomialValue (filling_value)
open TerminalReferenceGram (count)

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

theorem diagram_labels (D P d r i : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] columnsLabelRange (entry (diagramPolynomials D P d r) i) d (diagramLabelCount D) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj, hr, hc] with [hi] using [subst_diagramPolynomials]
  have h := marked_column_height (Syn.shift (Syn.shift (Syn.shift D)))
    (Syn.shift (Syn.shift (Syn.shift P))) _ _ _ _ hi hj
  exact marked_label_lt_count _ _ _ _ _ _ _ _ hi hj
    (lt_congr (.eqRefl _) h hr) (lt_congr (.eqRefl _) h hc)

theorem increasing_value (D w d N i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N) :
    Γ ⊢[PRAAx] fillingValue w (entry (increasingPolynomials D d) i) d ≐ scalarDot
      (increasing D d) (monomialColumn w (diagramRadix D d) N (width D d)) (width D d) i zero := by
  have h := (full_trace_height_sum (Γ := Γ) (entry (increasingPolynomials D d) i) d).eqTrans
    (marked_degree_eq D (increasingFillings D d) d _ i hi)
  exact filling_table_value _ w d (succ (diagramDegree D d)) N _ _ i hi labels
    (le_congr h.eqSymm (.eqRefl _) (le_succ_self _))
    (degree_le_common_left _ (marked D d) _ _ _ (count D d) _ hi)

theorem increasing_value_diagram (D w d i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] fillingValue w (entry (increasingPolynomials D d) i) d ≐ scalarDot
      (increasing D d) (monomialColumn w (diagramRadix D d) (diagramLabelCount D) (width D d))
        (width D d) i zero :=
  increasing_value D w d _ i hi (diagram_labels D (increasingFillings D d) d _ i hi)

#print axioms filling_table_value
#print axioms diagram_labels
#print axioms increasing_value
#print axioms increasing_value_diagram

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
