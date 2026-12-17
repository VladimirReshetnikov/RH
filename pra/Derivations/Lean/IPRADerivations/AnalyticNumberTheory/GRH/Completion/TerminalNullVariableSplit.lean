import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableAddress

/-! The filling prefix and the next minor are separately homogeneous.
Their degrees add to the number of boxes, so adjoining a column with
room in the radix preserves multiplicative evaluation. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.KroneckerDegrees (word_of_counts subst_word)
open GaussianRationalHorner (qmul subst_qzero)
open GaussianRationalLowCoefficientConvolution (subst_exponentCoefficient)
open GaussianRationalPolynomialProduct (product)
open SourceCoefficientReductionPivotLayout (columnsLabelRange subst_columnsLabelRange)
open SourceCoefficientReductionPivotPrefix (columnMinor columnDegree subst_columnMinor subst_columnDegree)
open TerminalBorderingCofactorCoefficient (retainedLabelRange subst_retainedLabelRange)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem minor_homogeneous (T N c : PTm n)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (room : Γ ⊢[PRAAx] le (sndT c) T) :
    Γ ⊢[PRAAx] homogeneous (columnMinor c (succ T)) (columnDegree c (succ T)) T N (sndT c) := by
  ipra_enter [hi,live] with [bounds,room] using [homogeneous,subst_columnDegree,subst_columnMinor,
    subst_retainedLabelRange,subst_exponentCoefficient,subst_qzero,subst_word]
  have a := minor_address _ _ _ _ bounds (Common.le_of_lt_succ hi) live
  exact word_of_counts _ _ _ _ _ a.andE₁ a.andE₂ room

theorem filling_homogeneous (T N F r : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (room : Γ ⊢[PRAAx] le (traceHeightSum F r r) T) :
    Γ ⊢[PRAAx] homogeneous (fillingPolynomial F (succ T) r) (fillingHorizon F (succ T) r)
      T N (traceHeightSum F r r) := by
  ipra_enter [_hi,live] with [labels,room] using [homogeneous,subst_fillingHorizon,
    subst_fillingPolynomial,subst_traceHeightSum,subst_columnsLabelRange,subst_exponentCoefficient,
    subst_qzero,subst_word]
  have a := filling_address _ _ _ _ _ labels live
  exact word_of_counts _ _ _ _ _ a.andE₁ a.andE₂ room

theorem adjoin_value (w T N F r c : PTm n)
    (labels : Γ ⊢[PRAAx] columnsLabelRange F r N)
    (bounds : Γ ⊢[PRAAx] retainedLabelRange (fstT c) (sndT c) N)
    (room : Γ ⊢[PRAAx] le (traceHeightSum F r r + sndT c) T) :
    Γ ⊢[PRAAx] value w (succ T) N
      (product (fillingPolynomial F (succ T) r) (columnMinor c (succ T))
        (fillingHorizon F (succ T) r) (columnDegree c (succ T)))
      (fillingHorizon F (succ T) r + columnDegree c (succ T)) ≐
      qmul (value w (succ T) N (fillingPolynomial F (succ T) r) (fillingHorizon F (succ T) r))
        (value w (succ T) N (columnMinor c (succ T)) (columnDegree c (succ T))) :=
  homogeneous_product_value _ _ _ _ _ _ _ _ _
    (filling_homogeneous _ _ _ _ labels (le_trans (le_add_right _ _) room))
    (minor_homogeneous _ _ _ bounds (le_trans (le_add_left _ _) room)) room

#print axioms minor_homogeneous
#print axioms filling_homogeneous
#print axioms adjoin_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
