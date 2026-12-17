import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisPowerValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisRationalBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnEvaluation

/-! Evaluate the actual rational image of the marked generators.
Ordinary powers and arbitrary label assignments give two descriptions
of the same columns, including all padding in the common horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn)
open GaussianFillingAction (samples subst_samples samples_at monomialColumn subst_monomialColumn)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_body_at subst_scalarData)
open RationalColumnEvaluation (evaluate subst_evaluate evaluate_at agrees subst_agrees)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalMatrixAlgebra
open SourceCoefficientReductionSearch (searchResult subst_searchResult)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix diagramLabelCount subst_diagramLabelCount)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianTranslatedNonconstant (recode_congr)
open Short (increasing subst_increasing expansion increasing_value_diagram powerLabels power_value)

def evaluations (D d w : PTm n) :=
  monomialColumn w (diagramRadix D d) (diagramLabelCount D) (width D d)

ipra_subst evaluations

variable {D d i : PTm n}

theorem image_dot (X : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (evaluate (image D d) X (retainedFillingCount D d) (width D d)) i zero ≐
      scalarDot (increasing D d) X (width D d) i zero := by
  refine (evaluate_at _ _ _ hi).eqTrans ?_
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hs,hi] using [subst_scalarData,subst_matrix,subst_searchResult,subst_image,
    subst_width,subst_retainedFillingCount,subst_increasing]
  ipra_scope j sh Δ shifting [D,d,i,X]
  have e := (matrix_lookup (image D' d') _ _ _ _ hi hj).eqTrans (image_cell D' d' i' j hi hj)
  have h := (recode_congr e).eqTrans (expansion D' d' i' j hs hi hj)
  refine (scalar_body_at _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (scalar_body_at _ _ _ _ _).eqSymm)
  exact (qmul_recode_left _ _).eqSymm.eqTrans
    ((qmul_congr h (.eqRefl _)).eqTrans (qmul_recode_left _ _))

theorem image_samples (w : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (evaluate (image D d) (evaluations D d w) (retainedFillingCount D d) (width D d))
      i zero ≐ cell (samples D w d) i zero :=
  (image_dot _ hs hi).eqTrans ((increasing_value_diagram D w d i hi).eqSymm.eqTrans
    (samples_at D w d hd hi).eqSymm)

theorem image_powers (z : PTm n) (hs : Γ ⊢[PRAAx] searchResult D d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] cell (evaluate (image D d) (powerColumn z (width D d)) (retainedFillingCount D d)
      (width D d)) i zero ≐ cell (samples D (powerLabels D d z) d) i zero :=
  (image_dot _ hs hi).eqTrans (power_value D z d i hd hi)

#print axioms image_samples
#print axioms image_powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
