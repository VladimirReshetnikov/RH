import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianIntegralSigns
import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRectangularIdentity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianIntegerTable
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLeftInverse

/-! # Integer readings of a pivot basis

Independent columns from the first table are completed by pivots
from the second. When both tables store integers, the chosen basis
has full rank after conversion to rational integer codes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRectangularIdentity (inclusion subst_inclusion)
open GaussianTranslatedNonconstant (recode_congr recode_eq recode_canonical subst_recode)
open RationalFullRankSolver (fullColumns)
open RationalIntegerTable (integralCells row at_cell embedded lift subst_lift subst_integralCells)
open RationalRowSpanGaussianEmbedding (matrix_shape subst_matrix)
open SourceCoefficientReductionIntegerReading (integral integral_congr subst_integral)
open SourceCoefficientReductionIntegralCoefficients (integral_delta)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B v m s i j : PTm n}

theorem inclusion_integral (v m : PTm n) :
    Γ ⊢[PRAAx] integralCells (inclusion v m) v m := by
  unfold integralCells row
  ipra_enter [hi,hj] using [subst_inclusion,subst_integral,subst_cell]
  exact integral_congr (GaussianRectangularIdentity.lookup hi hj).eqSymm (integral_delta _ _)

private theorem frame_cell_integral (a : Γ ⊢[PRAAx] integralCells A v m)
    (b : Γ ⊢[PRAAx] integralCells B v s)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] integral (cell (frame A B v m s) i j) := by
  ipra_cases (lt_or_le j (rank A v m)) as [early,late] with [a,b,h,hi,hj]
  · exact integral_congr (primary_at _ _ _ _ _ _ _ h hi early).eqSymm
      (at_cell a hi (primary_column _ _ _ _ _ _ h early))
  · exact integral_congr (secondary_at _ _ _ _ _ _ _ h hi late hj).eqSymm
      (at_cell b hi (secondary_column _ _ _ _ _ _ h late hj).andE₂)

theorem frame_integral (a : Γ ⊢[PRAAx] integralCells A v m)
    (b : Γ ⊢[PRAAx] integralCells B v s)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) :
    Γ ⊢[PRAAx] integralCells (frame A B v m s) v v := by
  unfold integralCells row
  ipra_enter [hi,hj] with [a,b,h] using [subst_integralCells,subst_integral,subst_cell,
    subst_rank,subst_transpose,subst_frame]
  exact frame_cell_integral a b h hi hj

theorem integer_frame_full (a : Γ ⊢[PRAAx] integralCells A v m)
    (b : Γ ⊢[PRAAx] integralCells B v s)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v) :
    Γ ⊢[PRAAx] fullColumns (lift (frame A B v m s) v v) v v := by
  have basis := frame_basis A B v m s h
  have entries := frame_integral a b h
  unfold fullColumns
  refine (matching_rank _ _ _ _ (matrix_shape _ _ _) basis.andE₁ ?_).eqTrans basis.andE₂
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [entries] using [subst_integralCells,subst_recode,subst_cell,
    subst_matrix,subst_lift,subst_frame]
  exact (recode_congr (embedded entries hi hj)).eqTrans (recode_eq _ (recode_canonical _))

#print axioms inclusion_integral
#print axioms frame_integral
#print axioms integer_frame_full

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
