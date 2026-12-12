import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartPrecision
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantTranspose

/-! The denominator clearing the transposed solver is exactly
the determinant of the original chart used by the descent. -/

set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 6400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianScalarDeterminantTranspose (scalar_det_transpose)
open GaussianTranslatedNonconstant (recode_congr)
open RationalGaussianEmbedding (embed_congr)
open RationalPolynomialBuffersGaussianEmbedding (canonical_equal_of_embedding)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding determinant_well_formed)
open TerminalIndexedMatrix (lift subst_lift)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cost_eq (C m : PTm n) : Γ ⊢[PRAAx] cost C m ≐ determinant C m := by
  have t : Γ ⊢[PRAAx] scalarCellsEqual (lift (transpose C m m) m) (transpose (lift C m) m m) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [hi,hj] using [subst_lift,subst_transpose]
    exact equal_values_of_recode_equal _ _ (recode_congr ((matrix_lookup _ _ _ _ _ hi hj).eqTrans
      ((embed_congr (transpose_lookup _ _ _ _ _ hi hj)).eqTrans
        ((matrix_lookup _ _ _ _ _ hj hi).eqSymm.eqTrans (transpose_lookup _ _ _ _ _ hi hj).eqSymm))))
  exact canonical_equal_of_embedding _ _ (determinant_well_formed _ _) (determinant_well_formed _ _)
    ((determinant_embedding _ _).eqTrans ((scalar_det_congr _ _ _ t).eqTrans
      ((scalar_det_transpose _ _).eqTrans (determinant_embedding _ _).eqSymm)))

#print axioms cost_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
