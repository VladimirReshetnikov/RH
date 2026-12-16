import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalScaleReflect
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric

/-! # Positivity of the scaled dual of a Gram matrix

For W = Xᵀ G X and symmetric T with T W = N I, the columns X T
have a left inverse and Gram matrix N T. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalDeterminantOrder

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBorderMetric (nonzero_of_abs)
open RationalBorderScale (border border_abs border_symmetric)
open RationalKernelProduct (scalar_rows)
open RationalLiftChainExchange (metricGram_right_factor)
open RationalLocalOptimalCarry (transpose_matMul transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMetricGraph (positive_of_scale)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv positivePivots_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left symmetric_to_matEq_transpose)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N G X T h p : PTm n}

theorem dual_positive_of_metric (hn : Γ ⊢[PRAAx] le one N)
    (sg : Γ ⊢[PRAAx] symmetric G p) (pg : Γ ⊢[PRAAx] positivePivots G p)
    (st : Γ ⊢[PRAAx] symmetric T h)
    (eq : Γ ⊢[PRAAx] matEq (matMul T (metricGram G X p h) h h h) (border N h) h h) :
    Γ ⊢[PRAAx] positivePivots T h := by
  let W := metricGram G X p h
  let R := matMul (transpose X p h) G h p p
  let D := ratInv (border N h) h
  let Y := matMul X T p h h
  have tr := symmetric_to_matEq_transpose st
  have tw := matEq_trans (matMul_congr_left W h h h tr) eq
  have wt : Γ ⊢[PRAAx] matEq (matMul W T h h h) (border N h) h h := by
    have sw := symmetric_to_matEq_transpose (metricGram_symmetric G X p h sg)
    refine matEq_trans (matMul_congr_left T h h h (matEq_symm sw)) ?_
    refine matEq_trans (matMul_congr_right _ h h h (matEq_symm tr))
      (matEq_trans (matEq_symm (transpose_matMul T W h h h)) ?_)
    exact matEq_trans (transpose_congr_matEq eq) (symmetric_to_matEq_transpose (border_symmetric N h))
  have nz := nonzero_of_abs (pw_one_le hn h) (border_abs N h)
  have dual := matEq_trans (matEq_symm (matMul_assoc R X T h p h h)) wt
  have left := matEq_trans (matMul_assoc D R Y h h p h)
    (matEq_trans (matMul_congr_right D h h h dual) (ratInv_mul_left _ h nz))
  have gram := matEq_trans (metricGram_right_factor (Γ := Γ) G X T p h h)
    (matEq_trans (matMul_congr_left T h h h tw) (scalar_rows N T h h))
  exact positive_of_scale hn st (positivePivots_congr_matEq gram
    (positivePivots_metricGram_of_leftInv G _ Y p h sg pg left))

theorem dual_positive (hn : Γ ⊢[PRAAx] le one N) (st : Γ ⊢[PRAAx] symmetric T h)
    (eq : Γ ⊢[PRAAx] matEq (matMul T (metricGram (identityMat p) X p h) h h h)
      (border N h) h h) :
    Γ ⊢[PRAAx] positivePivots T h :=
  dual_positive_of_metric hn (RationalIdentityMetric.sym p) (RationalIdentityMetric.pivots p) st eq

#print axioms dual_positive_of_metric
#print axioms dual_positive

end LeanProofs.IPRA.Analysis.RationalDeterminantOrder
