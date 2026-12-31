import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalResidualPairing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

/-! # Inverse Gram matrices of orthogonal projections

If RQ = I and QR is self-adjoint for G, the inverse Gram matrix of Q
is R G⁻¹ Rᵀ. In particular, an integral R preserves every denominator
of the inverse metric, even when Q has nonintegral entries. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalProjectionDual

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalDivision (rationalEq_refl)
open RationalDualRetraction (integer_transpose)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matInv_unique)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq
  scaleMat_mul_left scaleMat_mul_right wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric)
open RationalMatrixTranspose (transpose_matMul)
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalMetricTraceInequalities (selfAdjoint)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalResidualBlock (integer_of_matEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric subst_symmetric positivePivots subst_positivePivots
  symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G Q R m q s C : PTm n}

theorem inverse (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (left : Γ ⊢[PRAAx] matEq (matMul R Q q m q) (identityMat q) q q)
    (sa : Γ ⊢[PRAAx] selfAdjoint G (matMul Q R m q m) m) :
    Γ ⊢[PRAAx] matEq (ratInv (metricGram G Q m q) q)
      (matMul (matMul R (ratInv G m) q m m) (transpose R q m) q m q) q q := by
  have move := matEq_trans (matMul_congr_left G m m m (matEq_symm (transpose_matMul Q R m q m)))
    (matEq_symm sa)
  let D := matMul (matMul R (ratInv G m) q m m) (transpose R q m) q m q
  have inv : Γ ⊢[PRAAx] matEq (matMul D (metricGram G Q m q) q q q) (identityMat q) q q := by
    dsimp only [D,metricGram]
    ipra_mat_mul [move,ratInv_mul_left G m nz,left]
  exact matEq_symm (matInv_unique _ D _ q inv
    (ratInv_mul_right _ q (nonzero_det_of_left_inverse D _ q inv)))

theorem scaled_inverse (nz : Γ ⊢[PRAAx] nonzero (determinant G m))
    (left : Γ ⊢[PRAAx] matEq (matMul R Q q m q) (identityMat q) q q)
    (sa : Γ ⊢[PRAAx] selfAdjoint G (matMul Q R m q m) m)
    (ir : Γ ⊢[PRAAx] integerRect R q m)
    (ig : Γ ⊢[PRAAx] integerRect (scaleMat s (ratInv G m) m m) m m) :
    Γ ⊢[PRAAx] integerRect (scaleMat s (ratInv (metricGram G Q m q) q) q q) q q := by
  have eq := scaleMat_congr_matEq (rationalEq_refl s) (inverse nz left sa)
  have step := matEq_trans eq (matEq_symm (scaleMat_mul_right _ _ _ _ _ _))
  exact integer_of_matEq (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans step (matMul_congr_left (transpose R q m) q m q
      (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))))
    (integer_mul (integer_mul ir ig) (integer_transpose ir))

/-- The metric invariant for descent. C is unchanged across ranks. -/
def metric (G m C : PTm n) :=
  symmetric G m ⋏ positivePivots G m ⋏ integerRect (scaleMat (natCode C) (ratInv G m) m m) m m

ipra_subst metric [subst_symmetric,subst_positivePivots,subst_integerRect,
  subst_scaleMat,subst_natCode,subst_ratInv]

theorem restrict (g : Γ ⊢[PRAAx] metric G m C)
    (left : Γ ⊢[PRAAx] matEq (matMul R Q q m q) (identityMat q) q q)
    (sa : Γ ⊢[PRAAx] selfAdjoint G (matMul Q R m q m) m)
    (ir : Γ ⊢[PRAAx] integerRect R q m) :
    Γ ⊢[PRAAx] metric (metricGram G Q m q) q C := by
  have nz := symmetric_positive_nonzero G m g.andE₁ g.andE₂.andE₁
  exact .andI (metricGram_symmetric G Q m q g.andE₁)
    (.andI (positivePivots_metricGram_of_leftInv G R Q m q g.andE₁ g.andE₂.andE₁ left)
      (scaled_inverse nz left sa ir g.andE₂.andE₂))

#print axioms inverse
#print axioms scaled_inverse
#print axioms restrict

end LeanProofs.IPRA.Analysis.RationalProjectionDual
