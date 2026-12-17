import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneChart
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingPivots

/-! # Plane coordinates from a norm similarity

If P has multiplier N on the form T then the first column in
the new basis is (P/N, I/N). The second column stays fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (blockLowerTri subst_blockLowerTri transpose_identityMat matNeg)
open RationalDivision (reciprocal subst_reciprocal positive_nonzero multiply_reciprocal_left
  rationalEq_of_eq rationalEq_refl)
open RationalLiftChainExchange (metricGram_scale_basis)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  scaleMat_scaleMat scaleMat_congr_matEq scaleMat_one)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_scaleMat)
open private positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N h : PTm n}

def change (P N h : PTm n) :=
  let s := reciprocal (natCode N)
  blockLowerTri (scaleMat s P h h) (scaleMat s (identityMat h) h h) (identityMat h) h h

ipra_subst change [subst_blockLowerTri,subst_scaleMat,subst_identityMat,subst_reciprocal,subst_natCode]

theorem change_gram (hn : Γ ⊢[PRAAx] le one N)
    (norm : Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) :
    let C := scaleMat (natCode N) T h h
    Γ ⊢[PRAAx] matEq (metricGram (blockDiagMat T (matNeg C h h) h h)
      (change P N h) (h+h) (h+h)) (paired T C h) (h+h) (h+h) := by
  intro C
  let s := reciprocal (natCode N)
  let I := identityMat h
  let Q := scaleMat s I h h
  have inv := multiply_reciprocal_left _ (positive_nonzero (positive_natCode_of_pos N hn))
  have cancel : Γ ⊢[PRAAx] matEq (scaleMat s C h h) T h h :=
    matEq_trans (scaleMat_scaleMat s (natCode N) T h h)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq inv) (matEq_refl T h h)) (scaleMat_one T h h))
  have mul (X : PTm n) : Γ ⊢[PRAAx] matEq (matMul (transpose Q h h) X h h h)
      (scaleMat s X h h) h h := by
    have sym := matEq_trans (transpose_scaleMat (Γ := Γ) s I h h)
      (scaleMat_congr_matEq (rationalEq_refl s) (transpose_identityMat h))
    exact matEq_trans (matMul_congr_left X h h h sym) (matEq_trans (scaleMat_mul_right s I X h h h)
      (scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_left X h h)))
  refine plane_gram ?_ (matEq_trans (mul C) cancel) ?_
  · exact matEq_trans (scaleMat_mul_left s C I h h h)
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (matMul_id_right C h h)) cancel)
  refine matEq_trans (metricGram_scale_basis T s P h h) ?_
  refine matEq_trans (matEq_symm (scaleMat_scaleMat s s _ h h)) ?_
  have inner := matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) norm) cancel
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) inner) (matEq_symm (mul T))

#print axioms change_gram

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
