import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # The last rows of a plane change after clearing the denominator

In the plane basis the last coordinate is x/N + y. Its multiple
by N is integral independently of the upper part of the similarity.
The same holds with any number of unchanged positive coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (hcatMat)
open RationalBlockPartitions (lower bot)
open RationalBlockTriangular (zeroMat matEq_hcatMat matMul_zero_left)
open RationalDivision (reciprocal positive_nonzero multiply_reciprocal_right
  rationalEq_of_eq rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_identity integer_zero
  integer_hcat integer_rect_of_matEq)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_scaleMat scaleMat_congr_matEq
  scaleMat_one wellFormedRect_scaleMat)
open RationalLocalJacobi (hcatMat_assoc hcatMat_zeroMat matEq_dim_congr)
open RationalLocalLattice (matMul_hcat_blockDiag)
open RationalMatrixAlgebra
open RationalSelectedTests (scale_hcat)
open private positive_natCode_of_pos from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMetricTraceInequalities

variable {n : ℕ} {Γ : List (Fm PTm n)} {P N h k p : PTm n}

theorem change_lower (P h : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    let I := identityMat h
    Γ ⊢[PRAAx] matEq
      (scaleMat (natCode N) (matMul (lower h h) (change P N h) h (h+h) (h+h)) h (h+h))
      (hcatMat I (scaleMat (natCode N) I h h) h h h) h (h+h) := by
  intro I
  let s := reciprocal (natCode N)
  let Q := scaleMat s I h h
  have row := bot (Γ := Γ) (hcatMat (scaleMat s P h h) (zeroMat h h) h h h)
    (hcatMat Q I h h h) h h (h+h)
  have inv := multiply_reciprocal_right _ (positive_nonzero (positive_natCode_of_pos N hn))
  have cancel := matEq_trans (scaleMat_scaleMat (natCode N) s I h h)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_of_eq inv) (matEq_refl I h h)) (scaleMat_one I h h))
  exact matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) row)
    (matEq_trans (scale_hcat _ Q I h h h) (matEq_hcatMat cancel (matEq_refl _ _ _)))

theorem lower_projection (P N k h : PTm n) :
    let b := k+(h+h)
    let V := matMul (lower h h) (change P N h) h (h+h) (h+h)
    Γ ⊢[PRAAx] matEq (matMul (lower (k+h) h) (middleChange P N k h) h b b)
      (hcatMat (zeroMat h k) V h k (h+h)) h b := by
  intro b V
  let Z := zeroMat h k
  let I := identityMat h
  let B := change P N h
  have split : Γ ⊢[PRAAx] matEq (lower (k+h) h) (hcatMat Z (lower h h) h k (h+h)) h b :=
    matEq_dim_congr (.eqRefl _) (add_assoc k h h)
      (matEq_trans (matEq_hcatMat (matEq_symm (hcatMat_zeroMat h k h)) (matEq_refl I h h))
        (hcatMat_assoc Z (zeroMat h h) I h k h h))
  exact matEq_trans (matMul_congr_left (middleChange P N k h) h b b split)
    (matEq_trans (matMul_hcat_blockDiag Z (lower h h) (identityMat k) B h k (h+h))
      (matEq_hcatMat (matMul_zero_left h k k (identityMat k)) (matEq_refl V h (h+h))))

theorem middle_lower (P k h : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    let b := k+(h+h)
    Γ ⊢[PRAAx] integerRect
      (scaleMat (natCode N) (matMul (lower (k+h) h) (middleChange P N k h) h b b) h b) h b := by
  intro b
  let Z := zeroMat h k
  let I := identityMat h
  let B := change P N h
  let V := matMul (lower h h) B h (h+h) (h+h)
  have row := lower_projection (Γ := Γ) P N k h
  have scaled := matEq_trans (scaleMat_congr_matEq (rationalEq_refl (natCode N)) row)
    (scale_hcat _ Z V h k (h+h))
  refine integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) scaled
    (integer_hcat (integer_scale N (integer_zero h k)) ?_)
  exact integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (change_lower P h hn)
    (integer_hcat (integer_identity h) (integer_scale N (integer_identity h)))

#print axioms change_lower
#print axioms middle_lower

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
