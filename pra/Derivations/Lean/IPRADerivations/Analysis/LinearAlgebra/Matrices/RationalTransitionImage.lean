import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSplitColumnBalance
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointCorrection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # Remove the modulus from a transition image test

If I = T + M Q with positive M, the image condition on Q amounts
to the displacement under T lying in the same rational span.
The input columns can first be restricted to a kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_congr_matEq)
open RationalDivision (reciprocal rationalEq_refl)
open RationalLocalExceptional (matMul_add_left)
open RationalLocalInversion (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalNaturalScaling (divide_scale)
open RationalSplitColumn (cancel_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M Q T B W V F U d k b w : PTm n}

theorem transition_sum (V b : PTm n)
    (step : Γ ⊢[PRAAx] matEq (identityMat d) (matAdd T (scaleMat (natCode M) Q d d) d d) d d) :
    Γ ⊢[PRAAx] matEq V (matAdd (scaleMat (natCode M) (matMul Q V d d b) d b)
      (matMul T V d d b) d b) d b :=
  matEq_trans (matEq_symm (matMul_id_left V d b))
    (matEq_trans (matMul_congr_left V d d b step)
      (matEq_trans (matMul_add_left _ _ V d d b)
        (matEq_trans (matAdd_comm _ _ d b)
          (matAdd_congr_matEq (scaleMat_mul_right _ _ _ _ _ _) (matEq_refl _ _ _)))))

theorem image_of_displacement (hm : Γ ⊢[PRAAx] le one M)
    (step : Γ ⊢[PRAAx] matEq (identityMat d) (matAdd T (scaleMat (natCode M) Q d d) d d) d d)
    (disp : Γ ⊢[PRAAx] matEq V (matAdd (matMul B W d w b) (matMul T V d d b) d b) d b) :
    Γ ⊢[PRAAx] inImage B (matMul Q V d d b) d w b := by
  have scaled := cancel_right (matEq_trans (matEq_symm (transition_sum V b step)) disp)
  let s := reciprocal (natCode M)
  exact of_factor (W := scaleMat s W w b)
    (matEq_trans (matEq_symm (divide_scale M _ d b hm))
      (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) scaled)
        (matEq_symm (scaleMat_mul_left s B W d w b))))

theorem compatible_of_displacement (hm : Γ ⊢[PRAAx] le one M)
    (step : Γ ⊢[PRAAx] matEq (identityMat d) (matAdd T (scaleMat (natCode M) Q d d) d d) d d)
    (disp : let K := kernel (matMul F U k d b) k b
            let A := matMul U K d b b
            Γ ⊢[PRAAx] matEq A (matAdd (matMul B W d w b) (matMul T A d d b) d b) d b) :
    Γ ⊢[PRAAx] compatible (matMul Q U d d b) B (matMul F U k d b) d w k b := by
  have img := image_of_displacement hm step disp
  exact of_factor (matEq_trans (matMul_assoc Q U _ d d b b) img)

#print axioms image_of_displacement
#print axioms compatible_of_displacement

end LeanProofs.IPRA.Analysis.RationalInnerInverse
