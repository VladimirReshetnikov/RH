import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameScale
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelColumns

/-! # Products on columns shared with the reference frame

A shared column is read by its final coordinate. Shared isotropic
columns therefore give kernel columns, which can be used to clear
the middle block of a second family of shared columns. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (bot)
open RationalBlockTriangular (matEq_vcatMat zeroMat matNeg matNeg_congr_matEq
  matMul_vcat_left matMul_zero_left matMul_zero_right)
open RationalBorderPairing (vcat_zero)
open RationalBorderScale (border)
open RationalBorderedColumns (adjusted adjust_middle initial)
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (scalar_rows)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalInversion (scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B X V Z p h r d m j k A C Y : PTm n}

theorem shared_product (x : Coordinates n) (N : PTm n)
    (frame : Γ ⊢[PRAAx] x.frame F p h r d)
    (same : Γ ⊢[PRAAx] matEq (matMul B Z d (r+h) m)
      (matMul F (vcatMat X V r h m) d (r+h) m) d m) :
    Γ ⊢[PRAAx] matEq (matMul (x.products B N h r d) Z (r+h) (r+h) m)
      (vcatMat (zeroMat r m) (matMul (matNeg (border N h) h h) V h h m) r h m) (r+h) m := by
  let W := vcatMat X V r h m
  have read (L a : PTm n) := matEq_trans (matMul_assoc (Γ := Γ) L B Z a d (r+h) m)
    (matEq_trans (matMul_congr_right L a d m same) (matEq_symm (matMul_assoc L F W a d (r+h) m)))
  have top := matEq_trans (read x.constraint r) (matEq_trans
    (matMul_congr_left W _ _ _ frame.andE₂.andE₁) (matMul_zero_left r (r+h) m W))
  have low := matEq_trans (read x.negPart h) (matEq_trans
    (matMul_congr_left W _ _ _ (matEq_trans frame.andE₂.andE₂ (matEq_symm (last_reader r h))))
    (bot X V r h m))
  refine matEq_trans (matMul_vcat_left _ _ Z r h (r+h) m) (matEq_vcatMat top ?_)
  have scale := matEq_trans (scaleMat_mul_right (natCode N) _ Z h (r+h) m)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) low) (matEq_symm (scalar_rows N V m h)))
  exact matEq_trans (matMul_neg_left _ Z h (r+h) m) (matEq_trans (matNeg_congr_matEq scale)
    (matEq_symm (matMul_neg_left _ V h h m)))

theorem shared_reduction (x : Coordinates n) (N : PTm n)
    (frame : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (vcatMat A (identityMat k) j k k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (last : Γ ⊢[PRAAx] matEq (matMul B (vcatMat Y (identityMat h) (j+k) h h) d (j+k+h) h)
      (matMul F (vcatMat X V (j+k) h h) d (j+k+h) h) d h) :
    Γ ⊢[PRAAx] matEq (matMul (x.products B N h (j+k) d)
      (vcatMat (matMul (initial j k) (adjusted A Y j k h) (j+k) j h)
        (identityMat h) (j+k) h h) (j+k+h) (j+k+h) h)
      (vcatMat (zeroMat (j+k) h) (matMul (matNeg (border N h) h h) V h h h) (j+k) h h)
      (j+k+h) h := by
  have ker := matEq_trans (x.shared_product N frame tail)
    (matEq_trans (matEq_vcatMat (matEq_refl _ _ _) (matMul_zero_right _ _ _ _)) (vcat_zero _ _ _))
  exact matEq_trans (adjust_middle Y (identityMat h) h ker) (x.shared_product N frame last)

#print axioms shared_product
#print axioms shared_reduction

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
