import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSylvester
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectorStep
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockUpdate

/-! # Determinant of an action on a growing image

On the complementary summand the action is the identity.
A rank-h extension multiplies the determinant by that of the
new action, including when either determinant vanishes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockRank

open_ipra
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_comm zeroMat)
open RationalDivision (rationalEq_trans rationalEq_multiply_congr rationalEq_refl)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matAdd_sub_cancel)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P P' L T Z W m h : PTm n}

theorem det_extension (W : PTm n)
    (lz : Γ ⊢[PRAAx] matEq (matMul L Z h m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] rationalEq (determinant (matAdd (identityMat m)
      (matMul (matMul Z (matSub W (identityMat h) h h) m h h) L m h m) m m) m)
      (determinant W h) := by
  let D := matSub W (identityMat h) h h
  have cancel := matEq_trans (matEq_symm (matMul_assoc L Z D h m h h))
    (matEq_trans (matMul_congr_left D h h h lz) (matMul_id_left D h h))
  refine rationalEq_trans (sylvester _ _ m h) (determinant_congr_matEq _ _ h ?_)
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ h h) cancel)
    (matEq_trans (matAdd_comm _ _ h h) (matAdd_sub_cancel W _ h h))

theorem det_step
    (upd : Γ ⊢[PRAAx] matEq P' (matAdd P (matMul Z L m h m) m m) m m)
    (pz : Γ ⊢[PRAAx] matEq (matMul P Z m m h) (zeroMat m h) m h)
    (act : Γ ⊢[PRAAx] matEq (matMul T Z m m h) (matMul Z W m h h) m h)
    (lz : Γ ⊢[PRAAx] matEq (matMul L Z h m h) (identityMat h) h h) :
    Γ ⊢[PRAAx] rationalEq (determinant (onImage T P' m) m)
      (multiply (determinant (onImage T P m) m) (determinant W h)) := by
  refine rationalEq_trans (determinant_congr_matEq _ _ m (onImage_step upd pz act)) ?_
  exact rationalEq_trans (determinant_matMul _ _ m)
    (rationalEq_multiply_congr (rationalEq_refl _) (det_extension W lz))

#print axioms det_step

end LeanProofs.IPRA.Analysis.RationalBlockRank
