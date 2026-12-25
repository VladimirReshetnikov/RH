import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInnerInverse

/-! # A computed left inverse of an injective rational matrix

The columns of I − J⁻J lie in the kernel of J. Testing a single
possible nonzero column suffices to show that J⁻J = I. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalInnerInverse

open_ipra
open RationalBlockTriangular (zeroMat matMul_zero_pair_left)
open RationalEigenColumn (eigenColumn liveIndex liveIndex_spec)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matEq_of_matSub_zero)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (matMul_stdCol stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J d h : PTm n}

theorem left_inverse_of_injective
    (inj : ∀ X : PTm n, Γ ⊢[PRAAx] matEq (matMul J X h d one) (zeroMat h one) h one ⟶
      vecZero X d) :
    Γ ⊢[PRAAx] matEq (matMul (inverse J h d) J d h d) (identityMat d) d d := by
  let K := kernel J h d
  have ker := kernel_zero (Γ := Γ) J h d
  have test := inj (eigenColumn K d d)
  ipra_cases matEq_decidable K (zeroMat d d) d d as [off,on] with [ker,test]
  · exact matEq_symm (matEq_of_matSub_zero off)
  let j := liveIndex K d d
  have hit := liveIndex_spec on
  have read := matMul_stdCol K d d j hit.andE₁
  have vanish := matEq_trans (matMul_congr_right J h d one (matEq_symm read))
    (matMul_zero_pair_left (stdCol d j) one ker)
  exact .botE _ (hit.andE₂.impE (test.impE vanish))

#print axioms left_inverse_of_injective

end LeanProofs.IPRA.Analysis.RationalInnerInverse
