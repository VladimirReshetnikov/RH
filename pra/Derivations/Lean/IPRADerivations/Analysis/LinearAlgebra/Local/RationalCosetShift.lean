import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCosetRecovery
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixExpressions

/-! # Translating the coordinate slot

If X − Y = A T, retain Y's lattice label and add T to its lift.
Every column W at the resulting position has the residues of X. -/

set_option autoImplicit false
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLatticeBox (rectKey)

open RationalIntegralBlocks (integer_add)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_common_right matSub_congr_matEq matMul_sub_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A d X Y T W : PTm n}

private theorem sub_sum (U V T d : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (matSub U V d one) T d one)
      (matSub U (matAdd V T d one) d one) d one := by
  ipra_mat_expr

theorem shifted_residue (ia : Γ ⊢[PRAAx] integerMatrix A d)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A d)) (hd : Γ ⊢[PRAAx] le one d)
    (iw : Γ ⊢[PRAAx] integerRect W d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (it : Γ ⊢[PRAAx] integerRect T d one)
    (diff : Γ ⊢[PRAAx] matEq (matSub X Y d one) (matMul A T d d one) d one)
    (target : Γ ⊢[PRAAx] placed A d W ≐ position A d Y (matAdd (lift A d Y) T d one)) :
    Γ ⊢[PRAAx] rectKey W d one (weight A d) ≐ rectKey X d one (weight A d) := by
  have iu := lift_integer ia nz iw
  have iv := integer_add (lift_integer ia nz iy) it
  have both := unpack ia nz hd iu iv target
  have first := lift_difference ia nz iw iy both.andE₁
  have second := slot_difference ia nz iu iv both.andE₂
  refine RationalLatticeBox.rectKey_same nz iw ix second.andE₁ (matEq_trans ?_ second.andE₂)
  refine matEq_trans (matEq_symm (matSub_common_right W X Y d one))
    (matEq_trans (matSub_congr_matEq first diff) ?_)
  exact matEq_trans (matEq_symm (matMul_sub_right _ _ _ _ _ _))
    (matMul_congr_right A d d one (sub_sum _ _ _ d))

#print axioms shifted_residue

end LeanProofs.IPRA.Analysis.RationalCosetCode
