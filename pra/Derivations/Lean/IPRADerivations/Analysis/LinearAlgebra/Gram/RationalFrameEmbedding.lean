import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEichlerFrame

/-! # The stabilizer for integral combinations of perpendicular columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockTriangular (matAdd zeroMat matMul_zero_left)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H X Z T b m p s : PTm n}

theorem embedded_fixed (M R : PTm n)
    (split : Γ ⊢[PRAAx] matEq (matAdd (transpose H b b) H b b) G b b)
    (ig : Γ ⊢[PRAAx] integerMatrix G b) (ih : Γ ⊢[PRAAx] integerMatrix H b)
    (ix : Γ ⊢[PRAAx] integerRect X b m) (iz : Γ ⊢[PRAAx] integerRect Z m p)
    (orth : Γ ⊢[PRAAx] matEq (matMul (dual G T b s) X s b m) (zeroMat s m) s m) :
    Γ ⊢[PRAAx] fixed G H (matMul X Z b m p) M R T p b s := by
  refine stabilizer M R split ig ih (integer_mul ix iz) ?_
  exact matEq_trans (matEq_symm (matMul_assoc (dual G T b s) X Z s b m p))
    (matEq_trans (matMul_congr_left Z s m p orth) (matMul_zero_left s m p Z))

#print axioms embedded_fixed

end LeanProofs.IPRA.Analysis.RationalSplitColumn
