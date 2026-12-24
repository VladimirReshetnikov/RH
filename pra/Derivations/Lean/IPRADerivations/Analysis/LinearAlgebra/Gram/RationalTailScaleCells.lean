import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTailScale
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixSlices
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws

/-! # Reading rows after scaling the tail of a rational matrix -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalTailScale

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalBlockMatrices (subMat subMat_at vcatMat vcatMat_top vcatMat_bot)
open RationalBlockTriangular (matEq_vcatMat matMul_blockDiag_vcat)
open RationalBorderScale (border)
open RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans)
open RationalLocalDefect (matEq_vcat_subMat)
open RationalLocalLattice (subMat_zero_at)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_at scaleMat_mul_right scaleMat_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b c i j k : PTm n}

theorem scale_mul (Y a b s c : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (scale a b s) Y (a+b) (a+b) c)
      (vcatMat (subMat Y zero zero a c) (scaleMat (natCode s) (subMat Y a zero b c) b c)
        a b c) (a+b) c := by
  let U := subMat Y zero zero a c
  let V := subMat Y a zero b c
  exact ipra_chain matEq_trans [
    matMul_congr_right (scale a b s) (a+b) (a+b) c (matEq_vcat_subMat Y a b c),
    matMul_blockDiag_vcat (identityMat a) (border s b) U V a b c,
    matEq_vcatMat (matMul_id_left U a c)
      (matEq_trans (scaleMat_mul_right (natCode s) (identityMat b) V b b c)
        (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left V b c)))]

theorem head_at (Y b s : PTm n) (hi : Γ ⊢[PRAAx] lt i a) (hk : Γ ⊢[PRAAx] lt k c) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (scale a b s) Y (a+b) (a+b) c) i k)
      (cell Y i k) := by
  refine rationalEq_trans (matEq_at (scale_mul Y a b s c) (Order.lt_add_right b hi) hk)
    (rationalEq_of_eq ?_)
  exact (vcatMat_top _ _ _ _ _ _ _ hi hk).eqTrans (subMat_zero_at _ _ _ _ _ hi hk)

theorem tail_at (Y a s : PTm n) (hj : Γ ⊢[PRAAx] lt j b) (hk : Γ ⊢[PRAAx] lt k c) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (scale a b s) Y (a+b) (a+b) c) (a+j) k)
      (multiply (natCode s) (cell Y (a+j) k)) := by
  have row := Order.add_lt_add_left a hj
  refine rationalEq_trans (matEq_at (scale_mul Y a b s c) row hk) (rationalEq_of_eq ?_)
  refine (vcatMat_bot _ _ _ _ _ _ _ (le_add_right a j) row hk).eqTrans ?_
  refine (cell_congr (.eqRefl _) (add_monus' j a) (.eqRefl k)).eqTrans ?_
  refine (scaleMat_at _ _ _ _ _ _ hj hk).eqTrans (multiply_congr (.eqRefl _) ?_)
  exact (subMat_at _ _ _ _ _ _ _ hj hk).eqTrans (cell_congr (.eqRefl _) (.eqRefl _) (zero_add k))

theorem scale_head (Y b s : PTm n) (hi : Γ ⊢[PRAAx] lt i a) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (scale a b s) Y (a+b) (a+b) one) i zero)
      (cell Y i zero) :=
  head_at Y b s hi (le_refl one)

theorem scale_tail (Y a s : PTm n) (hj : Γ ⊢[PRAAx] lt j b) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (scale a b s) Y (a+b) (a+b) one) (a+j) zero)
      (multiply (natCode s) (cell Y (a+j) zero)) :=
  tail_at Y a s hj (le_refl one)

#print axioms scale_mul
#print axioms head_at
#print axioms tail_at
#print axioms scale_head
#print axioms scale_tail

end LeanProofs.IPRA.Analysis.RationalTailScale
