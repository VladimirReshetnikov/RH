import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSquareInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedFactorization

/-! # A spanning family of the computed rank has a left inverse

The selected reader R and selector S satisfy R W S = I. If W X J = W,
then J S is a right inverse to the square matrix R W X. Inverting that
matrix gives a retraction of W X independent of the spanning witness J. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8300

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def imageLeft (G W X a b m : PTm n) :=
  matMul (ratInv (matMul (coordinates G W a b m) X m b m) m) (reader G W a b m) m m a

ipra_subst imageLeft [subst_matMul,subst_ratInv,subst_coordinates,subst_reader]

theorem independent_of_image (G W X J a b m : PTm n)
    (sg : Γ ⊢[PRAAx] symmetric G a) (pg : Γ ⊢[PRAAx] positivePivots G a)
    (rank : Γ ⊢[PRAAx] selectedRank G W a b ≐ m)
    (span : Γ ⊢[PRAAx] matEq (matMul (matMul W X a b m) J a m b) W a b) :
    Γ ⊢[PRAAx] matEq (matMul (imageLeft G W X a b m) (matMul W X a b m) m a m)
      (identityMat m) m m := by
  let R := reader G W a b m
  let S := columnSelector G W a b m
  let V := matMul W X a b m
  let T := matMul (coordinates G W a b m) X m b m
  have fac := selected_factorization G W a b sg pg
  dsimp only at fac
  ipra_rw [rank] at fac using
    [subst_matEq,subst_matMul,subst_columnSelector,subst_coordinates,subst_reader,subst_identityMat]
  have basis := matEq_trans (matEq_symm (matMul_assoc V J S a m b m))
    (matEq_trans (matMul_congr_left S a b m span) fac.andE₁)
  have align := matMul_assoc (Γ := Γ) R W X m a b m
  have right := matEq_trans (matMul_congr_left (matMul J S m b m) m m m align)
    (matEq_trans (matMul_assoc R V _ m a m m)
      (matEq_trans (matMul_congr_right R m a m basis) fac.andE₂.andE₂))
  have left := right_of_equal_width (.eqRefl _) right
  have inv := ratInv_mul_left T m (nonzero_det_of_left_inverse _ _ _ left)
  exact matEq_trans (matMul_assoc (ratInv T m) R V m m a m)
    (matEq_trans (matMul_congr_right _ m m m (matEq_symm align)) inv)

#print axioms independent_of_image

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
