import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMetricPairing
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalAbsoluteProduct

/-! # Absolute determinants under orthogonal changes of coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalOrthogonalDeterminant

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianRationalL1 (scalarAbs subst_scalarAbs scalar_abs_represents)
open GaussianRationalMetric (comparison_to_cleared comparison_of_cleared)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalAbsoluteProduct (abs_split)
open RationalArgmin (rationalEq subst_rationalEq denominator_positive eq_le)
open RationalArithmetic (multiply multiply_value represents)
open RationalBlockTriangular (determinant_transpose)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_of_eq rationalEq_refl
  rationalEq_multiply_congr rationalEq_recode multiply_one_left multiply_one_right)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing subst_pairing)
open RationalRepresentations (represents_self)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem abs_of_square_one {x : PTm n}
    (eq : Γ ⊢[PRAAx] rationalEq (multiply x x) (natCode one)) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode one) := by
  let u := zabs (numeratorOf x)
  let d := denominatorOf x
  have sq : Γ ⊢[PRAAx] represents (multiply x x) (ZT.ofNat (u*u)) (d*d) := by
    refine GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (.eqRefl _) (multiply_value x x)
    apply ZT.derive
    rw [ZT.toZ_mul, ZT.toZ_ofNat, zabs_sq]
  have a := scalar_abs_represents x _ _ (represents_self (Γ := Γ) x)
  have o := natCode_represents (Γ := Γ) one
  have up := comparison_to_cleared _ _ _ _ _ _ sq o (eq_le eq)
  have lo := comparison_to_cleared _ _ _ _ _ _ o sq (eq_le (rationalEq_symm eq))
  have ud := Common.le_of_sq_le (le_congr (one_mul _) (one_mul _) up)
  have du := Common.le_of_sq_le (le_congr (Common.mul_one_right _) (Common.mul_one_right _) lo)
  exact RationalArgmin.antisymm
    (comparison_of_cleared _ _ u one d one (denominator_positive x) (le_refl _) a o
      (mul_le_mul_left one ud))
    (comparison_of_cleared _ _ one u one d (le_refl _) (denominator_positive x) o a
      (mul_le_mul_right one du))

theorem abs_det (A b : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (matMul (transpose A b b) A b b b) (identityMat b) b b) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant A b)) (natCode one) := by
  have sq := rationalEq_trans (determinant_matMul (Γ := Γ) (transpose A b b) A b)
    (rationalEq_multiply_congr (determinant_transpose A b) (rationalEq_refl _))
  exact abs_of_square_one (rationalEq_trans (rationalEq_symm sq)
    (rationalEq_trans (determinant_congr_matEq _ _ _ orth) (determinant_identityMat b)))

/-- The left and right orthogonal changes can be chosen independently. -/
theorem pairing_abs (H X Y b p : PTm n) (size : Γ ⊢[PRAAx] p ≐ b)
    (hx : Γ ⊢[PRAAx] matEq (matMul (transpose X b p) X p b p) (identityMat p) p p)
    (hy : Γ ⊢[PRAAx] matEq (matMul (transpose Y b p) Y p b p) (identityMat p) p p) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing H X Y b p) p))
      (scalarAbs (determinant H b)) := by
  ipra_rw [size] at hx using [subst_matEq,subst_matMul,subst_transpose,subst_identityMat]
  ipra_rw [size] at hy using [subst_matEq,subst_matMul,subst_transpose,subst_identityMat]
  ipra_rw [size] using [subst_rationalEq,subst_scalarAbs,subst_determinant,subst_pairing]
  have left := rationalEq_trans (determinant_matMul (Γ := Γ) (transpose X b b) H b)
    (rationalEq_multiply_congr (determinant_transpose X b) (rationalEq_refl _))
  have split := abs_split (rationalEq_trans (determinant_matMul _ Y b)
    (rationalEq_multiply_congr left (rationalEq_refl _)))
  have unit := rationalEq_trans (rationalEq_multiply_congr (abs_det X b hx)
      (rationalEq_refl (scalarAbs (determinant H b))))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_left _)) (rationalEq_recode _))
  exact rationalEq_trans split (rationalEq_trans (rationalEq_multiply_congr unit (abs_det Y b hy))
    (rationalEq_trans (rationalEq_of_eq (multiply_one_right _)) (rationalEq_recode _)))

#print axioms abs_det
#print axioms pairing_abs

end LeanProofs.IPRA.Analysis.RationalOrthogonalDeterminant
