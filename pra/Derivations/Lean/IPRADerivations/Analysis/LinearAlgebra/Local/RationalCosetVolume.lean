import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelReduction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIndexDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralAdjugateAux
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # Absolute determinants as radices in a chain of lattice restrictions -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_identity integer_add integer_neg)
open RationalMatrixAlgebra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_congr_matEq matAdd_assoc matAdd_comm)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)

open RationalIntegralAdjugate (weight subst_weight)
open RationalDeterminantPrimeIntegral (determinant_denominator_one)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalIntegerDivisor (magnitude_product)
open RationalOrthogonalBasis (natCode_inj)
open private abs_integer from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B X Y S T W M p q k U V D r z : PTm n}

theorem weight_id (p : PTm n) :
    Γ ⊢[PRAAx] weight (identityMat p) p ≐ one := by
  have i := integer_identity (Γ := Γ) p
  have h := RationalUnimodularGram.abs_det _ _ p i i (matMul_id_left _ _ _)
  exact natCode_inj (rationalEq_trans (rationalEq_symm
    (abs_integer _ (determinant_denominator_one _ p i))) h)

theorem weight_mul (is' : Γ ⊢[PRAAx] integerRect S p p) (it : Γ ⊢[PRAAx] integerRect T p p) :
    Γ ⊢[PRAAx] weight S p * weight T p ≐ weight (matMul S T p p p) p :=
  magnitude_product is' it (rationalEq_symm (determinant_matMul _ _ _))
    (abs_integer _ (determinant_denominator_one _ _ (integer_mul is' it)))

theorem weight_le (is' : Γ ⊢[PRAAx] integerRect S p p) (it : Γ ⊢[PRAAx] integerRect T p p)
    (ia : Γ ⊢[PRAAx] integerMatrix A p) (nz : Γ ⊢[PRAAx] nonzero (determinant A p))
    (eq : Γ ⊢[PRAAx] matEq (matMul S T p p p) A p p) :
    Γ ⊢[PRAAx] le (weight S p) (weight A p) := by
  have h : Γ ⊢[PRAAx] weight T p * weight S p ≐ weight A p :=
    (mul_comm _ _).eqTrans (magnitude_product is' it (rationalEq_trans
      (rationalEq_symm (determinant_matMul _ _ _)) (determinant_congr_matEq _ _ p eq))
      (abs_integer _ (determinant_denominator_one _ _ ia)))
  exact (RationalIntegerDivisor.right_factor nz h).andE₁

#print axioms weight_id
#print axioms weight_mul
#print axioms weight_le

end LeanProofs.IPRA.Analysis.RationalCosetCode
