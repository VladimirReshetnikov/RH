import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRealification
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDifference

/-! # Products and differences of realified Gaussian matrices

The Kronecker representation by a quarter turn respects multiplication,
addition, subtraction, and the identity at all rectangular dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd matAdd_comm matAdd_congr_matEq matAdd_zero_right
  matAdd_neg_cancel matNeg zeroMat)
open RationalKroneckerProduct (matKron matKron_id matKron_add_left matKron_sub_left
  matKron_neg_right matMul_matKron matKron_congr_matEq)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left)
open RationalMatrixAlgebra
open RationalMatrixAverages (shuffle sub_of_sum)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matAdd_sub_cancel matSub_zero_left matSub_self)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem square_J :
    Γ ⊢[PRAAx] matEq (matMul (J : PTm n) J two two two)
      (matNeg (identityMat two) two two) two two := by
  refine matEq_trans (sub_of_sum ?_) (matSub_zero_left _ _ _)
  have inv := matEq_trans (matEq_symm (gram_J (Γ := Γ))) (matEq_trans
    (matMul_congr_left J two two two transpose_J) (matMul_neg_left _ _ _ _ _))
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) inv) (matAdd_neg_cancel _ _ _)

theorem realify_add (A B X Y m s : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (realify A B m s) (realify X Y m s) (m*two) (s*two))
      (realify (matAdd A X m s) (matAdd B Y m s) m s) (m*two) (s*two) :=
  matEq_trans (shuffle _ _ _ _ _ _) (matEq_symm
    (matAdd_congr_matEq (matKron_add_left _ _ _ _ _ _ _) (matKron_add_left _ _ _ _ _ _ _)))

theorem realify_sub (A B X Y m s : PTm n) :
    Γ ⊢[PRAAx] matEq (matSub (realify A B m s) (realify X Y m s) (m*two) (s*two))
      (realify (matSub A X m s) (matSub B Y m s) m s) (m*two) (s*two) :=
  matEq_symm (sub_of_sum (matEq_trans (realify_add _ _ _ _ _ _)
    (realify_congr (matAdd_sub_cancel _ _ _ _) (matAdd_sub_cancel _ _ _ _))))

theorem realify_id (m : PTm n) :
    Γ ⊢[PRAAx] matEq (realify (identityMat m) (zeroMat m m) m m)
      (identityMat (m*two)) (m*two) (m*two) := by
  have z : Γ ⊢[PRAAx] matEq (matKron (zeroMat m m) J m m two two)
      (zeroMat (m*two) (m*two)) (m*two) (m*two) :=
    matEq_trans (matKron_congr_matEq (matEq_symm (matSub_self (identityMat m) m m))
      (matEq_refl _ _ _)) (matEq_trans (matKron_sub_left _ _ _ _ _ _ _) (matSub_self _ _ _))
  exact matEq_trans (matAdd_congr_matEq (matKron_id m two) z) (matAdd_zero_right _ _ _)

def productReal (A B X Y m k s : PTm n) :=
  matSub (matMul A X m k s) (matMul B Y m k s) m s

def productImag (A B X Y m k s : PTm n) :=
  matAdd (matMul A Y m k s) (matMul B X m k s) m s

ipra_subst productReal [subst_matSub,subst_matMul]
ipra_subst productImag [subst_matAdd,subst_matMul]

private theorem quarter_action (B X Y m k s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (matKron B J m k two two) (realify X Y k s) (m*two) (k*two) (s*two))
      (matAdd (matNeg (matKron (matMul B Y m k s) (identityMat two) m s two two) (m*two) (s*two))
        (matKron (matMul B X m k s) J m s two two) (m*two) (s*two)) (m*two) (s*two) := by
  refine matEq_trans (matMul_add_right _ _ _ _ _ _) (matEq_trans (matAdd_comm _ _ _ _) ?_)
  refine matAdd_congr_matEq ?_ (matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _)
    (matKron_congr_matEq (matEq_refl _ _ _) (matMul_id_right J two two)))
  exact matEq_trans (matMul_matKron _ _ _ _ _ _ _ _ _ _) (matEq_trans
    (matKron_congr_matEq (matEq_refl _ _ _) square_J) (matKron_neg_right _ _ _ _ _ _))

theorem realify_mul (A B X Y m k s : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (realify A B m k) (realify X Y k s) (m*two) (k*two) (s*two))
      (realify (productReal A B X Y m k s) (productImag A B X Y m k s) m s)
      (m*two) (s*two) := by
  refine matEq_trans (matMul_add_left _ _ _ _ _ _) ?_
  refine matEq_trans (matAdd_congr_matEq (real_action _ _ _ _ _ _) (quarter_action _ _ _ _ _ _)) ?_
  exact matEq_trans (shuffle _ _ _ _ _ _) (matEq_symm (matAdd_congr_matEq
    (matKron_sub_left _ _ _ _ _ _ _) (matKron_add_left _ _ _ _ _ _ _)))

#print axioms realify_sub
#print axioms realify_id
#print axioms realify_mul

end LeanProofs.IPRA.Analysis.RationalRealification
