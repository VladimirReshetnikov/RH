import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionSpecial
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorDifference

/-! # Compute the level increment of the right factor in a double coset -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalSplitColumn

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat subst_zeroMat)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalDeterminantPrimeIntegral (integerMatrix subst_integerMatrix)
open RationalIntegralBlocks (integer_mul integer_neg integer_add)
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {W G H L X Y D A B M q p b : PTm n}

def factorStep (L D X A q : PTm n) :=
  matMul (matMul (ratInv X q) (ratInv L q) q q q) (matSub A (matMul D X q q q) q q) q q q

ipra_subst factorStep [subst_matMul,subst_ratInv,subst_matSub]

theorem factorStep_integral (l : Γ ⊢[PRAAx] special W L D M q)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (inv : Γ ⊢[PRAAx] integerMatrix (ratInv X q) q)
    (a : Γ ⊢[PRAAx] integerMatrix A q) :
    Γ ⊢[PRAAx] integerMatrix (factorStep L D X A q) q :=
  integer_mul (integer_mul inv (special_inverse_integral l))
    (integer_add a (integer_neg (integer_mul l.andE₁ x)))

theorem cancel_product (l : Γ ⊢[PRAAx] nonzero (determinant L q))
    (x : Γ ⊢[PRAAx] nonzero (determinant X q)) :
    Γ ⊢[PRAAx] matEq (matMul (matMul (ratInv X q) (ratInv L q) q q q)
      (matMul L X q q q) q q q) (identityMat q) q q := by
  have h := matEq_trans (matEq_symm (matMul_assoc (ratInv L q) L X q q q q))
    (matEq_trans (matMul_congr_left X q q q (ratInv_mul_left L q l)) (matMul_id_left X q q))
  exact matEq_trans (matMul_assoc _ _ _ q q q q)
    (matEq_trans (matMul_congr_right _ q q q h) (ratInv_mul_left X q x))

theorem factor_level (l : Γ ⊢[PRAAx] special W L D M q)
    (x : Γ ⊢[PRAAx] nonzero (determinant X q))
    (e : Γ ⊢[PRAAx] matEq (matSub Y X q q) (scaleMat (natCode M) A q q) q q)
    (f : Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) B q q q) Y q q) :
    Γ ⊢[PRAAx] matEq B
      (matAdd (identityMat q) (scaleMat (natCode M) (factorStep L D X A q) q q) q q) q q := by
  let K := matMul (ratInv X q) (ratInv L q) q q q
  have inv := cancel_product (special_nonzero l) x
  have recover := matEq_trans (matMul_congr_right K q q q (matEq_symm f))
    (matEq_trans (matEq_symm (matMul_assoc K _ B q q q q))
      (matEq_trans (matMul_congr_left B q q q inv) (matMul_id_left B q q)))
  exact matEq_trans (matEq_symm recover) (level_cancel _ Y _ inv (left_level_difference l e))

#print axioms factorStep_integral
#print axioms factor_level

end LeanProofs.IPRA.Analysis.RationalSplitColumn
