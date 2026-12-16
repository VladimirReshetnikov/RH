import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedImage
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLiftAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorLevel
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalQuotient

/-! # A level transformation preserves the residue of any integral rectangle -/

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

open RationalIntegralBlocks (integerRect integer_mul)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalBlockTriangular (matAdd_comm matAdd_congr_matEq)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectQuotient)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {X R Z M q t W G ctx : PTm n} {decoder : PTm 2}

open RationalLocalQuotient (difference_of_sum)
open RationalPositiveDefiniteInverse (ratInv_mul_left)
open RationalResidualBlock (integer_of_matEq)
variable {L D B Y H : PTm n}

theorem level_reduction (hm : Γ ⊢[PRAAx] le one M)
    (l : Γ ⊢[PRAAx] special W L D M q)
    (ix : Γ ⊢[PRAAx] integerRect X q t) (iy : Γ ⊢[PRAAx] integerRect Y q t)
    (eq : Γ ⊢[PRAAx] matEq (matMul L X q q t) Y q t) :
    Γ ⊢[PRAAx] rectKey Y q t M ≐ rectKey X q t M := by
  have sum := matEq_trans (matEq_symm eq) (matEq_trans (lift_columns X t l.andE₂.andE₁)
    (matAdd_congr_matEq (matMul_id_left X q t) (matEq_refl _ q t)))
  exact rectKey_same hm iy ix (integer_mul l.andE₁ ix) (matEq_symm (difference_of_sum sum))

/-- Recover the right factor without assuming equal reductions of the lifts. -/
theorem integral_factor (l : Γ ⊢[PRAAx] special W L D M q)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (iy : Γ ⊢[PRAAx] integerMatrix Y q)
    (wf : Γ ⊢[PRAAx] wellFormedRect B q q)
    (f : Γ ⊢[PRAAx] matEq (matMul (matMul L X q q q) B q q q) Y q q) :
    Γ ⊢[PRAAx] integerMatrix B q := by
  let K := matMul (ratInv X q) (ratInv L q) q q q
  have inv := cancel_product (special_nonzero l) x.andE₁
  have recover := matEq_trans (matMul_congr_right K q q q (matEq_symm f))
    (matEq_trans (matEq_symm (matMul_assoc K _ B q q q q))
      (matEq_trans (matMul_congr_left B q q q inv) (matMul_id_left B q q)))
  exact integer_of_matEq wf (matEq_symm recover)
    (integer_mul (integer_mul x.andE₂.andE₂.andE₁ (special_inverse_integral l)) iy)

#print axioms level_reduction
#print axioms integral_factor

end LeanProofs.IPRA.Analysis.RationalSplitColumn
