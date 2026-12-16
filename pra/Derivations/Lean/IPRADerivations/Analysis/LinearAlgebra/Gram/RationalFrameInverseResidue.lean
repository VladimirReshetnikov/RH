import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectProduct
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorReverse

/-! # Read the reduced right factor by taking the relative matrix -/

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

open RationalLatticeBox (rectKey_congr rectKey_mul_left rectKey_lt subst_rectKey)
open RationalIntegralBlocks (integer_identity)
variable {A : PTm n}

theorem relative_key (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (ir : Γ ⊢[PRAAx] integerMatrix R q)
    (ib : Γ ⊢[PRAAx] integerMatrix B q)
    (e : Γ ⊢[PRAAx] rectKey R q q M ≐ rectKey (matMul X B q q q) q q M) :
    Γ ⊢[PRAAx] rectKey (transition X R q) q q M ≐ rectKey B q q M := by
  have inv := x.andE₂.andE₂.andE₁
  have prod := integer_mul x.andE₂.andE₁ ib
  refine (rectKey_mul_left hm inv ir prod e).eqTrans (rectKey_congr hm (integer_mul inv prod) ib ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ X B q q q q))
    (matEq_trans (matMul_congr_left B q q q (ratInv_mul_left X q x.andE₁)) (matMul_id_left B q q))

theorem relative_identity (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (ir : Γ ⊢[PRAAx] integerMatrix R q)
    (e : Γ ⊢[PRAAx] rectKey R q q M ≐ rectKey X q q M) :
    Γ ⊢[PRAAx] rectKey (transition X R q) q q M ≐ rectKey (identityMat q) q q M :=
  (rectKey_mul_left hm x.andE₂.andE₂.andE₁ ir x.andE₂.andE₁ e).eqTrans
    (rectKey_congr hm (integer_mul x.andE₂.andE₂.andE₁ x.andE₂.andE₁)
      (integer_identity q) (ratInv_mul_left X q x.andE₁))

#print axioms relative_key
#print axioms relative_identity

end LeanProofs.IPRA.Analysis.RationalSplitColumn
