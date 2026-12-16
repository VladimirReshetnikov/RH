import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameInverseResidue

/-! # Change the base lift of any relative residue -/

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

theorem relative_transport (hm : Γ ⊢[PRAAx] le one M)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (ir : Γ ⊢[PRAAx] integerMatrix R q) (ib : Γ ⊢[PRAAx] integerMatrix B q)
    (e : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey (matMul Y B q q q) q q M) :
    Γ ⊢[PRAAx] rectKey (transition Y R q) q q M ≐
      rectKey (matMul B (transition X R q) q q q) q q M := by
  have inv := y.andE₂.andE₂.andE₁
  have ix := x.andE₂.andE₁
  have diff := relative_key hm y ix ib e
  have src := integer_mul inv ix
  have dst := integer_mul x.andE₂.andE₂.andE₁ ir
  refine Prf.eqTrans ?_ (rectKey_mul hm src ib dst diff)
  refine rectKey_congr hm (integer_mul inv ir) (integer_mul src dst) (matEq_symm ?_)
  exact matEq_trans (matMul_assoc (ratInv Y q) X _ q q q q)
    (matMul_congr_right _ q q q (transition_right R x.andE₁))

#print axioms relative_transport

end LeanProofs.IPRA.Analysis.RationalSplitColumn
