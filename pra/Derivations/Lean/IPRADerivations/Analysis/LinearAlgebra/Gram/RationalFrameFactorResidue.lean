import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameLevelReduction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameFactorMetric
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameTransitionEntries
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameReverse

/-! # Reduce a two-sided change of basis to the action of its right factor -/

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

variable {U V A : PTm n}

/-- A map of source lattices fixing the specified columns. The ambient
level transformation has disappeared from the residue equation. -/
def residueArrow (G H X Y B Z M q t : PTm n) :=
  integerMatrix B q ⋏ matEq (metricGram G B q q) H q q ⋏
    matEq (matMul B Z q q t) Z q t ⋏
    rectKey Y q q M ≐ rectKey (matMul X B q q q) q q M

theorem factor_residue (hm : Γ ⊢[PRAAx] le one M)
    (u : Γ ⊢[PRAAx] special W U A M q) (v : Γ ⊢[PRAAx] special W V D M q)
    (x : Γ ⊢[PRAAx] basisLift W G X q) (y : Γ ⊢[PRAAx] basisLift W H Y q)
    (fix : Γ ⊢[PRAAx] matEq (matMul (rightFactor U V X Y q) Z q q t) Z q t) :
    Γ ⊢[PRAAx] residueArrow G H X Y (rightFactor U V X Y q) Z M q t := by
  let B := rightFactor U V X Y q
  have l := special_transition v u
  have f := transition_factor Y (special_nonzero u) (special_nonzero v) x.andE₁
  have ib := integral_factor l x y.andE₂.andE₁ (wellFormedRect_matMul _ _ q q q) f
  have iso := factor_metric l.andE₂.andE₂.andE₂ x.andE₂.andE₂.andE₂ y.andE₂.andE₂.andE₂ f
  exact .andI ib (.andI iso (.andI fix
    (level_reduction hm l (integer_mul x.andE₂.andE₁ ib) y.andE₂.andE₁
      (matEq_trans (matEq_symm (matMul_assoc _ X B q q q q)) f))))

#print axioms factor_residue

end LeanProofs.IPRA.Analysis.RationalSplitColumn
