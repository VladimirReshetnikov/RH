import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedMatrix

/-! # Recover the lift increment from one matrix and its decoded residue -/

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

/-- The decoder only sees the residue of the frame. Its output must have
the same matrix residue as the chosen representative. -/
def decodedLift (decoder : PTm 2) (ctx W G X Z M q t : PTm n) :=
  let R := readReduction decoder ctx X Z M q t
  nonzero (determinant X q) ⋏ integerMatrix X q ⋏ integerMatrix (ratInv X q) q ⋏
    integerMatrix R q ⋏ rectKey X q q M ≐ rectKey R q q M ⋏
    matEq (metricGram W X q q) G q q

theorem lift_of_decoded (hm : Γ ⊢[PRAAx] le one M) (z : Γ ⊢[PRAAx] integerRect Z q t)
    (ok : Γ ⊢[PRAAx] decodedLift decoder ctx W G X Z M q t) :
    let R := readReduction decoder ctx X Z M q t
    Γ ⊢[PRAAx] matrixLift W G R X (rectQuotient M X R q q) M q ⋏
      reducedAt decoder ctx R Z M q t := by
  unfold decodedLift at ok
  ipra_rcases ok as ⟨nz,ix,inv,ir,same,gram⟩
  have eq := restore_reduction hm ix ir same
  exact .andI (.andI nz (.andI ix (.andI inv
    (.andI (RationalLatticeBox.rectQuotient_integer _ _ _ _ _) (.andI eq gram)))))
    (reduced_of_read hm ix ir z same (.eqRefl _))

#print axioms lift_of_decoded

end LeanProofs.IPRA.Analysis.RationalSplitColumn
