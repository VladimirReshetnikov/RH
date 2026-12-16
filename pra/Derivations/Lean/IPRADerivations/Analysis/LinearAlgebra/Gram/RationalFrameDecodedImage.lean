import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameDecodedLift
import IPRADerivations.Foundations.PackedRowAgreement

/-! # Separate the integral change of basis from its reduction test -/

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

open RationalDeterminantPrimeIntegral (subst_integerMatrix)
open RationalLatticeBox (subst_rectKey)

/-- Conditions on the matrix itself, independent of a choice of decoder. -/
def basisLift (W G X q : PTm n) :=
  nonzero (determinant X q) ⋏ integerMatrix X q ⋏ integerMatrix (ratInv X q) q ⋏
    matEq (metricGram W X q q) G q q

def correctResidue (X R M q : PTm n) :=
  integerMatrix R q ⋏ rectKey X q q M ≐ rectKey R q q M

ipra_subst correctResidue [subst_integerMatrix,subst_rectKey]

theorem decoded_of_basis (ok : Γ ⊢[PRAAx] basisLift W G X q)
    (red : Γ ⊢[PRAAx] correctResidue X (readReduction decoder ctx X Z M q t) M q) :
    Γ ⊢[PRAAx] decodedLift decoder ctx W G X Z M q t := by
  unfold basisLift at ok
  ipra_rcases ok as ⟨nz,ix,inv,gram⟩
  exact .andI nz (.andI ix (.andI inv (.andI red.andE₁ (.andI red.andE₂ gram))))

theorem correct_of_match {Y : PTm n} (iy : Γ ⊢[PRAAx] integerMatrix Y q)
    (same : Γ ⊢[PRAAx] rectKey X q q M ≐ rectKey Y q q M)
    (e : Γ ⊢[PRAAx] R ≐ Y) : Γ ⊢[PRAAx] correctResidue X R M q := by
  ipra_rw [e] using [subst_correctResidue]
  exact .andI iy same

#print axioms decoded_of_basis
#print axioms correct_of_match

end LeanProofs.IPRA.Analysis.RationalSplitColumn
