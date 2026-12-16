import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingNondegenerate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalIsometricTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplementaryGain

/-! # Complementary data from two isometries

Use the original difference of the source and image pairings for
the divisibility test. The left inverse modulo the common subspace
supplies the pivots of the second Gram matrix. Spanning modulo
that subspace then forces nonsingularity of the integral quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8700

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArgmin (rationalLE)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_symm)
open RationalIntegerNormalization (normalize)
open RationalLocalInversion (scaleMat subst_scaleMat determinant_scaleMat)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub subst_matSub)
open RationalMetricPairing
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H U V X Y b m C L Z M A K B J : PTm n}

def pairingDifference (G H U V X Y b m : PTm n) :=
  matSub (pairing H X Y b m)
    (pairing G (matMul U X b b m) (matMul V Y b b m) b m) m m

def pairingMultiple (G H U V X Y b m M Z : PTm n) :=
  matEq (scaleMat (natCode M) Z m m) (pairingDifference G H U V X Y b m) m m

ipra_subst pairingDifference [subst_matMul,subst_matSub,subst_pairing]
ipra_subst pairingMultiple [subst_matEq,subst_scaleMat,subst_natCode,subst_pairingDifference]

theorem isometry_complements
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b)
    (span : Γ ⊢[PRAAx] spansModulo U V X C b b m)
    (ind : Γ ⊢[PRAAx] independentModulo U V Y L b b m)
    (int : Γ ⊢[PRAAx] integerMatrix Z m)
    (div : Γ ⊢[PRAAx] pairingMultiple G H U V X Y b m M Z)
    (hx : Γ ⊢[PRAAx] rationalLE (determinant (metricGram H X b m) m) (normalize (ZT.ofNat A) K))
    (hy : Γ ⊢[PRAAx] rationalLE (determinant (metricGram H Y b m) m) (normalize (ZT.ofNat B) J)) :
    Γ ⊢[PRAAx] complements H X Y (transport U V Y b m) Z b m M A K B J := by
  have left := matEq_trans (matMul_assoc L (matSub U V b b) Y m b b m) ind
  have pos := positivePivots_metricGram_of_leftInv H _ Y b m sh ph left
  have moved := transport_pairing X Y m sh ph hu hv
  have eq := matEq_trans div (matEq_symm moved.andE₂)
  have nz := difference_nondegenerate sh ph hu hv (transport_image V Y m sh ph hu) span ind
  have scaled := nonzero_of_rationalEq nz (determinant_congr_matEq _ _ _ eq)
  have prod := nonzero_of_rationalEq scaled (rationalEq_symm (determinant_scaleMat _ _ _))
  exact .andI pos (.andI moved.andE₁ (.andI int (.andI ((nonzero_multiply_iff _ _).iffMp prod).andE₂
    (.andI eq (.andI hx hy)))))

#print axioms isometry_complements

end LeanProofs.IPRA.Analysis.PairedDiscriminants
