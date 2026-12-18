import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftLogarithm
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftValuation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductLogarithm

/-! # Signed height of the common lift multiplier

At a prime, credit the negative valuation of the Gram ratio against the
projection cost and the scalar correction. Only the reference multiplier
enters the product formula, so the other lift can vary at each prime.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedCap signedBounds
  finitePrice remove_factor signed_log_height)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalArithmetic (multiply)
open RationalDivision (positive divide)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (restrictionCost)
open RationalLocalInversion (scaleMat)
open RationalLogarithmRate (under)
open RationalMatrixAlgebra (integralRect matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H V U m k H' V' U' m' F X d p ρ M x D S r T N : PTm n}
  {a b c g : ZT n}

theorem signed_cap_of_image (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (h' : Γ ⊢[PRAAx] nonzero (determinant (metricGram H' V' m' k) k))
    (hr : Γ ⊢[PRAAx] nonzero ρ)
    (e : Γ ⊢[PRAAx] matEq (pairing H' V' U' m' k) (scaleMat ρ (pairing H V U m k) k k) k k)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hm : Γ ⊢[PRAAx] nonzero M)
    (hf : Γ ⊢[PRAAx] fullColumns F m' d)
    (hu : Γ ⊢[PRAAx] integralRect p U' m' m')
    (image : Γ ⊢[PRAAx] matEq (matMul F X m' d k) (matMul U' V' m' m' k) m' k)
    (gain : Γ ⊢[PRAAx] zle (value p (gramRatio H V m H' V' m' k)) (-g))
    (cost : let β := restrictionCost p (metricProjector H' V' m' k) F m' m' d
      Γ ⊢[PRAAx] zle (ZT.ofNat S*(ZT.ofNat β - ZT.ofNat k*value p (divide M ρ) - g))
        (ZT.ofNat r*signedCap T p)) :
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S*value p (multiplier H V U m k M)))
      (ZT.ofNat r*signedCap T p) := by
  refine remove_factor hp (ratio_of_image hp h h' hr e ha hm hf hu image) ?_
  ipra_zle 𝔞 S*zsl gain + zsl cost

theorem height_of_energy (hd : Γ ⊢[PRAAx] le one D)
    (hs : Γ ⊢[PRAAx] symmetric H m) (hp : Γ ⊢[PRAAx] positivePivots H m)
    (hg : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hx : Γ ⊢[PRAAx] positive x)
    (bound : Γ ⊢[PRAAx] loewnerLe (metricGram H (matMul U V m m k) m k)
      (scaleMat (multiply x x) (metricGram H V m k) k k) k)
    (small : Γ ⊢[PRAAx] under (zabs (numeratorOf x)) (denominatorOf x) D a)
    (other : Γ ⊢[PRAAx] under (zabs (numeratorOf M)) (denominatorOf M) D b)
    (cover : Γ ⊢[PRAAx] lt (denominatorOf (power (multiplier H V U m k M) S)) N)
    (places : Γ ⊢[PRAAx] signedBounds T N (multiplier H V U m k M) S r)
    (finite : Γ ⊢[PRAAx] finitePrice T N r D c) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat (S*k)*(a+b)+c) := by
  have h := signed_log_height hd cover places
    (under_multiplier_of_energy hd hs hp hg ha hx bound small other) finite
  ipra_zle zsl h

#print axioms signed_cap_of_image
#print axioms height_of_energy

end LeanProofs.IPRA.Analysis.RationalLiftCompression
