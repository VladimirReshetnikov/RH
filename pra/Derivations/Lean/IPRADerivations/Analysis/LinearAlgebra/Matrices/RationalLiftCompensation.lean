import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftHeight
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProportionalRatios

/-! # Paying for a lift with a compensated scalar

The archimedean estimate depends only on the fixed factors a, c, R.
The finite test may use a different scalar ρ and comparison value u
at each prime. The signs of the gain and the scalar costs are retained. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedCap)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalFullRankSolver (fullColumns)
open RationalLocalClearing (restrictionCost)
open RationalLocalInversion (scaleMat)
open RationalLogarithmRate (under under_multiply under_scalar_power)
open RationalMatrixAlgebra (integralRect matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPrimeValuation (nonzero value)
open RationalProportionalRatios (compensation)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {H V U m k H' V' U' m' F X d p ρ a b c u R r D S l T : PTm n}
  {α γ δ t θ g : ZT n}

theorem under_compensation (r : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] under (zabs (numeratorOf a)) (denominatorOf a) D α)
    (hc : Γ ⊢[PRAAx] under (zabs (numeratorOf c)) (denominatorOf c) D γ)
    (hr : Γ ⊢[PRAAx] under (zabs (numeratorOf R)) (denominatorOf R) D δ) :
    let M := compensation a c R r
    Γ ⊢[PRAAx] under (zabs (numeratorOf M)) (denominatorOf M) D (α + (γ + ZT.ofNat r * δ)) :=
  under_multiply hd ha (under_multiply hd hc (under_scalar_power r hd hr))

/-- The scalar test is the conclusion of either projected pairing criterion
in `RationalProjectedRatio`. The remaining estimates concern the reference
value b and the comparison scalar u. -/
theorem signed_cap_of_compensation (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
    (h' : Γ ⊢[PRAAx] nonzero (determinant (metricGram H' V' m' k) k))
    (e : Γ ⊢[PRAAx] matEq (pairing H' V' U' m' k) (scaleMat ρ (pairing H V U m k) k k) k k)
    (ha : Γ ⊢[PRAAx] nonzero (determinant (pairing H V U m k) k))
    (hf : Γ ⊢[PRAAx] fullColumns F m' d)
    (hu : Γ ⊢[PRAAx] integralRect p U' m' m')
    (image : Γ ⊢[PRAAx] matEq (matMul F X m' d k) (matMul U' V' m' m' k) m' k)
    (gain : Γ ⊢[PRAAx] zle (value p (gramRatio H V m H' V' m' k)) (-g))
    (test : let M := compensation a c R r
      Γ ⊢[PRAAx] nonzero ρ ⋏ nonzero M ⋏
        zle (value p (multiply a b) + ZT.ofNat r * value p (divide R u) - (t + θ))
          (value p (divide M ρ)))
    (base : Γ ⊢[PRAAx] zle α (value p (multiply a b)))
    (other : Γ ⊢[PRAAx] zle δ (value p (divide R u)))
    (cost : let β := restrictionCost p (metricProjector H' V' m' k) F m' m' d
      Γ ⊢[PRAAx] zle
        (ZT.ofNat S * (ZT.ofNat β + ZT.ofNat k * (t + θ - α - ZT.ofNat r * δ) - g))
        (ZT.ofNat l * signedCap T p)) :
    let M := compensation a c R r
    Γ ⊢[PRAAx] zle (-(ZT.ofNat S * value p (multiplier H V U m k M)))
      (ZT.ofNat l * signedCap T p) := by
  refine signed_cap_of_image hp h h' test.andE₁ e ha test.andE₂.andE₁ hf hu image gain ?_
  ipra_zle zsl cost + 𝔞 (S*k) * zsl test.andE₂.andE₂ + 𝔞 (S*k) * zsl base +
    𝔞 (S*k*r) * zsl other

#print axioms under_compensation
#print axioms signed_cap_of_compensation

end LeanProofs.IPRA.Analysis.RationalLiftCompression
