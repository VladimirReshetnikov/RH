import IPRADerivations.Algebra.DividedPowers.SepticSquareSeries
import IPRADerivations.Algebra.FiniteSeries.RationalInput
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticPower

/-! # Clearing the fixed septic series for any prime at least three

Use numerator 2p at the current prime, even though the rational
series itself was defined with numerator six and denominator three.
The size and defining polynomial of the coefficient algebra are free. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Analysis.RationalQuadraticExponential (series_prefix)
open TableRing Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem septic_grid_prefix (p k F R S X d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p) :
    Γ ⊢[PRAAx] scaledPrefix p k F R S X (succ d) (septicRationalSeries d)
      (scaledRationalSeries p k F R S X d (septicRationalSeries d)) := by
  ipra_rw [← septic_series_ratio p d (le_trans Common.one_le_two hp.andE₁)]
    using [subst_scaledPrefix,subst_scaledRationalSeries]
  exact series_prefix _ _ _ _ _ _ _ _ _ _ hp h3 (.eqRefl _)

theorem septic_grid_input [CoordinateCoefficients] [MonicCoefficients] (p k F R S d i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (h3 : Γ ⊢[PRAAx] le (succ two) p)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F)) (hi : Γ ⊢[PRAAx] le i d) :
    let X := coeffUnit (pw p k) F R S
    let Y := septicRationalSeries d
    Γ ⊢[PRAAx] clearedTable p k (pw p i) F (entry (rationalInput F d Y) i)
      (entry (scaledRationalSeries p k F R S X d Y) i) :=
  cleared_rational_input _ _ _ _ _ _ _ _ _ hp hq hF hR
    (MonicCoefficients.unit_basis _ _ _ _ hq hF hR) (CoordinateCoefficients.coordinate_scale _ _)
    hi (septic_grid_prefix _ _ _ _ _ _ _ hp h3)

#print axioms septic_grid_prefix
#print axioms septic_grid_input

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
