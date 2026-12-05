import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateBounds
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveRationalExponentialDecay

/-!
# Match the finite rate step to the named negative exponential

Choose the cutoff of the actual finite reciprocal using the independent
negative exponential clock. This keeps the physical spacing and the
precision of the geometric multiplier independent.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedExponentialRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianPositiveRationalExponentialDecay
  (degree_in_cutoff inverseQuery inverse_sample_at named_negative_is_reciprocal negData negF)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open SignedGammaExponentialRateStep (multiplier)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cutoff (A p : PTm n) : PTm n :=
  GaussianRadiusExponentialName.index (A+one) (inverseQuery p)

theorem cutoff_positive (A p : PTm n) : Γ ⊢[PRAAx] le one (cutoff A p) :=
  degree_in_cutoff A one (inverseQuery p)

/-- The actual finite reciprocal agrees with the independently clocked
negative exponential at the same rational physical rate A/(F*S). -/
theorem multiplier_against_named_exponential (A F S p : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] distanceBounded (multiplier A F S (cutoff A p))
      (ap2 negF p (negData A (F*S) one)) two (unit p) :=
  distance_congr (inverse_sample_at A (F*S) one p) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (cross_diagonal_at p (named_negative_is_reciprocal A (F*S) one (positive_product F S hF hS)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedExponentialRate
