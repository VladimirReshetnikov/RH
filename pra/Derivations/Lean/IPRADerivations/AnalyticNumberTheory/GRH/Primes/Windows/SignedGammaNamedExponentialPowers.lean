import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNamedExponentialRate
import IPRADerivations.Analysis.Exponential.IntegerPowers.GaussianBoundedIntegerExponentialSample

/-!
# Compare the mesh multiplier powers with exponential observations

The computed multiplier is held fixed across the requested mesh nodes.
The bounded integer exponential estimate pays for the common initial
multiplier error and compares its actual powers with the named
exponential of the corresponding scaled arguments.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedExponentialPowers

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialSample (sampleBudget)
open GaussianBoundedIntegerExponentialStages (point)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameEquivalence (cross_diagonal_at)
open GaussianNameRingLaws (negativeF negativeData)
open GaussianPositiveRationalExponentialDecay (actual_positive_input negData negF)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (power)
open SignedGammaExponentialRateStep (multiplier multiplier_step)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive multiplier_against_named_exponential)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exponentialAt (A F S p E i : PTm n) : PTm n :=
  point (negativeF constantF) p E i (A+one) (negativeData (radiusPoint A (F*S)))

/-- Compare the literal geometric factor at every node in one independent
physical mesh with the exponential of that node's scaled argument. -/
theorem multiplier_power_against_exponential (A F S C p E i : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] le A (C*F)) (small : Γ ⊢[PRAAx] le C S)
    (hE : Γ ⊢[PRAAx] le one E) (hi : Γ ⊢[PRAAx] le i E) :
    Γ ⊢[PRAAx] distanceBounded (power (multiplier A F S (cutoff A p)) i)
      (exponentialAt A F S p E i) (sampleBudget E i (A+one) one (num 4)) (unit p) := by
  let f := negativeF constantF
  let R := A+one
  let y := radiusPoint A (F*S)
  let x := negativeData y
  let u := multiplier A F S (cutoff A p)
  have hFS := positive_product F S hF hS
  have hf : Γ ⊢[PRAAx] GaussianRadiusExponentialName.input f R x :=
    GaussianExponentialInverse.negative_input constantF R y (actual_positive_input A (F*S) one hFS)
  have first : Γ ⊢[PRAAx] distanceBounded (point f p E one R x)
      (ap2 negF p (negData A (F*S) one)) two (unit p) :=
    cross_diagonal_at p (GaussianBoundedIntegerExponentialSample.one_cross f E R x hf hE)
  have second := multiplier_against_named_exponential A F S p hF hS
  have firstNode : Γ ⊢[PRAAx] distanceBounded (point f p E one R x) u (num 4) (unit p) :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ (unit_positive p) first
        (distance_symmetric _ _ _ _ (unit_positive p) second))
  have hu := (multiplier_step A F S C (cutoff A p) hF hS cap small (cutoff_positive A p)).andE₁
  exact distance_symmetric _ _ _ _ (unit_positive p)
    (GaussianBoundedIntegerExponentialSample.prefix_error f p E i R x u one (num 4) hf hu firstNode hi)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNamedExponentialPowers
