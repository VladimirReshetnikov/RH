import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaLiteralBaseRows
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaExponentialRateStep
import IPRADerivations.Analysis.Names.Aggregation.AggregateChain

/-! The actual divided geometric step approaches the negative named
logarithmic slope. The estimate also transfers the power that scales
the signed moment, at every encoded order. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedRateLimit

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (harmonicSlope harmonic_slope_bounds)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder
  (distance_radius_mono distance_radius_mono_den distance_symmetric distance_triangle_same norm_from_distance_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalPowerDifference (budget power_distance_bound)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalReciprocal (bounded_negative power qone)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderHarmonicSlopeLog (clockFloor finiteSlope namedSlope slope_against_named_log_at_denominator)
open Products (fact)
open RationalHarmonicInterval (horizon)
open SignedGammaExponentialRateStep (multiplier_step)
open SignedGammaLiteralBaseRows (meshRate)
open SignedGammaLiteralNodeClock (powerClock)
open SignedGammaNamedExponentialRate (cutoff cutoff_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def requiredDenominator (a t : PTm n) : PTm n :=
  (num 3*pw a (num 3)*pw a (num 3))*unit (succ t)

def slopeClock (a t : PTm n) : PTm n := clockFloor a (unit (succ t))

def dividedRate (S a Q N l L r : PTm n) : PTm n :=
  quotient (qsub (meshRate S a Q N l L r) qone) (radiusPoint one Q)

def negativeLogSample (S a p : PTm n) : PTm n := qnegative (namedSlope a S p)

/-- The literal rate divided by the actual fine step is within
2^(-t) of an independently sampled negative logarithmic slope.
The two closed unit-denominator radius bounds are uniform in Q. -/
theorem normalized_rate_against_log (S a Q N l L r p t : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hFine : Γ ⊢[PRAAx] le (requiredDenominator a t) Q)
    (hl : Γ ⊢[PRAAx] le (slopeClock a t) l) (hp : Γ ⊢[PRAAx] le (slopeClock a t) p) :
    let u := dividedRate S a Q N l L r
    let v := negativeLogSample S a p
    let R := one+pw a (num 3)
    Γ ⊢[PRAAx] distanceBounded u v one (unit t) ⋏ bounded u R one ⋏ bounded v R one := by
  intro u v R
  let A := harmonicSlope a S (mesh l) L
  let F := fact L
  let M := pw a (num 3)
  let C := num 3*M*M
  let B := unit (succ t)
  let k := cutoff A (PrimeRemainderNamedMeshClock.clock S a Q N r+powerClock A N r)
  let w := qnegative (finiteSlope a S l L)
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hM : Γ ⊢[PRAAx] le one M := pw_one_le ha _
  have hF := factorial_positive (Γ := Γ) L
  have hMesh := GammaEulerConstantName.mesh_positive (Γ := Γ) (GaussianHarmonicLogarithmName.clock l)
  have block : Γ ⊢[PRAAx] le (mesh l*succ S) L :=
    le_trans (mul_le_mul_left (mesh l) (le_add_right (succ S) S)) hL
  have aCap : Γ ⊢[PRAAx] le A (M*F) :=
    le_trans (le_congr (one_mul A) (.eqRefl _) (mul_le_mul_right A hS))
      (harmonic_slope_bounds a S (mesh l) L hMesh block).andE₂
  have h3 : Γ ⊢[PRAAx] le one (num 3) := Common.one_le_succ two
  have hScale := positive_product _ _ (positive_product _ _ h3 hM) hB
  have small : Γ ⊢[PRAAx] le M Q := le_trans
    (le_congr (Common.mul_one_right M) (by show Γ ⊢[PRAAx] M*(num 3*M*B) ≐ C*B; dsimp [C]; ipra_ring)
      (mul_le_mul_left M hScale)) hFine
  have linear : Γ ⊢[PRAAx] distanceBounded u w C Q :=
    (multiplier_step A F Q M k hF hQ aCap small (cutoff_positive A _)).andE₂.andE₂
  have first : Γ ⊢[PRAAx] distanceBounded u w one B :=
    distance_radius_mono _ _ _ _ _ _ hQ hB (le_congr (.eqRefl _) (one_mul Q).eqSymm hFine) linear
  have second : Γ ⊢[PRAAx] distanceBounded w v one B :=
    negative_distance _ _ _ _ hB (slope_against_named_log_at_denominator a S l p L B hS hB hL hl hp)
  have hw : Γ ⊢[PRAAx] bounded w M one :=
    bounded_negative _ _ _ (le_refl one) (bounded_radius_mono _ _ _ _ _ hF (le_refl one)
      (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) aCap) (radius_bounded A F hF))
  have hu : Γ ⊢[PRAAx] bounded u R one :=
    norm_from_distance_same (le_refl one) (distance_radius_mono_den (le_refl one) hB first) hw
  have hv : Γ ⊢[PRAAx] bounded v R one := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hB (distance_symmetric w v one B hB second)) hw
  have total := distance_triangle_same u w v one one B hB first second
  have pay : Γ ⊢[PRAAx] (one+one)*unit t ≐ one*B :=
    (by ipra_ring : Γ ⊢[PRAAx] (one+one)*unit t ≐ two*unit t).eqTrans
      ((AggregateChain.unit_succ t).eqSymm.eqTrans (one_mul B).eqSymm)
  exact .andI (distance_radius_mono _ _ _ _ _ _ hB (unit_positive t)
    (le_congr (.eqRefl _) pay (le_refl _)) total) (.andI hu hv)

/-- This is the same arbitrary power of the normalized step that
scales the original signed moment. Its error numerator is independent
of the fine denominator and both observation clocks. -/
theorem rate_power_against_log (S a Q N l L r p t K : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (ha : Γ ⊢[PRAAx] le one a) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (horizon (succ S) S (mesh l)) L)
    (hFine : Γ ⊢[PRAAx] le (requiredDenominator a t) Q)
    (hl : Γ ⊢[PRAAx] le (slopeClock a t) l) (hp : Γ ⊢[PRAAx] le (slopeClock a t) p) :
    Γ ⊢[PRAAx] distanceBounded (power (dividedRate S a Q N l L r) K)
      (power (negativeLogSample S a p) K) (budget (one+pw a (num 3)) one K) (unit t) := by
  have compared := normalized_rate_against_log S a Q N l L r p t hS ha hQ hL hFine hl hp
  exact power_distance_bound _ _ _ _ _ _ (unit_positive t) compared.andE₂.andE₁ compared.andE₂.andE₂ compared.andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedRateLimit
