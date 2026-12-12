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
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNamedDifference (negative_distance)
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
  have block : Γ ⊢[PRAAx] le (mesh l * succ S) L :=
    le_trans (mul_le_mul_left (mesh l) (le_add_right (succ S) S)) hL
  have hslope : Γ ⊢[PRAAx] le (S * A) (M * F) := (harmonic_slope_bounds a S (mesh l) L hMesh block).andE₂
  have aCap : Γ ⊢[PRAAx] le A (M * F) := by ipra_le! with [mul_le_mul_right A hS, hslope]
  have small : Γ ⊢[PRAAx] le M Q := by
    ipra_le! with [hFine, mul_le_mul_left M (by ipra_pos : Γ ⊢[PRAAx] le one (num 3 * M * B))]
      using [requiredDenominator, M, B]
  have linear : Γ ⊢[PRAAx] distanceBounded u w C Q :=
    (multiplier_step A F Q M k hF hQ aCap small (cutoff_positive A _)).andE₂.andE₂
  have first : Γ ⊢[PRAAx] distanceBounded u w one B := by
    ipra_radius_mono linear with [hFine] using [C, B, M, requiredDenominator]
  have second : Γ ⊢[PRAAx] distanceBounded w v one B :=
    negative_distance _ _ _ _ hB (slope_against_named_log_at_denominator a S l p L B hS hB hL hl hp)
  have hw : Γ ⊢[PRAAx] bounded w M one :=
    bounded_negative _ _ _ (le_refl one) (by ipra_radius_mono (radius_bounded A F hF) with [aCap])
  have hu : Γ ⊢[PRAAx] bounded u R one := by
    have first1 : Γ ⊢[PRAAx] distanceBounded u w one one := by ipra_radius_mono first
    dsimp only [R]
    ipra_metric_chain [first1, hw]
  have hv : Γ ⊢[PRAAx] bounded v R one := by
    have second1 : Γ ⊢[PRAAx] distanceBounded w v one one := by ipra_radius_mono second
    dsimp only [R]
    ipra_metric_chain [second1, hw]
  have total : Γ ⊢[PRAAx] distanceBounded u v two B := by ipra_metric_chain [first, second]
  have hB2 : Γ ⊢[PRAAx] B ≐ two * unit t := AggregateChain.unit_succ t
  exact .andI (by ipra_radius_mono total with [hB2]) (.andI hu hv)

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
  ipra_rcases normalized_rate_against_log S a Q N l L r p t hS ha hQ hL hFine hl hp as ⟨hd, hu, hv⟩
  exact power_distance_bound _ _ _ _ _ _ (unit_positive t) hu hv hd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaNormalizedRateLimit
