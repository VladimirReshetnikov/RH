import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicEntryReadback
import IPRADerivations.Analysis.Euler.Integration.Decay.GaussianEulerDecayFactorBounds
import IPRADerivations.Analysis.Names.Scaling.GaussianNamedNaturalScale

/-! Compare the literal finite harmonic slope of the centered prime
moment with the original logarithm of the actual geometric rate. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicSlopeLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction)
open GaussianExponentialReference (unit_monotone)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_two_errors)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (natScale natScale_as_product natScale_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderHarmonicEntryReadback (mesh row_at_harmonic_slope)
open RationalGaussianEmbedding (embed_congr)
open RationalHarmonicInterval (horizon)
open RationalNonnegativePowers (fraction_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual nonnegative rational slope with the original factorial
denominator and the original harmonic mesh. -/
def finiteSlope (a s l L : PTm n) : PTm n := radiusPoint (harmonicSlope a s (mesh l) L) (fact L)

/-- The original logarithm sample for `log((s+1)/s)`, scaled by the
exact cubic grid factor. -/
def namedSlope (a s p : PTm n) : PTm n :=
  natScale (pw a (num 3)) (GaussianPositiveRationalLogarithm.sample p (succ s) s)

/-- The original slope is exactly the scaled finite harmonic logarithm
at its own observation clock. -/
theorem finite_slope_readback (a s l L : PTm n)
    (hL : Γ ⊢[PRAAx] le (horizon (succ s) s (mesh l)) L) :
    Γ ⊢[PRAAx] natScale (pw a (num 3)) (GaussianHarmonicLogarithmName.sample l (succ s) s) ≐ finiteSlope a s l L := by
  let C := harmonicSlope a s (mesh l) L
  let F := fact L
  have hF := factorial_positive (Γ := Γ) L
  have expanded := row_at_harmonic_slope l a s L one hL
  have drop := embed_congr (Γ := Γ) (fraction_congr (one_mul C) (.eqRefl F))
  exact (natScale_congr (Common.mul_one_right (pw a (num 3))).eqSymm (.eqRefl _)).eqTrans
    (expanded.eqTrans (drop.eqTrans ((GaussianEulerDecayOrder.fraction_embedding C F hF).eqTrans
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point C F hF))))

private theorem scale_comparison (a s l p L A D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (horizon (succ s) s (mesh l)) L)
    (h : Γ ⊢[PRAAx] distanceBounded (GaussianPositiveRationalLogarithm.sample p (succ s) s)
      (GaussianHarmonicLogarithmName.sample l (succ s) s) A D) :
    Γ ⊢[PRAAx] distanceBounded (finiteSlope a s l L) (namedSlope a s p) (pw a (num 3)*A) D := by
  let E := pw a (num 3)
  let Q := GaussianPositiveRationalLogarithm.sample p (succ s) s
  let W := GaussianHarmonicLogarithmName.sample l (succ s) s
  have near := distance_mul_left_one hD (natural_point_bound E) h
  have left := (natScale_as_product E W).eqSymm.eqTrans (finite_slope_readback a s l L hL)
  exact distance_congr left (natScale_as_product E Q).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_symmetric _ _ _ _ hD near)

/-- The finite factorial slope and the original logarithmic name use
independent observations, with the original two dyadic errors scaled
by the exact cubic grid factor. -/
theorem slope_against_named_log (a s l p L : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hL : Γ ⊢[PRAAx] le (horizon (succ s) s (mesh l)) L) :
    Γ ⊢[PRAAx] distanceBounded (finiteSlope a s l L) (namedSlope a s p)
      (pw a (num 3)*(unit p+unit l)) (unit p*unit l) :=
  scale_comparison a s l p L _ _ (positive_product _ _ (unit_positive p) (unit_positive l)) hL
    (GaussianHarmonicLogarithmName.independent_original p l (succ s) s (.andI (Common.one_le_succ s) hs))

/-- Both the harmonic and original logarithm clocks may be chosen
independently above this floor to reach a prescribed denominator. -/
def clockFloor (a D : PTm n) : PTm n := binaryLength ((pw a (num 3)*two)*D)

/-- An arbitrary tolerated denominator is reached with a constructive
clock and any later finite harmonic and named logarithm observations. -/
theorem slope_against_named_log_at_denominator (a s l p L D : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hD : Γ ⊢[PRAAx] le one D)
    (hL : Γ ⊢[PRAAx] le (horizon (succ s) s (mesh l)) L)
    (hl : Γ ⊢[PRAAx] le (clockFloor a D) l) (hp : Γ ⊢[PRAAx] le (clockFloor a D) p) :
    Γ ⊢[PRAAx] distanceBounded (finiteSlope a s l L) (namedSlope a s p) one D := by
  let c := clockFloor a D
  have hc := unit_positive (Γ := Γ) c
  have near := GaussianHarmonicLogarithmName.independent_original p l (succ s) s (.andI (Common.one_le_succ s) hs)
  have paid := distance_two_errors _ _ (unit p) (unit l) (unit c) (unit_positive p) (unit_positive l) hc
    (unit_monotone hp) (unit_monotone hl) near
  have scaled := scale_comparison a s l p L two (unit c) hc hL paid
  have pay : Γ ⊢[PRAAx] le ((pw a (num 3)*two)*D) (one*unit c) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct ((pw a (num 3)*two)*D)).andE₁
  exact distance_radius_mono _ _ _ _ _ _ hc hD pay scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderHarmonicSlopeLog
