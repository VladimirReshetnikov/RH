import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaNamedGeometricCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderHarmonicSlopeLog

/-! The actual named logarithm of the powered geometric ratio can
use the original factorial-cleared slope at a constructive clock. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianHarmonicLogarithmPower (scaledData scaledF original_logarithm_power)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_two_errors)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderHarmonicEntryReadback (mesh)
open PrimeRemainderHarmonicSlopeLog (finite_slope_readback)
open SignedGammaNamedGeometricCenter (slopeData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (p a : PTm n) : PTm n := GaussianNamedNaturalScale.clock p (pw a (num 3))

def horizon (p B a : PTm n) : PTm n :=
  RationalHarmonicInterval.horizon (succ B) B (mesh (clock p a))

def numerator (p B a : PTm n) : PTm n :=
  harmonicSlope a B (mesh (clock p a)) (horizon p B a)

def denominator (p B a : PTm n) : PTm n := fact (horizon p B a)

/-- The cofinal finite slope is the actual scaled harmonic name at its
computed precision, with the original factorial denominator. -/
theorem slope_sample (p B a : PTm n) :
    Γ ⊢[PRAAx] ap2 scaledF p (scaledData (succ B) B (pw a (num 3))) ≐
      radiusPoint (numerator p B a) (denominator p B a) := by
  let M := pw a (num 3)
  let x := GaussianHarmonicLogarithmName.data (succ B) B
  have scaled := GaussianNamedNaturalScale.sample_at (Γ := Γ) GaussianHarmonicLogarithmName.nameF p M M x
  exact scaled.eqTrans (finite_slope_readback a B (clock p a) (horizon p B a) (le_refl _))

/-- The original positive logarithm of the powered ratio and its
literal factorial slope have independent observation clocks. -/
theorem slope_against_named (p q B a : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF p (slopeData B (pw a (num 3))))
      (radiusPoint (numerator q B a) (denominator q B a)) (unit p+unit q) (unit p*unit q) := by
  have same := original_logarithm_power (succ B) B (pw a (num 3)) (.andI (Common.one_le_succ B) hB)
  exact distance_congr (.eqRefl _) (slope_sample q B a) (.eqRefl _) (.eqRefl _)
    (GaussianNameEquivalence.cross_at _ _ _ _ p q same)

/-- Either clock may be advanced independently to obtain the prescribed
denominator, including a precision depending on a previously fixed fine mesh. -/
theorem slope_against_named_at_denominator (p q B a D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hp : Γ ⊢[PRAAx] le (binaryLength (two*D)) p)
    (hq : Γ ⊢[PRAAx] le (binaryLength (two*D)) q) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF p (slopeData B (pw a (num 3))))
      (radiusPoint (numerator q B a) (denominator q B a)) one D := by
  let c := binaryLength (two*D)
  have hc := unit_positive (Γ := Γ) c
  have first := slope_against_named p q B a hB
  have paid := distance_two_errors _ _ (unit p) (unit q) (unit c)
    (unit_positive p) (unit_positive q) hc (unit_monotone hp) (unit_monotone hq) first
  have pay : Γ ⊢[PRAAx] le (two*D) (one*unit c) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm (binary_length_correct (two*D)).andE₁
  exact distance_radius_mono _ _ _ _ _ _ hc hD pay paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricSlope
