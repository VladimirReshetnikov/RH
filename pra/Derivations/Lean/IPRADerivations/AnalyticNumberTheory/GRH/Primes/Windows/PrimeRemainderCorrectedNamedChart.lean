import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCorrectedLocalPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFineNamedMean

/-! The independent named mean and the corrected Taylor chart refer
to the same original normalized observation. Pay the named error at
the chart denominator before joining the two comparisons. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCorrectedNamedChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderCorrectedLocalPolynomial (absorb_mean_correction correctedPolynomial)
open PrimeRemainderFineNamedMean (namedTarget)
open PrimeRemainderSignedLocalMean (meanCorrection normalizedObservation normalizedPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def nameCost (q a : PTm n) : PTm n :=
  let E := pw a (num 3)*(one+one)
  succ (count q)*(E+E)

def nameClock (q a S K : PTm n) : PTm n :=
  binaryLength (nameCost q a*pw S (succ K))

/-- The full named centered transform at the actual fine point
agrees with the corrected local polynomial on denominator S^(K+1).
Any later admissible named precision preserves this estimate. -/
theorem named_mean_against_corrected_chart (q d J L sBase sTwist a g S j T K E p v c r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a)
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j T)
    (hr : Γ ⊢[PRAAx] le (nameClock q a S K) r)
    (hNamed : Γ ⊢[PRAAx] distanceBounded (normalizedObservation q d J L sBase sTwist a g S j)
      (namedTarget p v c q d J a g S j) (nameCost q a) (unit r))
    (hLocal : Γ ⊢[PRAAx] distanceBounded (normalizedObservation q d J L sBase sTwist a g S j)
      (qadd (evaluate (normalizedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
        (meanCorrection q a g S j)) E (pw S (succ K))) :
    Γ ⊢[PRAAx] distanceBounded (namedTarget p v c q d J a g S j)
      (evaluate (correctedPolynomial q d J L sBase sTwist a g K) (radiusPoint j S))
      (one+(E+pw T (succ K))) (pw S (succ K)) := by
  let D := pw S (succ K)
  let N := nameCost q a
  have hD : Γ ⊢[PRAAx] le one D := pw_one_le hS _
  have hR : Γ ⊢[PRAAx] le one (unit r) := unit_positive r
  have paid : Γ ⊢[PRAAx] le (N*D) (one*unit r) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (binary_length_correct (N*D)).andE₁ (unit_monotone hr))
  have near := distance_radius_mono _ _ _ _ _ _ hR hD paid
    (distance_symmetric _ _ _ _ hR hNamed)
  exact distance_triangle_same _ _ _ _ _ _ hD near
    (absorb_mean_correction q d J L sBase sTwist a g S j T K E hq ha hS hj hLocal)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderCorrectedNamedChart
