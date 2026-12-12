import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEulerMeanAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTaylorMeanAlignment
import IPRADerivations.Analysis.Gamma.Names.Symmetry.GaussianGammaRealValues

/-! The signed Taylor mean at a point immediately to the right of one
is nearly real at every sufficiently late stage. The clocks here serve
only for comparison. Neither the cutoff nor these late stages enter the
determinant used on the contour. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorEuler

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianGammaRealValues (projection projection_distance)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qadd_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open PrimeRemainderRealPolynomial (radius_axis)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderCenterName (source)
open PrimeRemainderEulerMeanAlignment (eulerObservation principalPrecision principalReport observation_against_euler_mean)
open PrimeRemainderEulerMeanRows (poleAndConstant strictRightEulerMean)
open PrimeRemainderLegendreSampleReadback (twistPhaseClock)
open PrimeRemainderPrincipalRealLogDerivative (collarScale)
open PrimeRemainderTaylorMeanAlignment (observation windowClock observation_against_progression)
open PrimeRemainderVariableFiniteEulerName (meanPrecision realRootClock floors_at_later_clocks observed_against_named_mean_paid)
open PrincipalRightVaryingMomentName (input nameF momentClock momentCutoff)
open RationalGaussianEmbedding (axis axis_add axis_multiply axis_negative axis_one canonical_axis_roundtrip)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerLogRecurrence (namedClock namedCutoff)
open RHContourAnchorResidue (residue mean_axis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transfer {x y A B E : PTm n}
    (pos : Γ ⊢[PRAAx] le one E)
    (dist : Γ ⊢[PRAAx] distanceBounded x y A E)
    (real : Γ ⊢[PRAAx] distanceBounded (projection y) y B E) :
    Γ ⊢[PRAAx] distanceBounded (projection x) x (A+(B+A)) E :=
  distance_triangle_same _ _ _ _ _ _ pos (projection_distance _ _ _ _ pos dist)
    (distance_triangle_same _ _ _ _ _ _ pos real (distance_symmetric _ _ _ _ pos dist))

def clock (r q d J b : PTm n) :=
  windowClock r q d J b one+meanPrecision r q d b one+binaryLength (two*denominatorLinear b)

private theorem euler (r q d J b s t : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (hb : Γ ⊢[PRAAx] le one b)
    (hs : Γ ⊢[PRAAx] le (clock r q d J b) s) (ht : Γ ⊢[PRAAx] le s t) :
    let z := eulerObservation s t q d b one
    Γ ⊢[PRAAx] distanceBounded (projection z) z (num 4) (unit r) := by
  intro z
  let X := namedCutoff s b zero+momentCutoff s b zero
  let e := r+binaryLength (RHContourAnchorResidue.error q X)
  let floor := momentClock s b zero
  let p := namedClock s X b zero+floor+twistPhaseClock d e+phasePrecisionFloor (relativeColumnPrecision q e)
  let K := realRootClock X floor p b one
  let c := p+num 552
  let Z := residue q d c p K b one X
  let P := poleAndConstant q b one
  let E := ap2 nameF t (input q (b+one) b zero zero b zero)
  have pos := unit_positive (Γ := Γ) r
  have later : Γ ⊢[PRAAx] le (meanPrecision r q d b one) s :=
    le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hs)
  have guard : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s) :=
    le_trans (binary_length_correct _).andE₁ (unit_monotone (le_trans (le_add_left _ _) hs))
  have hf := floors_at_later_clocks b one X floor p s t
    (le_add_right _ _) (by ipra_le! using [p]) guard
    (le_add_left _ _) (by ipra_le! using [p]) (le_refl _) ht
  have finite := observed_against_named_mean_paid q d b one X floor p r s t src hb
    (le_congr (.eqRefl _) (succ_eq_add_one b) (le_refl _)) later hf
  have approx := RHContourAnchorResidue.close q d c p K b one X r e src (le_refl _)
    (by ipra_le! using [c,p]) (by ipra_le! using [c,p])
  have dist : Γ ⊢[PRAAx] distanceBounded Z (strictRightEulerMean s q d b one E) (one+one) (unit r) :=
    distance_triangle_same _ _ _ _ _ _ pos approx finite
  have real : Γ ⊢[PRAAx] axis (qsub Z P) :=
    axis_add _ _ (RHContourAnchorResidue.real _ _ _ _ _ _ _ _ src.andE₁)
      (axis_negative _ (axis_multiply _ _ (axis_add _ _ (radius_axis _ _ (le_refl _)) axis_one)
        (mean_axis q src.andE₁)))
  have fixed : Γ ⊢[PRAAx] projection (qsub Z P) ≐ qsub Z P :=
    canonical_axis_roundtrip _ (qadd_canonical _ _) real
  have compare := difference_distance _ _ P P _ _ _ pos dist (distance_refl_zero P _ pos)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ pos
      (distance_congr (.eqRefl _) fixed (.eqRefl _) (.eqRefl _)
        (projection_distance _ _ _ _ pos (distance_symmetric _ _ _ _ pos compare))) compare)

/-- Compare both evaluated Taylor tables to the signed real residue sum,
with the pole and the real constant removed before taking the projection. -/
theorem near (r q d J b k u : PTm n) (src : Γ ⊢[PRAAx] source q d)
    (hb : Γ ⊢[PRAAx] le one b) (hC : Γ ⊢[PRAAx] le (collarScale q J) b)
    (hk : Γ ⊢[PRAAx] le (windowClock r q d J b one) k)
    (hu : Γ ⊢[PRAAx] le (principalReport r q J b one) u) :
    let z := observation k u q d J b one
    Γ ⊢[PRAAx] distanceBounded (projection z) z (num 8) (unit r) := by
  intro z
  let s := clock r q d J b
  let t := s+principalPrecision r q b
  have pos := unit_positive (Γ := Γ) r
  have h3 : Γ ⊢[PRAAx] le (b+one) (num 3*b) := by ipra_le! with [hb]
  have hs : Γ ⊢[PRAAx] le (windowClock r q d J b one) s :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have raw := euler r q d J b s t src hb (le_refl _) (le_add_right _ _)
  have e := observation_against_euler_mean r s t u q d J b one
    (.andI src (.andI hb (.andI (le_refl _) (.andI h3
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) hC))))) (le_add_left _ _) hu
  have h := observation_against_progression r s k u q d J b one
    src.andE₁ src.andE₂.andE₁ src.andE₂.andE₂.andE₁ src.andE₂.andE₂.andE₂ hb (le_refl _) h3 hs hk
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (transfer pos (distance_triangle_same _ _ _ _ _ _ pos h e) raw)

#print axioms near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourAnchorEuler
