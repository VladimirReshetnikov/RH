import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RetainedCharacterCardinality
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFiniteEulerMeanSchedule

/-! The literal augmented normalization and the totient normalization
agree, so the original direct projection needs no rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianRationalTravelScaling (diagonal_point)
open GaussianReciprocalHorner (qmul_one_right)
open GeneratedExponentTables (count)
open PrimeRemainderCenterName (source)
open PrimeRemainderDirectTwistedPrefix (activeCutoff directProjection)
open PrimeRemainderEulerMeanRows (strictRightEulerMean)
open PrimeRemainderFiniteEulerMeanAlignment (floors originals)
open PrimeRemainderFiniteEulerMeanCompare (totientProjection)
open PrimeRemainderFiniteEulerMeanSchedule (meanPrecision observed_against_named_mean_paid)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderObservedEntryFold (Observation)
open PrincipalRightVaryingMomentName (nameF input)
open RetainedCharacterCardinality (augmented_count_eq_totient)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual direct finite expression agrees exactly with the
expression written with the analytic mean's divisor. -/
theorem normalized_projection_eq (o : Observation) (smoothing : SmoothingData) (x p : PTm n)
    (hq : Γ ⊢[PRAAx] le one (scalarAt smoothing.modulus x)) :
    Γ ⊢[PRAAx] totientProjection o smoothing x p ≐ directProjection o smoothing x p := by
  let q := scalarAt smoothing.modulus x
  let C := succ (count q)
  let V := directProjection o smoothing x p
  have hC : Γ ⊢[PRAAx] le one C := Common.one_le_succ _
  have normalize : Γ ⊢[PRAAx] radiusPoint C (phi q) ≐ qone :=
    (radius_congr (.eqRefl _) (augmented_count_eq_totient q hq).eqSymm).eqTrans (diagonal_point C hC)
  exact (qmul_congr normalize (.eqRefl V)).eqTrans
    ((qmul_commutative qone V).eqTrans (qmul_one_right V (sum_canonical _ _ _)))

/-- At the common original observation floors, the original zeroth
projection is directly within one dyadic unit of the named principal
and retained Euler mean. -/
theorem literal_projection_against_named_mean (o : Observation) (smoothing : SmoothingData) (r x b floor p t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) :
    let q := scalarAt smoothing.modulus x
    let d := scalarAt smoothing.twist x
    let X := activeCutoff o x
    let s := meanPrecision r q d b
    (Γ ⊢[PRAAx] source q d) →
    (Γ ⊢[PRAAx] originals o x b X floor p) →
    (Γ ⊢[PRAAx] floors b X floor p s t) →
    let E := ap2 nameF t (input q (succ b) b zero zero b zero)
    (Γ ⊢[PRAAx] distanceBounded (directProjection o smoothing x (p+num 552)) (strictRightEulerMean s q d b one E)
      one (unit r)) := by
  intro q d X s hs ha hf E
  exact distance_congr (normalized_projection_eq o smoothing x (p+num 552) hs.andE₁) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (observed_against_named_mean_paid o smoothing r x b floor p t hb hs ha hf)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderFiniteEulerMeanLiteral
