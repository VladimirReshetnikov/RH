import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUniformDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Samples.PrincipalPoleOrdinateFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorRawTerminalAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportVertexAgreement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianDeterminantSignTransport
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalUniformFirstOrderPolynomial

/-! At a fixed nonzero report ordinate the ordinary principal Dirichlet
prefixes stay uniformly bounded as the real part decreases to one. The
bound is the mass of a single fixed corrected Taylor table together with
its terminal comparison error, divided by the original ordinate floor.
Only the required sampling clocks depend on the horizontal refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNonzeroOrdinateUpper

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalHorner (qmul qadd positive_product)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric norm_from_distance_same)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qadd_sub_cancel)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalUniformFirstOrderPolynomial (mass value_bound)
open PrincipalMeanFreePrefix (regularizingFactor)
open PrincipalTaylorCommonRowError (rawHead)
open PrincipalTaylorSharedObservation (rawCorrected)
open PrincipalTaylorRawTerminalAgreement (outerCutoff phaseClock weightClock)
open PrincipalTaylorPoleCorrection (boundaryValue)
open PrincipalPoleOrdinateFloor (height refined_floor_at)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalComparisonSchedule (degreeStage)
open RetainedLocalEvaluatorAgreement (centeredQuery)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RetainedReportVertexAgreement (equivalent_inner_radius)
open RightGridVertexTranslation (centered_vertex_inner_disk)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterWeightedPhaseAgreement (coordinate ordinate)
open GeneratedVertexNormSamples (principalValue)
open ComplexQuarticVariation (weightedPhase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def box (H : PTm n) := num 4+H
def ambient (H : PTm n) := H+num 10*box H

def correctedCap (q J H : PTm n) :=
  let A := anchor J
  let R := ambient H
  let k := degreeStage q J zero R
  let table := ConciseIPRA.PTm.app PrincipalTaylorScheduledTable.scheduledTableF ![q,J,k]
  PrincipalTaylorRawTerminalAgreement.cost q R (monus A one+A) (box H) A + mass table A

def compactCap (q J H : PTm n) :=
  let A := anchor J
  PrincipalTaylorRawTerminalAgreement.cost q (ambient H) (monus A one+A) (box H) A + PrincipalRightUniformDerivative.normCap q J

private theorem corrected_from_reference (N q J H b a j K p C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le b (num 32*a)) (hr : Γ ⊢[PRAAx] le a (num 4*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J zero (ambient H)) N)
    (hp : Γ ⊢[PRAAx] le (phaseClock N q J zero (ambient H) (box H) a b j (b*H) b) p)
    (hK : Γ ⊢[PRAAx] le (weightClock q J zero (ambient H) p b) K) :
    let z := centeredQuery J a b j (b*H) b
    ((Γ ⊢[PRAAx] bounded z (RetainedTaylorDegreeBudget.innerNumerator J) (num 128)) →
      (Γ ⊢[PRAAx] bounded (principalValue q J (degreeStage q J zero (ambient H)) z) C one)) →
    (Γ ⊢[PRAAx] bounded (rawCorrected N q K p a b j (b*H) b (anchor J) z)
      (PrincipalTaylorRawTerminalAgreement.cost q (ambient H) (monus (anchor J) one+anchor J) (box H) (anchor J)+C) one) := by
  intro z ref
  let w := centeredVertex J b H a j
  have phase := vertex_ordinate_bound b H j hb hj
  have cancel := GaussianDeterminantSignTransport.negative_involution (ordinate j (b*H) b)
    (GaussianRationalHorner.ofGaussian_canonical (ComplexPhase.numerator j (b*H)) b hb)
  have imag : Γ ⊢[PRAAx] bounded (ordinate j (b*H) b) H one :=
    bound_congr cancel (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_negative _ _ _ (le_refl one) phase)
  have real : Γ ⊢[PRAAx] bounded (RawCharacterNamedRationalPower.weightCoordinate a b) (num 4) one :=
    bounded_radius_mono _ a b (num 4) one hb (le_refl one)
      (le_congr (Common.mul_one_right a).eqSymm (.eqRefl _) hr) (radius_bounded a b hb)
  have coord : Γ ⊢[PRAAx] bounded (coordinate a b j (b*H) b) (box H) one := bounded_sum_one real imag
  have ord := le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm b H)) hj
  have disk : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    bound_congr (query_eq_vertex J b H a j hb).eqSymm (.eqRefl _) (.eqRefl _)
      (equivalent_inner_radius J w (centered_vertex_inner_disk J b H a j hb hl hr ord hH))
  have comparison := PrincipalTaylorRawTerminalAgreement.against_later_original N q J zero H (box H)
    a b j (b*H) b K p hq hb hb hl phase coord disk hN hp hK
  exact norm_from_distance_same (le_refl one)
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_zero two) comparison) (ref disk)

/-- All terminal corrected prefixes are bounded by one fixed chart table,
regardless of the grid denominator, the vertex, or the terminal cutoff. -/
theorem corrected (N q J H b a j K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le b (num 32*a)) (hr : Γ ⊢[PRAAx] le a (num 4*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J zero (ambient H)) N)
    (hp : Γ ⊢[PRAAx] le (phaseClock N q J zero (ambient H) (box H) a b j (b*H) b) p)
    (hK : Γ ⊢[PRAAx] le (weightClock q J zero (ambient H) p b) K) :
    let z := centeredQuery J a b j (b*H) b
    Γ ⊢[PRAAx] bounded (rawCorrected N q K p a b j (b*H) b (anchor J) z) (correctedCap q J H) one := by
  intro z
  let A := anchor J
  apply corrected_from_reference N q J H b a j K p _ hq hb hl hr hj hH hN hp hK
  intro disk
  exact value_bound _ z A (QuarticTaylorBudgets.anchor_positive J) (PrincipalTaylorCommonCutoff.report_integral_radius J z disk)

/-- Use the contractive quarter chart to avoid taking the mass of the complete reference table. -/
theorem corrected_compact (N q J H b a j K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] le b (two*a)) (hr : Γ ⊢[PRAAx] le a (num 4*b))
    (hj : Γ ⊢[PRAAx] le j (two*(b*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J zero (ambient H)) N)
    (hp : Γ ⊢[PRAAx] le (phaseClock N q J zero (ambient H) (box H) a b j (b*H) b) p)
    (hK : Γ ⊢[PRAAx] le (weightClock q J zero (ambient H) p b) K) :
    let z := centeredQuery J a b j (b*H) b
    Γ ⊢[PRAAx] bounded (rawCorrected N q K p a b j (b*H) b (anchor J) z) (compactCap q J H) one := by
  intro z
  let k := degreeStage q J zero (ambient H)
  have left : Γ ⊢[PRAAx] le b (num 32*a) := le_trans hl (mul_le_mul_right a (le_of_eq_add (d := num 30) (by ipra_ring)))
  apply corrected_from_reference N q J H b a j K p _ hq hb left hr hj hH hN hp hK
  intro _
  let w := centeredVertex J b H a j
  have hw := PrincipalTaylorActiveRadius.centered_vertex_three_eighths_gap J b H a j hb hl hr
    (le_congr (.eqRefl _) (congrMul (.eqRefl two) (mul_comm b H)) hj) hH
  have cw : Γ ⊢[PRAAx] GaussianRationalHorner.canonical w :=
    GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ hb) (RationalNormalForm.normalize_well_formed _ _ hb)
  have sample := PrincipalRightUniformDerivative.scheduled_bound q J k w hq hw cw
  exact bound_congr (GaussianRationalTranslation.evaluate_congr (PrincipalTaylorScheduledTable.scheduled_table_at q J k)
    (query_eq_vertex J b H a j hb)).eqSymm (.eqRefl _) (.eqRefl _) sample

private theorem head_from_corrected (N q J H S j E K p R C : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] le S (R*height j (S*H))) (hn : Γ ⊢[PRAAx] le one N)
    (hphase : Γ ⊢[PRAAx] le (num 7) p) :
    let T := S*E
    let z := centeredQuery J (T+S) T (j*E) (T*H) T
    (Γ ⊢[PRAAx] bounded (rawCorrected N q K p (T+S) T (j*E) (T*H) T (anchor J) z) C one) →
    (Γ ⊢[PRAAx] bounded (rawHead N q K p (T+S) T (j*E) (T*H) T) ((two+C)*R) one) := by
  intro T z bound
  let a := T+S
  let v := radiusPoint (monus (anchor J) one) one
  let F := regularizingFactor (anchor J) z
  let W := rawHead N q K p a T (j*E) (T*H) T
  let U := rawCorrected N q K p a T (j*E) (T*H) T (anchor J) z
  let V := boundaryValue q N (weightedPhase K p a T (j*E) (T*H) T N)
  have hT := positive_product _ _ hS hE
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap E a T :=
    .andI (le_add_right T S) (le_of_eq_add (d := zero) (by dsimp only [T,a]; ipra_ring))
  have start : Γ ⊢[PRAAx] le (unit (zero*E)) N :=
    le_congr ((congrAp2 powF (zero_mul E) (.eqRefl two)).eqTrans (pw_zero two)).eqSymm (.eqRefl _) hn
  have edge : Γ ⊢[PRAAx] bounded V two one := bound_congr (.eqRefl _) (.eqRefl _) (pw_zero two)
    (PrincipalDyadicPoleCorrection.boundary_small N q K p a T (j*E) (T*H) T E zero hq hphase hT hT gap start)
  have add : Γ ⊢[PRAAx] qmul W F ≐ qadd (qmul v W) (qmul z W) :=
    (GaussianRationalCoefficientScaling.qmul_add W v z).eqTrans
      (qadd_congr (GaussianRationalPowerAlgebra.qmul_commutative W v) (GaussianRationalPowerAlgebra.qmul_commutative W z))
  have diff : Γ ⊢[PRAAx] qsub U (qmul W F) ≐ V :=
    (qsub_congr (.eqRefl _) add).eqTrans (qadd_sub_cancel _ _ (GaussianRationalHorner.qmul_canonical _ _))
  have dist : Γ ⊢[PRAAx] distanceBounded U (qmul W F) two one :=
    bound_congr diff.eqSymm (.eqRefl _) (.eqRefl _) edge
  have product := norm_from_distance_same (le_refl one) (distance_symmetric _ _ _ _ (le_refl one) dist) bound
  exact GaussianRationalLowerBounds.cancel_bounded_product W F _ one R
    (GaussianRationalFiniteSum.sum_canonical _ _ _) (le_refl one) hR (refined_floor_at J a S H j E R hS hE hR hz) product

/-- The raw principal head at real part 1+1/E and ordinate j/S−H is
bounded independently of E once its own finite comparison clocks are paid.
The inverse ordinate lower bound R can be fixed on an entire band. -/
theorem shifted_head (N q J H S j E K p R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] le S (R*height j (S*H))) (hn : Γ ⊢[PRAAx] le one N)
    (hphase : Γ ⊢[PRAAx] le (num 7) p)
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J zero (ambient H)) N) :
    let T := S*E
    (Γ ⊢[PRAAx] le (phaseClock N q J zero (ambient H) (box H) (T+S) T (j*E) (T*H) T) p) →
    (Γ ⊢[PRAAx] le (weightClock q J zero (ambient H) p T) K) →
    (Γ ⊢[PRAAx] bounded (rawHead N q K p (T+S) T (j*E) (T*H) T) ((two+correctedCap q J H)*R) one) := by
  intro T hp hK
  let a := T+S
  have hT := positive_product _ _ hS hE
  have hST : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  have left : Γ ⊢[PRAAx] le T (num 32*a) := by dsimp only [a]; ipra_le 31*sl (zero_le T) + 32*sl (zero_le S)
  have right : Γ ⊢[PRAAx] le a (num 4*T) := by dsimp only [a]; ipra_le sl hST + 2*sl (zero_le T)
  have scaled : Γ ⊢[PRAAx] le (j*E) (two*(T*H)) := le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring)
    (mul_le_mul_right E hj)
  exact head_from_corrected N q J H S j E K p R _ hq hS hE hR hz hn hphase
    (corrected N q J H T a (j*E) K p hq hT left right scaled hH hN hp hK)

/-- The shifted unregularized principal head has a compact bound on every fixed nonzero ordinate band. -/
theorem shifted_head_compact (N q J H S j E K p R : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hE : Γ ⊢[PRAAx] le one E)
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hz : Γ ⊢[PRAAx] le S (R*height j (S*H))) (hn : Γ ⊢[PRAAx] le one N)
    (hphase : Γ ⊢[PRAAx] le (num 7) p)
    (hN : Γ ⊢[PRAAx] le (outerCutoff q J zero (ambient H)) N) :
    let T := S*E
    (Γ ⊢[PRAAx] le (phaseClock N q J zero (ambient H) (box H) (T+S) T (j*E) (T*H) T) p) →
    (Γ ⊢[PRAAx] le (weightClock q J zero (ambient H) p T) K) →
    (Γ ⊢[PRAAx] bounded (rawHead N q K p (T+S) T (j*E) (T*H) T) ((two+compactCap q J H)*R) one) := by
  intro T hp hK
  let a := T+S
  have hT := positive_product _ _ hS hE
  have hST : Γ ⊢[PRAAx] le S T := le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hE)
  have left : Γ ⊢[PRAAx] le T (two*a) := by dsimp only [a]; ipra_le sl (zero_le T) + 2*sl (zero_le S)
  have right : Γ ⊢[PRAAx] le a (num 4*T) := by dsimp only [a]; ipra_le sl hST + 2*sl (zero_le T)
  have scaled : Γ ⊢[PRAAx] le (j*E) (two*(T*H)) := le_congr (.eqRefl _) (by dsimp only [T]; ipra_ring)
    (mul_le_mul_right E hj)
  exact head_from_corrected N q J H S j E K p R _ hq hS hE hR hz hn hphase
    (corrected_compact N q J H T a (j*E) K p hq hT left right scaled hH hN hp hK)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalNonzeroOrdinateUpper
