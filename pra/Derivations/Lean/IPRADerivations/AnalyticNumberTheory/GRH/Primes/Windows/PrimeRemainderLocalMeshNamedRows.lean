import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderLocalMeshChartTransform

/-! Quantitative replacements for the actual normalized local rows by
independently sampled strict-right and pole-center operands. -/

set_option autoImplicit false
set_option maxHeartbeats 820000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalMeshNamedRows

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalPoleCollar (polePoint)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDeterminantSignTransport (negative_involution)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric)
open GaussianRationalHorner (evaluate positive_product qadd qmul_canonical)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalWeightedApartness (lower_after_relative_error)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open PrimeRemainderCenteredTransform (transform)
open PrimeRemainderLocalMeshChartTransform (fine_transform_distance local_canceled_transform)
open PrimeRemainderLocalMeshOperands (chartLogDerivative meshBase meshIncrement mesh_base_positive
  mesh_increment_positive physical_point_at_vertex retained_mesh_against_progression principal_mesh_against_named_euler
  retained_center_against_observation principal_center_against_observation)
open PrimeRemainderOriginalGermJet (principalStage)
open PrimeRemainderPhysicalLocalTail (physicalPoint)
open PrimeRemainderPrincipalLogDerivative (reportLength)
open PrimeRemainderRetainedLocalRows (normalizedValue)
open PrimeRemainderSignedLocalMean (principalValue)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def retainedFloor (b : PTm n) : PTm n := two*denominatorLinear b
def retainedFloorClock (b : PTm n) : PTm n := binaryLength (num 6*retainedFloor b)

/-- The actual fine-node retained chart value has a paid lower bound
from the original strict-right fractional sample. -/
theorem retained_mesh_value_floor (q o J s a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (h4 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 4*meshBase a S))
    (hs : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) s) :
    Γ ⊢[PRAAx] lower (evaluate (PrimeRemainderChartCenter.retainedTable s q o J)
      (qadd (polePoint J) (physicalPoint a g S j))) one (two*retainedFloor (meshBase a S)) := by
  let b := meshBase a S
  let m := meshIncrement a g S j
  let A := b+m
  let B := retainedFloor b
  let p := retainedFloorClock b
  let V := ap2 RawCharacterFractionalLogName.nameF p (RawCharacterFractionalLogName.data q o A b zero zero b zero)
  let W := RetainedTaylorEvaluationName.scheduled q o J (clock s) (PrimeRemainderRetainedRealChart.vertex J A b)
  have hb := mesh_base_positive a S ha hS
  have hm := mesh_increment_positive a g S j hg hS
  have hgap : Γ ⊢[PRAAx] lt b A :=
    le_congr (succ_eq_add_one b).eqSymm (.eqRefl _) (add_le_add_left b hm)
  have source : Γ ⊢[PRAAx] RawCharacterFractionalLogName.source q o A b b :=
    .andI hq (.andI ho (.andI hb (.andI hgap hb)))
  have denom := positive_product _ _ (Common.one_le_two (Γ := Γ))
    (RetainedFractionalNameInverse.denominator_positive b)
  have twoDen := positive_product _ _ (Common.one_le_two (Γ := Γ)) denom
  have pay := (binary_length_correct (Γ := Γ) (num 6*B)).andE₁
  have smaller : Γ ⊢[PRAAx] le B (unit p) :=
    le_trans (le_congr (one_mul B) (.eqRefl _) (mul_le_mul_right B (Common.one_le_succ (num 5)))) pay
  have gap : Γ ⊢[PRAAx] RawCharacterDyadicRate.gap b A b :=
    .andI (le_of_lt hgap) (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b hgap))
  have floorV : Γ ⊢[PRAAx] lower V one B :=
    RetainedFractionalNameInverse.sample_lower p q o A b zero zero b b source hb gap smaller
  have near := PrimeRemainderRetainedRealChart.value_against_name p (clock s) q o J A b hq ho hb hgap h4
    (add_le_add_right (num 543) hs)
  have paid := distance_radius_mono W V (num 3) (unit p) one (two*B) (unit_positive p) twoDen
    (le_congr (by ipra_ring) (one_mul _).eqSymm pay) near
  have floorW := lower_after_relative_error V W one B one denom (le_refl _) floorV
    (distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _)
      (distance_symmetric _ _ _ _ twoDen paid))
  have same := evaluate_congr (.eqRefl (PrimeRemainderChartCenter.retainedTable s q o J))
    (physical_point_at_vertex J a g S j ha hS)
  exact lower_congr same.eqSymm (.eqRefl _) (.eqRefl _) floorW

/-- The original retained local row is compared with a centered
transform built from an independent progression and center clock. -/
theorem retained_local_against_named_operands (r p c q o J s a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g) (hS : Γ ⊢[PRAAx] le one S)
    (h3 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 3*meshBase a S))
    (hs : Γ ⊢[PRAAx] le (PrimeRemainderRetainedRealLogDerivative.taylorStage r q o J
      (meshBase a S+meshIncrement a g S j) (meshBase a S)) (clock s))
    (hp : Γ ⊢[PRAAx] le (PrimeRemainderRetainedRealLogDerivative.progressionPrecision r q o
      (meshBase a S+meshIncrement a g S j) (meshBase a S)) p)
    (hfs : Γ ⊢[PRAAx] le (retainedFloorClock (meshBase a S)) s)
    (hcs : Γ ⊢[PRAAx] le (PrimeRemainderRetainedLogDerivative.quotientClock r q o J) s)
    (hc : Γ ⊢[PRAAx] le (PrimeRemainderRetainedLogDerivative.quotientClock r q o J)
      (PrimeRemainderRetainedLogDerivative.quotientClock c q o J)) :
    let t := physicalPoint a g S j
    let V := PrimeRemainderRealMeanRows.retained p q o (meshBase a S) (meshIncrement a g S j)
    Γ ⊢[PRAAx] distanceBounded (normalizedValue q o J s t)
      (transform (qnegative V) (PrimeRemainderCenterObservation.retainedObservation c q o J) t)
      (pw a (num 3)*(one+one)) (unit r) := by
  intro t V
  let C := PrimeRemainderChartCenter.retainedTable s q o J
  let x := qadd (polePoint J) t
  let W := chartLogDerivative C x
  let B := retainedFloor (meshBase a S)
  have hU := unit_positive (Γ := Γ) r
  have cap := positive_product _ _ (Common.one_le_two (Γ := Γ))
    (RetainedFractionalNameInverse.denominator_positive (meshBase a S))
  have twoCap := positive_product _ _ (Common.one_le_two (Γ := Γ)) cap
  have h4 := le_trans h3 (mul_le_mul_right (meshBase a S) (le_succ_self (num 3)))
  have e := local_canceled_transform C J a g S j (two*B) ha hS twoCap
    (retained_mesh_value_floor q o J s a g S j hq ho ha hg hS h4 hfs)
  have shifted := retained_mesh_against_progression r p q o J s a g S j hq ho ha hg hS h3 hs hp
  have raw := distance_congr (negative_involution W (qmul_canonical _ _)) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (negative_distance (qnegative W) V one (unit r) hU shifted)
  have center := retained_center_against_observation r s c q o J (Common.pos_of_one_le hq) ho hcs hc
  exact distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (fine_transform_distance a g S j _ _ _ _ one one (unit r) ha hg hS hU raw center)

/-- The actual principal local row uses the same independently
sampled Euler operand with its explicit pole subtraction. -/
theorem principal_local_against_named_operands (r p c q J u a g S j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ha : Γ ⊢[PRAAx] le one a) (hg : Γ ⊢[PRAAx] le one g)
    (hS : Γ ⊢[PRAAx] le one S)
    (h4 : Γ ⊢[PRAAx] le (meshBase a S+meshIncrement a g S j) (num 4*meshBase a S))
    (hNear : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalRealLogDerivative.collarScale q J*meshIncrement a g S j) (meshBase a S))
    (hp : Γ ⊢[PRAAx] le (PrimeRemainderEulerMeanAlignment.principalPrecision r q (meshBase a S)) p)
    (hu : Γ ⊢[PRAAx] le (PrimeRemainderEulerMeanAlignment.principalReport r q J
      (meshBase a S) (meshIncrement a g S j)) u)
    (hcu : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock r q J) u)
    (hc : Γ ⊢[PRAAx] le (PrimeRemainderPrincipalLogDerivative.quotientClock r q J)
      (PrimeRemainderPrincipalLogDerivative.quotientClock c q J)) :
    let t := physicalPoint a g S j
    let b := meshBase a S
    let m := meshIncrement a g S j
    let V := qsub (radiusPoint b m) (ap2 PrincipalRightVaryingMomentName.nameF p
      (PrincipalRightVaryingMomentName.input q (b+m) b zero zero b zero))
    Γ ⊢[PRAAx] distanceBounded (principalValue q J (reportLength u) t)
      (transform V (PrimeRemainderCenterObservation.principalObservation c q J) t)
      (pw a (num 3)*(one+one)) (unit r) := by
  intro t b m V
  let C := PrincipalTaylorSplit.source q J (PrimeRemainderOriginalGermJet.principalStage q J (reportLength u))
  let B := PrimeRemainderPrincipalRealLogDerivative.poleDenominator q
  have hB := positive_product _ _ (Common.one_le_succ (num 7)) hq
  have floor := PrimeRemainderPrincipalRealLogDerivative.report_floor q J u b m hq (mesh_base_positive a S ha hS)
    h4 hNear
  have same := evaluate_congr (.eqRefl C) (physical_point_at_vertex J a g S j ha hS)
  have e := local_canceled_transform C J a g S j B ha hS hB (lower_congr same.eqSymm (.eqRefl _) (.eqRefl _) floor)
  have shifted := principal_mesh_against_named_euler r p q J u a g S j hq ha hg hS hNear hp hu
  have center := principal_center_against_observation r u c q J hq hcu hc
  exact distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (fine_transform_distance a g S j _ _ _ _ one one (unit r) ha hg hS (unit_positive r) shifted center)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLocalMeshNamedRows
