import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginFamilyCharacterMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RightHalfFloorRight
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedRateVertexTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPrincipalRealLogDerivative

/-! A uniform right-axis floor for the product of the actual untwisted tables. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealRightProduct

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open FarRightConcat (blockData)
open FarRightSums (ordinals ownTable)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalFiniteProduct (product_succ)
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values_succ)
open JoinNoGoOrder (lower_mono)
open KappaLinkCollar (collar_scheduled marginIndex pole_on_mesh)
open KappaLinkSearch (product_lower_of_witness)
open MarginFamilyCharacterMargin (characterTable)
open MarginFamilyCharacters (charTableF charData char_block char_table_nonprincipal
  char_table_principal character_nonempty)
open MarginFamilyTable (valueBody value_body_at family_value value_congr)
open PrincipalPrescribedCofinalComparison (cost)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open PrincipalTaylorPrescribedBudget (prescribedStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RealSegmentVertex (real_vertex_canonical)
open RetainedLocalAxisMargin (radiusDenominator radius_positive)
open RetainedTaylorEvaluationName (clock scheduled_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rate (q J : PTm n) := num 4*radiusDenominator q J+CountedDiskPrincipalUniformPole.denominator q J

def retainedDen (q J : PTm n) :=
  num 8*RetainedLocalAxisMargin.denominator q+two*RetainedMobiusRightStripLower.denominator (rate q J)

def principalDen (q J : PTm n) := num 8*q+RightHalfFloorRight.floorDenominator (rate q J)

def denominator (q J : PTm n) := pw (retainedDen q J) (count q)*principalDen q J

private theorem near_axis (J a b R : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (hR : Γ ⊢[PRAAx] le one R)
    (near : Γ ⊢[PRAAx] le (R*monus a b) b) :
    Γ ⊢[PRAAx] distanceBounded (centeredVertex J b zero a zero)
      (centeredVertex J one zero one zero) one R := by
  have eq : Γ ⊢[PRAAx] centeredVertex J b zero a zero ≐ centeredVertex J b zero (b+monus a b) zero := by
    ipra_congr (centeredVertex (var 2) (var 1) zero (var 0) zero : PTm 3)
      with [eq_add_of_le ha,.eqRefl b,.eqRefl J] using [subst_centeredVertex]
  have read := (qsub_congr eq (pole_on_mesh J b hb)).eqTrans
    (PrimeRemainderPrincipalRealLogDerivative.from_pole_increment J b (monus a b) hb)
  apply bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
  ipra_radius_mono (radius_bounded (monus a b) b hb) with [hR,near]

private theorem gap_of_far (a b R : PTm n) (ha : Γ ⊢[PRAAx] le b a)
    (far : Γ ⊢[PRAAx] le b (R*monus a b)) : Γ ⊢[PRAAx] gap R a b := by
  unfold gap
  exact .andI ha (by ipra_le! with [eq_add_of_le ha,far])

theorem retained (q o J k a b s : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (high : Γ ⊢[PRAAx] le a (num 4*b))
    (hclock : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hstage : Γ ⊢[PRAAx] le (clock s) (succ k))
    (paid : Γ ⊢[PRAAx] le (num 8*RetainedMobiusRightStripLower.denominator (rate q J)) (unit s)) :
    Γ ⊢[PRAAx] lower (evaluate (ownTable q o J k) (centeredVertex J b zero a zero))
      one (retainedDen q J) := by
  let z := centeredVertex J b zero a zero
  let R := rate q J
  let D := num 4*radiusDenominator q J
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [radius_positive (Γ := Γ) q J] using [D]
  have hR : Γ ⊢[PRAAx] le one R := by ipra_pos with [hD] using [R,rate]
  have hA : Γ ⊢[PRAAx] le one (num 8*RetainedLocalAxisMargin.denominator q) := by
    ipra_pos with [RetainedLocalAxisMargin.denominator_positive (Γ := Γ) q]
  have hB := RetainedRateVertexTransfer.denominator_positive (Γ := Γ) R
  have hF : Γ ⊢[PRAAx] le one (retainedDen q J) := by ipra_pos with [hA] using [retainedDen]
  refine .orE (le_total (R*monus a b) b) ?_ ?_
  · ipra_branch near with [hq,ho,hb,ha,high]
    have ready := (RetainedCenterVertexCollar.vertex_source q o J b zero a zero hq ho hb
      (le_trans ha (le_of_eq_add (d := num 31*a) (by ipra_ring))) high (zero_le _) (zero_le _)).andE₂.andE₂
    have raw := collar_scheduled q o J z (succ k) hq ho ready
      (distance_radius_mono_den hD.wk (le_add_right D _) (near_axis J a b R hb ha hR.wk near))
      hclock.wk
    exact lower_mono _ _ _ _ _ hA.wk hF.wk
      (lower_congr (scheduled_at q o J (succ k) z) (.eqRefl _) (.eqRefl _) raw)
      (by ipra_le! using [retainedDen])
  · ipra_branch far
    have hg := gap_of_far a b R ha.wk far
    have raw := RetainedRateVertexTransfer.stored_at_rate q o J (succ k) a b zero zero s R
      hq.wk ho.wk hb.wk hR.wk hg.andE₂ high.wk (zero_le _) (zero_le _) hstage.wk paid.wk
    exact lower_mono _ _ _ _ _ (by ipra_pos with [hB.wk]) hF.wk
      (lower_congr (values_succ q J (succ k) z o ho.wk) (.eqRefl _) (.eqRefl _) raw)
      (by ipra_le! using [retainedDen,R])

theorem principal (q J L a b : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (high : Γ ⊢[PRAAx] le a (num 4*b))
    (paid : Γ ⊢[PRAAx] le (cost q J*RightHalfFloorRight.floorDenominator (rate q J)) (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L)))
      (centeredVertex J b zero a zero)) one (principalDen q J) := by
  let R := rate q J
  let D := CountedDiskPrincipalUniformPole.denominator q J
  have hD : Γ ⊢[PRAAx] le one D := by ipra_pos with [hq] using [D,CountedDiskPrincipalUniformPole.denominator]
  have hR : Γ ⊢[PRAAx] le one R := by ipra_pos with [hD] using [R,rate]
  have h8q : Γ ⊢[PRAAx] le one (num 8*q) := by ipra_pos with [hq]
  have hF : Γ ⊢[PRAAx] le one (principalDen q J) := by ipra_pos with [h8q] using [principalDen]
  refine .orE (le_total (R*monus a b) b) ?_ ?_
  · ipra_branch near with [hq,hL,hb,ha,high]
    have bounds := centered_vertex_three_eighths_gap J b zero a zero hb (le_trans ha (le_of_eq_add (d := a) (by ipra_ring)))
      high (zero_le _) (zero_le _)
    have raw := CountedDiskPrincipalUniformPole.stored_lower q J L _ hq hL bounds
      (real_vertex_canonical J b a hb)
      (distance_radius_mono_den hD.wk (le_add_left D _) (near_axis J a b R hb ha hR.wk near))
    exact lower_mono _ _ _ _ _ h8q.wk hF.wk raw (by ipra_le! using [principalDen])
  · ipra_branch far
    have raw := RightHalfFloorRight.vertex_lower q J L b zero a zero R
      hq.wk hL.wk hb.wk hR.wk (gap_of_far a b R ha.wk far) high.wk (zero_le _) (zero_le _) paid.wk
    exact lower_mono _ _ _ _ _ (RightHalfFloorRight.floor_denominator_positive R hR.wk) hF.wk raw
      (by ipra_le! using [principalDen,R])

theorem at_real (q J k L a b s : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le b a) (high : Γ ⊢[PRAAx] le a (num 4*b))
    (hclock : Γ ⊢[PRAAx] le (clock (marginIndex q J)) (succ k))
    (hstage : Γ ⊢[PRAAx] le (clock s) (succ k))
    (retainedPaid : Γ ⊢[PRAAx] le (num 8*RetainedMobiusRightStripLower.denominator (rate q J)) (unit s))
    (principalPaid : Γ ⊢[PRAAx] le (cost q J*RightHalfFloorRight.floorDenominator (rate q J))
      (unit (prescribedStage q J L))) :
    Γ ⊢[PRAAx] lower (evaluate (characterTable q J k (reportSplitStage q J L))
      (centeredVertex J b zero a zero)) one (denominator q J) := by
  let z := centeredVertex J b zero a zero
  let kp := reportSplitStage q J L
  let os := ordinals (succ (count q))
  let y := charData q J k kp
  let x := blockData os y z
  have hr : Γ ⊢[PRAAx] le one (retainedDen q J) := by
    ipra_pos with [RetainedLocalAxisMargin.denominator_positive (Γ := Γ) q] using [retainedDen]
  have hp : Γ ⊢[PRAAx] le one (principalDen q J) := by ipra_pos with [hq] using [principalDen]
  have nonprincipal := product_lower_of_witness (valueBody charTableF) (count q) x (retainedDen q J) hr
    (lower_congr
      ((value_body_at charTableF _ _ _ _).eqTrans
        (value_congr ((char_block q J k kp _ (lt_of_lt_of_le Prf.hyp0 (le_succ_self _))).eqTrans
          (char_table_nonprincipal q _ J k kp Prf.hyp0)) (.eqRefl z))).eqSymm
      (.eqRefl _) (.eqRefl _) (retained q _ J k a b s hq.wk Prf.hyp0 hb.wk ha.wk high.wk
        hclock.wk hstage.wk retainedPaid.wk))
  have main := lower_congr
    (value_congr ((char_block q J k kp (count q) (Order.lt_succ_of_le (le_refl _))).eqTrans
      (char_table_principal q J k kp)).eqSymm (.eqRefl z)) (.eqRefl _) (.eqRefl _)
    (principal q J L a b hq hL hb ha high principalPaid)
  exact lower_congr ((family_value charTableF os y z (succ (count q)) (succ (count q)) (le_refl _)
    (character_nonempty q J k kp)).eqTrans ((product_succ (valueBody charTableF) (count q) x).eqTrans
      (qmul_congr (.eqRefl _) (value_body_at charTableF _ _ _ (count q))))).eqSymm
    (one_mul one) (.eqRefl _) (product_lower _ _ _ _ _ _ (pw_one_le hr (count q)) hp nonprincipal main)

#print axioms at_real

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealRightProduct
