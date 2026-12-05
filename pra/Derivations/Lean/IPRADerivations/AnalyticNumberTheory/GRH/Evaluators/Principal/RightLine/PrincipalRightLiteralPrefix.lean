import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPrefixAlignment
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPrefixAnchor
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightUnitPrefix

/-! Align the two original right queries with one retained principal cutoff and clock. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder
  (distance_congr distance_radius_mono_den distance_radius_scale distance_triangle_same)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRootSchedule (binaryLength)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left)
open PrincipalRawRightStripReport (original_precision)
open PrincipalRightPrefixAlignment (prefix_at_later_clock)
open PrincipalRightPrefixAnchor (prefix_at_anchor)
open PrincipalRightRawDifference (adjacentQuotient)
open PrincipalRightRealWeightDifference (weightFloor)
open PrincipalRightUnitPrefix (cutoff mixedUnitPrefix unitPrefix)
open PrincipalTaylorCommonRowError (rawHead subst_rawHead)
open PrincipalTaylorOuterRows (samplingClock)
open PrincipalTaylorPrescribedAgreement (workingPrecision)
open PrincipalTaylorPrescribedBudget (activeShell prescribedStage)
open QuarticTaylorBudgets (termCountFor)
open QuarticTaylorCoefficientProgram (anchor)
open RawCharacterCommonTaylorRow (observationClockAtRadius)
open RawCharacterPrunedSampling (inputPrecision)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourcePhaseClock (q J L : PTm n) : PTm n :=
  inputPrecision (workingPrecision q J (prescribedStage q J L)) (cutoff q J L)

def sourceWeightClock (q J L S : PTm n) : PTm n :=
  let k := prescribedStage q J L
  let t := activeShell q J (workingPrecision q J k) k
  samplingClock q J k (binaryLength q+two*t) (sourcePhaseClock q J L) S

theorem phase_clock_le_source (q J L S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (sourcePhaseClock q J L) (sourceWeightClock q J L S) := by
  let k := prescribedStage q J L
  let B := binaryLength q+two*activeShell q J (workingPrecision q J k) k
  let p := sourcePhaseClock q J L
  let v := observationClockAtRadius p B (anchor J) (termCountFor q J k)
  have enter : Γ ⊢[PRAAx] le p v := le_trans (le_add_right p _) (le_add_right _ _)
  have mesh : Γ ⊢[PRAAx] le v (v*S) :=
    le_congr (Common.mul_one_right v) (.eqRefl _) (mul_le_mul_left v hS)
  exact le_trans enter (le_trans mesh (le_trans (le_succ_self _) (le_add_right _ _)))

theorem clock_le_anchor_floor (p S : PTm n) : Γ ⊢[PRAAx] le p (weightFloor p one S) := by
  have h : Γ ⊢[PRAAx] le p (rawClock p one) :=
    le_trans (le_congr (Common.mul_one_right p) (.eqRefl _) (le_succ_self (p*one))) (le_add_right _ _)
  exact le_trans h (maximum_left _ _)

theorem source_phase_at_least_seven (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (num 7) (sourcePhaseClock q J L) :=
  le_trans (original_precision q J L hq).andE₁ (le_trans (le_add_right _ _) (le_add_right _ _))

private theorem literal_prefix_against_later (q J L S H i j X K p T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hi : Γ ⊢[PRAAx] le (two*T) i)
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hp : Γ ⊢[PRAAx] le (sourcePhaseClock q J L) p)
    (hsource : Γ ⊢[PRAAx] le (sourceWeightClock q J L T) K) :
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    Γ ⊢[PRAAx] distanceBounded (mixedUnitPrefix q J L i T j (S*H) S)
      (rawHead X q K p i T j (S*H) S) (num 65*U+(X*num 4)*Q) (Q*U) :=
  prefix_at_later_clock (cutoff q J L) X q (sourceWeightClock q J L T) K (sourcePhaseClock q J L) p
    i T j (S*H) S hq hX hcut (source_phase_at_least_seven q J L hq) hT hi hS
    (phase_clock_le_source q J L T hT) hsource hp

/-- Retime the literal base value to the normalized real anchor on an independent ordinate grid. -/
theorem literal_mixed_anchor_against_normalized (q J L S H j X K p T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hp : Γ ⊢[PRAAx] le (sourcePhaseClock q J L) p)
    (hsource : Γ ⊢[PRAAx] le (sourceWeightClock q J L T) K)
    (hfloor : Γ ⊢[PRAAx] le (weightFloor p one T) K) :
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    let C := num 65*U+(X*num 4)*Q
    Γ ⊢[PRAAx] distanceBounded (mixedUnitPrefix q J L (two*T) T j (S*H) S)
      (rawHead X q K p two one j (S*H) S) (C+(X*num 18)*Q) (Q*U) := by
  intro U Q C
  have hQ := positive_product (Γ := Γ) _ _ (Common.one_le_succ (num 63)) hX
  have hU := unit_positive (Γ := Γ) (sourcePhaseClock q J L)
  have literal := literal_prefix_against_later q J L S H (two*T) j X K p T hq hS hT (le_refl _) hX hcut hp hsource
  have anchor := distance_radius_mono_den hU (unit_monotone hp)
    (prefix_at_anchor X q K p T j (S*H) S hq hT hS hfloor)
  exact distance_triangle_same _ _ _ _ _ _ (positive_product _ _ hQ hU) literal
    (distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (mul_comm U Q) (distance_radius_scale hU hQ anchor))

/-- Retime the two literal queries while keeping their real step independent of the ordinate grid. -/
theorem literal_mixed_adjacent_against_normalized (q J L S H j X K p T : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hT : Γ ⊢[PRAAx] le one T)
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hp : Γ ⊢[PRAAx] le (sourcePhaseClock q J L) p)
    (hsource : Γ ⊢[PRAAx] le (sourceWeightClock q J L T) K)
    (hfloor : Γ ⊢[PRAAx] le (weightFloor p one T) K) :
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    let C := num 65*U+(X*num 4)*Q
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (mixedUnitPrefix q J L (two*T) T j (S*H) S)
        (mixedUnitPrefix q J L (succ (two*T)) T j (S*H) S) T)
      (adjacentQuotient (rawHead X q K p two one j (S*H) S)
        (rawHead X q K p (two*T+one) T j (S*H) S) T)
      (T*(two*C+(X*num 18)*Q)) (Q*U) := by
  intro U Q C
  let i := two*T
  let den := Q*U
  have hQ := positive_product (Γ := Γ) _ _ (Common.one_le_succ (num 63)) hX
  have hU := unit_positive (Γ := Γ) (sourcePhaseClock q J L)
  have hden := positive_product _ _ hQ hU
  have next := literal_prefix_against_later q J L S H (succ i) j X K p T hq hS hT (le_succ_self i) hX hcut hp hsource
  have highRead : Γ ⊢[PRAAx] rawHead X q K p (succ i) T j (S*H) S ≐
      rawHead X q K p (i+one) T j (S*H) S := by
    ipra_congr (rawHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl X,.eqRefl q,.eqRefl K,.eqRefl p,succ_eq_add_one i,.eqRefl T,.eqRefl j,.eqRefl (S*H),.eqRefl S]
  have high := distance_congr (.eqRefl _) highRead (.eqRefl _) (.eqRefl _) next
  have low := literal_mixed_anchor_against_normalized q J L S H j X K p T hq hS hT hX hcut hp hsource hfloor
  have merged := distance_difference_same _ _ _ _ _ _ _ hden high low
  have err : Γ ⊢[PRAAx] T*(C+(C+(X*num 18)*Q)) ≐ T*(two*C+(X*num 18)*Q) := by ipra_ring
  exact distance_congr (.eqRefl _) (.eqRefl _) err (.eqRefl _)
    (distance_mul_left_one hden (radius_bounded T one (le_refl one)) merged)

/-- The literal base value, truncated and retimed to the normalized
real anchor while preserving all of its original ordinate data. -/
theorem literal_anchor_against_normalized (q J L S H j X K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hp : Γ ⊢[PRAAx] le (sourcePhaseClock q J L) p)
    (hsource : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) K)
    (hfloor : Γ ⊢[PRAAx] le (weightFloor p one S) K) :
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    let C := num 65*U+(X*num 4)*Q
    Γ ⊢[PRAAx] distanceBounded (unitPrefix q J L S H (two*S) j)
      (rawHead X q K p two one j (S*H) S) (C+(X*num 18)*Q) (Q*U) := by
  exact literal_mixed_anchor_against_normalized q J L S H j X K p S hq hS hS hX hcut hp hsource hfloor

/-- The literal two-query difference and the normalized real difference
use the same physical step and ordinate, with both raw clocks retimed. -/
theorem literal_adjacent_against_normalized (q J L S H j X K p : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le one X) (hcut : Γ ⊢[PRAAx] le X (cutoff q J L))
    (hp : Γ ⊢[PRAAx] le (sourcePhaseClock q J L) p)
    (hsource : Γ ⊢[PRAAx] le (sourceWeightClock q J L S) K)
    (hfloor : Γ ⊢[PRAAx] le (weightFloor p one S) K) :
    let U := unit (sourcePhaseClock q J L)
    let Q := num 64*X
    let C := num 65*U+(X*num 4)*Q
    Γ ⊢[PRAAx] distanceBounded
      (adjacentQuotient (unitPrefix q J L S H (two*S) j)
        (unitPrefix q J L S H (succ (two*S)) j) S)
      (adjacentQuotient (rawHead X q K p two one j (S*H) S)
        (rawHead X q K p (two*S+one) S j (S*H) S) S)
      (S*(two*C+(X*num 18)*Q)) (Q*U) := by
  exact literal_mixed_adjacent_against_normalized q J L S H j X K p S hq hS hS hX hcut hp hsource hfloor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightLiteralPrefix
